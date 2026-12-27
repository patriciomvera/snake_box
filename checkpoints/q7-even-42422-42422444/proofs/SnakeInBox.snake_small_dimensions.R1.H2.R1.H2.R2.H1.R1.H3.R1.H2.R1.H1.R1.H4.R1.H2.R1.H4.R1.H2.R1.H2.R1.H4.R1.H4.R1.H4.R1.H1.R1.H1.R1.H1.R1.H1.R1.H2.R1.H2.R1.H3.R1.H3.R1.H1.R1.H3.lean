import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s26441 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634103147273783115830) (lf 155653) (lf 155653)) (node (lf 385067) (lf 5682263784414951669772) (lf 385067) (lf 385067)) (lf 1008921229187940496) (lf 3260681)) (node (node (lf 1302673) (lf 1130496974085505032) (lf 1302673) (lf 1302673)) (node (lf 1414162721943142426) (lf 1071984267011932264) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6510288929) (lf 3277119)) (node (node (lf 120409073868947) (lf 1130514567211335702) (lf 120409073868947) (lf 120409073868947)) (lf 125907571876035) (lf 13282196222757368004680) (lf 1277980)) (node (node (lf 6778363941) (lf 1130517867088445482) (lf 6778363941) (lf 6778363941)) (lf 129206375243971) (lf 2023603) (lf 123158724870216))) (node (node (node (lf 1409359877) (lf 119859653066816) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260774) (lf 1044936278015803404) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1549304248956297288) (lf 3227925)) (node (node (lf 10134659219) (lf 1103463281961631756) (lf 10134659219) (lf 10134659219)) (lf 1564735) (lf 15504023779) (lf 3244363)) (node (node (lf 103914386186381) (lf 1130531060154433562) (lf 103914386186381) (lf 103914386186381)) (lf 15436677314) (lf 131407411765419) (lf 8412553052910864777244)) (node (node (lf 1324114369164197927) (lf 138004280049768) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 44535388872717) (lf 25233924200) (lf 136354072559706))) (node (node (node (lf 11074183301) (lf 8486511190180933402696) (lf 11074183301) (lf 11074183301)) (node (lf 169328146415636) (lf 972881979022753824) (lf 169328146415636) (lf 169328146415636)) (lf 120410684874907) (lf 3227941)) (node (node (lf 12282159251) (lf 1103512759985618956) (lf 12282159251) (lf 12282159251)) (lf 864796144299327646) (lf 128108474179749) (lf 3457383)) (node (node (lf 6375858207) (lf 1130494776941264932) (lf 6375858207) (lf 6375858207)) (lf 14027399365) (lf 909419) (lf 136349911810076)) (node (node (lf 10994736881380318609451) (lf 1103512763743715396) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7449747535) (lf 2105589) (lf 8486367059599694495788))) (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015642742935) (lf 999900283486847014) (lf 105015642742935) (lf 105015642742935)) (lf 778331) (lf 3244337)) (node (node (lf 972878684649324680) (lf 1130517865612050452) (lf 972878684649324680) (lf 972878684649324680)) (lf 6644342851) (lf 16577798375) (lf 3408249)) (node (node (lf 2617548835) (lf 1103486373450989606) (lf 2617548835) (lf 2617548835)) (lf 119311039013001) (lf 1076488969238724782) (lf 1490998)) (node (node (lf 3020251173) (lf 1103509466953613406) (lf 3020251173) (lf 3020251173)) (lf 5436465225) (lf 3162371) (lf 8633913996089433210934)))) (node (node (node (node (lf 548883) (lf 109963645616186) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 6272559594774731063308) (lf 3154468903) (lf 3154468903)) (lf 6107586627) (lf 3195149)) (node (node (lf 1695903) (lf 1103489669972656136) (lf 1695903) (lf 1695903)) (node (lf 102816351084699) (lf 8781695118660283990078) (lf 102816351084699) (lf 102816351084699)) (lf 141302345490641) (lf 3408193)) (node (node (lf 981886983818403986) (lf 1130534358420930582) (lf 981886983818403986) (lf 981886983818403986)) (lf 125907571875973) (lf 136904835899593) (lf 94568469331996)) (node (node (lf 125905692565637) (lf 1103509463463952426) (lf 125905692565637) (lf 125905692565637)) (lf 981897982156300482) (lf 1859795) (lf 1671244))) (node (node (node (lf 2483134469) (lf 128655746220096) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 1044917583901622294) (lf 1466419) (lf 1466419)) (lf 16711885001) (lf 3277079)) (node (node (lf 10403111059) (lf 137998104789004) (lf 10403111059) (lf 10403111059)) (lf 4362592311) (lf 15772475619) (lf 3244369)) (node (node (lf 846763051944411276) (lf 137999849668640) (lf 846763051944411276) (lf 846763051944411276)) (lf 48933703852101) (lf 9224444023324234301610) (lf 8043645193033766928412)) (node (node (lf 127005875364007) (lf 1130514569895690302) (lf 127005875364007) (lf 127005875364007)) (lf 112713566560397) (lf 136904835801273) (lf 128658162139236))) (node (node (node (lf 17716813828) (lf 126457528238156) (lf 17716813828) (lf 17716813828)) (node (lf 1396149973036711974) (lf 828755800930730020) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 1126020317460381850) (lf 3227943)) (node (node (lf 12416376981) (lf 1130493676355878932) (lf 12416376981) (lf 12416376981)) (lf 1581121) (lf 9003056068993060733092) (lf 3457387)) (node (node (lf 12819095703) (lf 1130514568150859812) (lf 12819095703) (lf 12819095703)) (lf 14564335817) (lf 7449927759) (lf 105564659515436)) (node (node (lf 102815948431523) (lf 1130525565817438282) (lf 102815948431523) (lf 102815948431523)) (lf 14027448523) (lf 2007229) (lf 123156845821996))) (node (node (node (lf 112710479093893) (lf 1130480481410842632) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076626847213796245654) (lf 972878685991010346) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025195679) (lf 3391797)) (node (node (lf 32437539397651) (lf 1103509461987557396) (lf 32437539397651) (lf 32437539397651)) (lf 15235326147) (lf 16577847527) (lf 3539321)) (node (node (lf 11208532131) (lf 1130517866820010022) (lf 11208532131) (lf 11208532131)) (lf 1663051) (lf 860241) (lf 105565599039546)) (node (node (lf 1351104630041640972) (lf 5460866824533992112136) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 114912858317001) (lf 3252619) (lf 8633941017687197483062)))) (node (node (node (node (lf 1335429) (lf 125356808634426) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 7453151215494289850380) (lf 7449468967) (lf 7449468967)) (lf 6376071191) (lf 3162383)) (node (node (lf 14026940557) (lf 1103500665089097736) (lf 14026940557) (lf 14026940557)) (node (lf 9224218816401005428890) (lf 8560262138778398425162) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 140752589668560) (lf 3195205)) (node (node (lf 18143888236557) (lf 1130496975293464602) (lf 18143888236557) (lf 18143888236557)) (lf 8412634141899923931268) (lf 1925227) (lf 7084369465202851627036)) (node (node (lf 125355399856260) (lf 138001461477438) (lf 125355399856260) (lf 125355399856260)) (lf 1053962173398212802) (lf 2040053) (lf 1785946))) (node (node (node (lf 4630814725) (lf 8634112159970596012096) (lf 4630814725) (lf 4630814725)) (node (lf 3959873587) (lf 8781505945485701529622) (lf 3959873587) (lf 3959873587)) (lf 6376087579) (lf 3195163)) (node (node (lf 14161240211) (lf 134702523580428) (lf 14161240211) (lf 14161240211)) (lf 4228309023) (lf 15772442787) (lf 3211609)) (node (node (lf 2214846487) (lf 138001460477984) (lf 2214846487) (lf 2214846487)) (lf 48933166948361) (lf 15906726093) (lf 109961632350236)) (node (node (lf 126456052433063) (lf 1103509464806129726) (lf 126456052433063) (lf 126456052433063)) (lf 1062963875027697860) (lf 9187586568371679461560) (lf 6863008545114027376684))) (node (node (node (lf 13490004101) (lf 9150639015030982262860) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957911) (lf 1044936279626416164) (lf 101717107957911) (lf 101717107957911)) (lf 745501) (lf 3195179)) (node (node (lf 14564139159) (lf 1130496974890811412) (lf 14564139159) (lf 14564139159)) (lf 106115624304824) (lf 61029942616103) (lf 3408241)) (node (node (lf 35736342749213) (lf 1130525563267301412) (lf 35736342749213) (lf 35736342749213)) (lf 14564270217) (lf 61030076833871) (lf 119858310889516)) (node (node (lf 129205167055019) (lf 1130525566220091472) (lf 129205167055019) (lf 129205167055019)) (lf 1695947) (lf 25636487262) (lf 136350985551916))) (node (node (node (lf 918820095555379332) (lf 1130485978969063432) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622839) (lf 972885284000301124) (lf 16711622839) (lf 16711622839)) (lf 1008928926708908190) (lf 3359031)) (node (node (lf 10404369013426501156891) (lf 1130488178931875862) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 14161633475) (lf 1908841) (lf 3359103)) (node (node (lf 11476983971) (lf 1103509463195516966) (lf 11476983971) (lf 11476983971)) (lf 58829979639883) (lf 2023669) (lf 126456320278586)) (node (node (lf 130303739076749) (lf 1044936277747367944) (lf 130303739076749) (lf 130303739076749)) (lf 114912724066449) (lf 3416479) (lf 112162400469046)))) (node (node (node (node (lf 1597603) (lf 7527172407557188288576) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 8559955859918876213260) (lf 16040452267) (lf 16040452267)) (lf 6510288969) (lf 3293455)) (node (node (lf 1543675923) (lf 1103509461182251016) (lf 1543675923) (lf 1543675923)) (lf 12685107357) (lf 7181475939) (lf 3424585)) (node (node (lf 18143888187405) (lf 1130514567479771162) (lf 18143888187405) (lf 18143888187405)) (lf 15503794371) (lf 1630363545429098538) (lf 7084387479601361141788)) (node (node (lf 56628540203047) (lf 138002669437008) (lf 56628540203047) (lf 56628540203047)) (lf 44535388921869) (lf 16577781943) (lf 1917034))) (node (node (node (lf 13221568645) (lf 123158724870216) (lf 13221568645) (lf 13221568645)) (node (lf 12550824099) (lf 101166210138144) (lf 12550824099) (lf 12550824099)) (lf 52232909840411) (lf 3211553)) (node (node (lf 10537312389) (lf 1130517865075179532) (lf 10537312389) (lf 10537312389)) (lf 106115691405471) (lf 1603338648727339044) (lf 3391845)) (node (node (lf 4228112411) (lf 138003205521440) (lf 4228112411) (lf 4228112411)) (lf 57729796874249) (lf 15906480301) (lf 112160655638556)) (node (node (lf 58827831894059) (lf 1103500669115629636) (lf 58827831894059) (lf 58827831894059)) (lf 1062963875027648652) (lf 2056379) (lf 102266124582956))) (node (node (node (lf 42334217805837) (lf 128657491050586) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 882806693175001126) (lf 135802102669479) (lf 135802102669479)) (lf 1567305452923486236) (lf 3326251)) (node (node (lf 14564139145) (lf 1103489670777962516) (lf 14564139145) (lf 14564139145)) (lf 140750441922744) (lf 15638257891) (lf 3391859)) (node (node (lf 10625756967207516225564) (lf 1103475378334548006) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 128107668906181) (lf 131407344877742) (lf 136350985551916)) (node (node (lf 1053944579064430763) (lf 1103509466550960216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1958095) (lf 17249018081) (lf 7527109351664846848054))) (node (node (node (lf 385055) (lf 137997836353544) (lf 385055) (lf 385055)) (node (lf 34638576115755) (lf 1044949475108126800) (lf 34638576115755) (lf 34638576115755)) (lf 6510338129) (lf 3359035)) (node (node (lf 102814874558611) (lf 1103475377260806166) (lf 102814874558611) (lf 102814874558611)) (lf 11953832472922519257092) (lf 8121032805) (lf 3473791)) (node (node (lf 15235113123) (lf 138001058709546) (lf 15235113123) (lf 15235113123)) (lf 12175328519692063703115) (lf 2007219) (lf 125357211287616)) (node (node (lf 1062952877763674252) (lf 7969930263337716285448) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 8265082710607389065360) (lf 3383707) (lf 125356540198966))))) (node (node (node (node (node (lf 286725) (lf 105565599039546) (lf 286725) (lf 286725)) (node (lf 385063) (lf 666609712812425228) (lf 385063) (lf 385063)) (lf 1728595) (lf 3293449)) (node (node (lf 1433745) (lf 138001058430984) (lf 1433745) (lf 1433745)) (node (lf 105015911276715) (lf 7969930293024530235454) (lf 105015911276715) (lf 105015911276715)) (lf 53332287299617) (lf 3309887)) (node (node (lf 837756402579759250) (lf 1130522263792844822) (lf 837756402579759250) (lf 837756402579759250)) (lf 125907840311491) (lf 136904835916005) (lf 125354795368476)) (node (node (lf 6778298373) (lf 1103500667370799146) (lf 6778298373) (lf 6778298373)) (lf 129207314784459) (lf 2056419) (lf 125357748158536))) (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (node (lf 532527) (lf 8560172032700990390284) (lf 532527) (lf 532527)) (lf 136904298930377) (lf 3326229)) (node (node (lf 10403094675) (lf 1130484879725854732) (lf 10403094675) (lf 10403094675)) (lf 35738356244535) (lf 15772459235) (lf 3342667)) (node (node (lf 103914386137229) (lf 1130534358689366042) (lf 103914386137229) (lf 103914386137229)) (lf 15436726472) (lf 129207851638955) (lf 8633913981795782049820)) (node (node (lf 10847144912193109418018) (lf 134706147819630) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 5167947789) (lf 25233924184) (lf 125359358771296))) (node (node (node (lf 13221666949) (lf 119860458373196) (lf 13221666949) (lf 13221666949)) (node (lf 20669825044) (lf 999903577189629984) (lf 20669825044) (lf 20669825044)) (lf 1126021967331868874) (lf 3309861)) (node (node (lf 100615985488019) (lf 1130534357749841932) (lf 100615985488019) (lf 100615985488019)) (lf 864796144299262110) (lf 130307497435301) (lf 3309929)) (node (node (lf 10671579287) (lf 1130496975964553252) (lf 10671579287) (lf 10671579287)) (lf 14564270277) (lf 7449960527) (lf 8634103132980131954716)) (node (node (lf 10994736881380318601250) (lf 1130534361507938372) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 6375989323) (lf 2105581) (lf 109962706092076))) (node (node (node (lf 112710479126669) (lf 128658162139236) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802505322647) (lf 1044936279760633894) (lf 135802505322647) (lf 135802505322647)) (lf 778319) (lf 3260721)) (node (node (lf 118759605059720) (lf 1103500665894404116) (lf 118759605059720) (lf 118759605059720)) (lf 1614019) (lf 15638257831) (lf 3424633)) (node (node (lf 2885984291) (lf 1130507971215212582) (lf 2885984291) (lf 2885984291)) (lf 128107132035209) (lf 7449944145) (lf 123157516910646)) (node (node (lf 3020251149) (lf 1130534363252768862) (lf 3020251149) (lf 3020251149)) (lf 5436448841) (lf 3187075) (lf 7527136373262611120182)))) (node (node (node (node (lf 548899) (lf 112162668904506) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 828743704692031500) (lf 4228243499) (lf 4228243499)) (lf 14698569923) (lf 3244301)) (node (node (lf 1695919) (lf 1130514566271811592) (lf 1695919) (lf 1695919)) (node (lf 9224227824150620029098) (lf 7969930296323065118788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 141302345441489) (lf 3440961)) (node (node (lf 981886983952621714) (lf 137999044313114) (lf 981886983952621714) (lf 981886983952621714)) (lf 125907840311429) (lf 136355080093924) (lf 8043555121041219354652)) (node (node (lf 94569074278532) (lf 1130531061228175402) (lf 94569074278532) (lf 94569074278532)) (lf 1053955576194228418) (lf 1859763) (lf 119860458373196))) (node (node (node (lf 4630618117) (lf 136352327729216) (lf 4630618117) (lf 4630618117)) (node (lf 450611) (lf 1071939182068498454) (lf 450611) (lf 450611)) (lf 136354476007624) (lf 3293463)) (node (node (lf 12013723795) (lf 1130493675819008012) (lf 12013723795) (lf 12013723795)) (lf 4228341815) (lf 15504007363) (lf 3260753)) (node (node (lf 103364630315148) (lf 138000118136864) (lf 103364630315148) (lf 103364630315148)) (lf 57729796874309) (lf 9224435015574619766954) (lf 8486367050803601473564)) (node (node (lf 100067236438178) (lf 1130517868430622782) (lf 100067236438178) (lf 100067236438178)) (lf 130305886871693) (lf 9445854497302812360920) (lf 136354743648356))) (node (node (node (lf 145140366778372) (lf 128656551526476) (lf 145140366778372) (lf 145140366778372)) (node (lf 1396149973036711958) (lf 855785095276511268) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 9224371956382669815962) (lf 3260711)) (node (node (lf 14563860629) (lf 1103473178103300116) (lf 14563860629) (lf 14563860629)) (lf 4362592289) (lf 9003074083391570215076) (lf 3539307)) (node (node (lf 14966579351) (lf 1103496268921569316) (lf 14966579351) (lf 14966579351)) (lf 15638077641) (lf 909391) (lf 109962706092076)) (node (node (lf 129204227498147) (lf 1103509465611436106) (lf 129204227498147) (lf 129204227498147)) (lf 1712335) (lf 1941693) (lf 125355869110316))) (node (node (node (lf 112711552835717) (lf 1103463281693196296) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 1044936280029069354) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123160269373646) (lf 3424565)) (node (node (lf 50031738740763) (lf 1130531059751780372) (lf 50031738740763) (lf 50031738740763)) (lf 1663171) (lf 16040911015) (lf 3187075)) (node (node (lf 11476967587) (lf 1103500667102363686) (lf 11476967587) (lf 11476967587)) (lf 50033081294923) (lf 202317522337872) (lf 1523770)) (node (node (lf 95119232770189) (lf 828753600028393480) (lf 95119232770189) (lf 95119232770189)) (lf 123709085573325) (lf 3285391) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 128655343566906) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 7674512144379207122956) (lf 7449600047) (lf 7449600047)) (lf 6376022039) (lf 3211535)) (node (node (lf 14026940553) (lf 1130522262853320712) (lf 14026940553) (lf 14026940553)) (node (lf 9224227823600260169882) (lf 8560262142076933308496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 140752589619408) (lf 3227973)) (node (node (lf 2214830107) (lf 138001058578458) (lf 2214830107) (lf 2214830107)) (lf 1026930679425286276) (lf 61030076801067) (lf 7527091322972686172188)) (node (node (lf 1026915284114751620) (lf 134703329247300) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1679437) (lf 2007269) (lf 1835104))) (node (node (node (lf 9463472261) (lf 112163608428616) (lf 9463472261) (lf 9463472261)) (node (lf 12550856883) (lf 828753601236353050) (lf 12550856883) (lf 12550856883)) (lf 6107521051) (lf 3244315)) (node (node (lf 1220629) (lf 1130507969470382092) (lf 1220629) (lf 1220629)) (lf 96111964126363120197550110) (lf 1876069) (lf 3227993)) (node (node (lf 4228128799) (lf 138002265882656) (lf 4228128799) (lf 4228128799)) (lf 57729259970569) (lf 15906726061) (lf 8265042150715703230492)) (node (node (lf 1035927981531652258) (lf 1130531062570352702) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 936861435992506508) (lf 9445854496202495295672) (lf 7084369473998944649260))) (node (node (node (lf 13490069641) (lf 123159932829786) (lf 13490069641) (lf 13490069641)) (node (lf 105015777091751) (lf 8560172045895129923620) (lf 105015777091751) (lf 105015777091751)) (lf 794701) (lf 3244331)) (node (node (lf 12416360585) (lf 134702523645972) (lf 12416360585) (lf 12416360585)) (lf 1153027620231151800) (lf 1612349146718330978) (lf 3457393)) (node (node (lf 53330676293661) (lf 1103509463061299236) (lf 53330676293661) (lf 53330676293661)) (lf 15638012041) (lf 131407411994831) (lf 125355869110316)) (node (node (lf 129205167022243) (lf 1103509466014089296) (lf 129205167022243) (lf 129205167022243)) (lf 14966972619) (lf 25636487230) (lf 8634058105779951190060))) (node (node (node (lf 918828891648401540) (lf 1103466580228128776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711688377) (lf 1044942878038360132) (lf 16711688377) (lf 16711688377)) (lf 123160269275294) (lf 3408183)) (node (node (lf 10404369013426501148690) (lf 137998775877654) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 15235375299) (lf 7047274597) (lf 3383707)) (node (node (lf 12013854883) (lf 1130531060959739942) (lf 12013854883) (lf 12013854883)) (lf 58829979607107) (lf 2056437) (lf 128655343566906)) (node (node (lf 846771849111306380) (lf 7674728314962298044424) (lf 846771849111306380) (lf 846771849111306380)) (lf 123709085556881) (lf 3449251) (lf 8043699250522946633782)))) (node (node (node (node (lf 106663500726404) (lf 109964048269376) (lf 106663500726404) (lf 106663500726404)) (node (lf 12819226791) (lf 8781316788803793485836) (lf 12819226791) (lf 12819226791)) (lf 8120967257) (lf 3326223)) (node (node (lf 1812111379) (lf 1130531058946473992) (lf 1812111379) (lf 1812111379)) (lf 12953559213) (lf 6778806339) (lf 3457353)) (node (node (lf 2214830101) (lf 1130517866014703642) (lf 2214830101) (lf 2214830101)) (lf 15503843529) (lf 1630363545428901930) (lf 7527109337371195686940)) (node (node (lf 1324087980348203042) (lf 134704671424600) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 5167996997) (lf 136356019617974) (lf 2031736))) (node (node (node (lf 10000375941) (lf 125357748158536) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 104465953177632) (lf 12550824083) (lf 12550824083)) (lf 122610245066955) (lf 3244321)) (node (node (lf 85771907383428) (lf 1103500665357533196) (lf 85771907383428) (lf 85771907383428)) (lf 105015911309487) (lf 13134550210374361710628) (lf 3424613)) (node (node (lf 6375596059) (lf 138003608223776) (lf 6375596059) (lf 6375596059)) (lf 57730333745161) (lf 1067481769849749676) (lf 119857237147676)) (node (node (lf 58827831861283) (lf 1130525565414785092) (lf 58827831861283) (lf 58827831861283)) (lf 1695823) (lf 2105595) (lf 8043618180232095678508))) (node (node (node (lf 1206988891270258692) (lf 136354072559706) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 135802102669463) (lf 909828290939273254) (lf 135802102669463) (lf 135802102669463)) (lf 1826911) (lf 3522861)) (node (node (lf 101165137297544) (lf 1103492969312894996) (lf 101165137297544) (lf 101165137297544)) (lf 140750441906360) (lf 135805726957799) (lf 3424627)) (node (node (lf 1297089473536073758) (lf 1130496976098770982) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 119310502109321) (lf 1076488969238724782) (lf 102266795671606)) (node (node (lf 1053944578930204834) (lf 1130531064315183192) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 16040845519) (lf 17249018049) (lf 102266795671606))) (node (node (node (lf 647199) (lf 1103472077786349576) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 999917876880851032) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018385) (lf 3391803)) (node (node (lf 120407060603027) (lf 1130496975025029142) (lf 120407060603027) (lf 120407060603027)) (lf 97926681079912863791333380) (lf 7047258185) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 1103486373719425066) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12175328519692063694914) (lf 2056439) (lf 126456722931776)) (node (node (lf 8707709974640019669132) (lf 8560226073697495678984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 941365585509941392) (lf 3178761) (lf 126456051843126))))) (node (node (node (node (node (lf 548869) (lf 8043645209526441345082) (lf 548869) (lf 548869)) (node (lf 516143) (lf 6051198665889813790732) (lf 516143) (lf 516143)) (lf 745555) (lf 3326217)) (node (node (lf 1695889) (lf 1103486371437723656) (lf 1695889) (lf 1695889)) (node (lf 105015911276699) (lf 8191291221909447508030) (lf 105015911276699) (lf 105015911276699)) (lf 123710025179345) (lf 3350935)) (node (node (lf 981871590655615122) (lf 1130525562327777302) (lf 981871590655615122) (lf 981871590655615122)) (lf 125907840344261) (lf 128108608659657) (lf 6715389547731715719196)) (node (node (lf 10773348923200854310916) (lf 1103503965905731626) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 129207314800843) (lf 2056403) (lf 128656283091016))) (node (node (node (lf 4630585349) (lf 125357211287616) (lf 4630585349) (lf 4630585349)) (node (lf 532525) (lf 828753600833699860) (lf 532525) (lf 532525)) (lf 15101272265) (lf 3162391)) (node (node (lf 12013707411) (lf 1130485979237498892) (lf 12013707411) (lf 12013707411)) (lf 35738356244527) (lf 15369789635) (lf 3178833)) (node (node (lf 103364630364308) (lf 137999715434528) (lf 103364630364308) (lf 103364630364308)) (lf 15436726466) (lf 9224444023324234498250) (lf 7379562406379015110684)) (node (node (lf 100617059360931) (lf 138004682702958) (lf 100617059360931) (lf 100617059360931)) (lf 114912724082885) (lf 206716307046488) (lf 128657893703776))) (node (node (node (lf 13221798021) (lf 123158993305676) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 1044942872669356064) (lf 1499191) (lf 1499191)) (lf 1126021967331868826) (lf 3162407)) (node (node (lf 100066162565266) (lf 1130488178797658132) (lf 100066162565266) (lf 100066162565266)) (lf 864796144030826654) (lf 9003074085041039229124) (lf 3391851)) (node (node (lf 12819095707) (lf 134702523777060) (lf 12819095707) (lf 12819095707)) (lf 15638012101) (lf 7449960495) (lf 100067101294636)) (node (node (lf 102816082665643) (lf 1103500669518282826) (lf 102816082665643) (lf 102816082665643)) (lf 7449731147) (lf 2105533) (lf 112161729380396))) (node (node (node (lf 112711552868493) (lf 136354743648356) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925158) (lf 1071957877524906022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 778271) (lf 3309873)) (node (node (lf 118759605043336) (lf 1130522263658627092) (lf 118759605043336) (lf 118759605043336)) (lf 13624713411) (lf 16040911075) (lf 3449251)) (node (node (lf 2886000675) (lf 1130514568285077542) (lf 2886000675) (lf 2886000675)) (lf 128107668906121) (lf 909417) (lf 125356540198966)) (node (node (lf 24741897609229) (lf 1103512766159634536) (lf 24741897609229) (lf 24741897609229)) (lf 6510223433) (lf 3219847) (lf 105565330604086)))) (node (node (node (node (lf 1161964990027153412) (lf 8043699252721969889338) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449468971) (lf 7010429357724455305228) (lf 7449468971) (lf 7449468971)) (lf 14698569875) (lf 3260685)) (node (node (lf 113261375897744) (lf 1103496267042521096) (lf 113261375897744) (lf 113261375897744)) (node (lf 9224227824150620029082) (lf 8560226106682844512324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 123709958062288) (lf 3522881)) (node (node (lf 1286173) (lf 1130493676758532122) (lf 1286173) (lf 1286173)) (lf 1026932878649893058) (lf 136355080093896) (lf 8633850931400998748188)) (node (node (lf 125355869642914) (lf 1130534359763107882) (lf 125355869642914) (lf 125355869642914)) (lf 1053962173398221003) (lf 1728691) (lf 125358016593996))) (node (node (node (lf 2483200005) (lf 8265123235300205346880) (lf 2483200005) (lf 2483200005)) (node (lf 483379) (lf 828753600967917590) (lf 483379) (lf 483379)) (lf 1794139) (lf 3326231)) (node (node (lf 14161207443) (lf 1130494775330652172) (lf 14161207443) (lf 14161207443)) (lf 4228341791) (lf 15504007331) (lf 3342673)) (node (node (lf 1302559) (lf 16443179040) (lf 1302559) (lf 1302559)) (lf 44535120437257) (lf 9224444022773874507946) (lf 8633941003393546321948)) (node (node (lf 126455515504802) (lf 1130522266477199422) (lf 126455515504802) (lf 126455515504802)) (lf 114912724033677) (lf 9445854497302812360888) (lf 128658296356966))) (node (node (node (lf 145140366778372) (lf 136353133035596) (lf 145140366778372) (lf 145140366778372)) (node (lf 105015777091763) (lf 909828290805055524) (lf 105015777091763) (lf 105015777091763)) (lf 794715) (lf 3309863)) (node (node (lf 12416376969) (lf 1130494775867523092) (lf 12416376969) (lf 12416376969)) (lf 175926223028256) (lf 9003074085041038983332) (lf 3285391)) (node (node (lf 14966841503) (lf 1130517866685792292) (lf 14966841503) (lf 14966841503)) (lf 14027399305) (lf 909359) (lf 112161729380396)) (node (node (lf 129205167038635) (lf 1130534361910591562) (lf 129205167038635) (lf 129205167038635)) (lf 14966989007) (lf 1153058959936815292) (lf 126455380754476))) (node (node (node (lf 112711552966797) (lf 1130484879457419272) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953526455) (lf 972881985465417790) (lf 12953526455) (lf 12953526455)) (lf 1008928926708908190) (lf 3473717)) (node (node (lf 10404224882845128286226) (lf 1103512760522489876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1728707) (lf 16577781927) (lf 3219847)) (node (node (lf 12013838499) (lf 1130522264866586662) (lf 12013838499) (lf 12013838499)) (lf 58829174317131) (lf 811059) (lf 119859250413626)) (node (node (lf 103915460059277) (lf 855785093397463048) (lf 103915460059277) (lf 103915460059277)) (lf 123709085573321) (lf 3293443) (lf 8486403093894271664182)))) (node (node (node (node (lf 1335443) (lf 8265123232001670463546) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 7969660049559096819724) (lf 11745452199) (lf 11745452199)) (lf 188022394601494) (lf 3244303)) (node (node (lf 114358941221000) (lf 1103503963624030216) (lf 114358941221000) (lf 114358941221000)) (lf 12953559227) (lf 1859683) (lf 3293509)) (node (node (lf 15944730714125) (lf 1130507970409906202) (lf 15944730714125) (lf 15944730714125)) (lf 1026932878448541828) (lf 61030076604459) (lf 8043600157037493141532)) (node (node (lf 125355869642884) (lf 138002266783818) (lf 125355869642884) (lf 125355869642884)) (lf 44535388921925) (lf 16712130791) (lf 1867876))) (node (node (node (lf 10000343173) (lf 8265060189303468556360) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 972878684917268506) (lf 12282388643) (lf 12282388643)) (lf 52232909905995) (lf 3277083)) (node (node (lf 1243008891726479364) (lf 1130514566540247052) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 106115691405495) (lf 57731139018789) (lf 3178845)) (node (node (lf 6375612447) (lf 138002668584992) (lf 6375612447) (lf 6375612447)) (lf 57730333810761) (lf 15906676941) (lf 8486403079600620503068)) (node (node (lf 1400875) (lf 1130534361105285182) (lf 1400875) (lf 1400875)) (lf 1062963875027697804) (lf 2056427) (lf 100067101294636))) (node (node (node (lf 109960827576452) (lf 125358956118106) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015777091735) (lf 828755801064947750) (lf 105015777091735) (lf 105015777091735)) (lf 794653) (lf 3260715)) (node (node (lf 14563844233) (lf 138001058529300) (lf 14563844233) (lf 14563844233)) (lf 1153027620231151800) (lf 13208364209916567371814) (lf 3482023)) (node (node (lf 1297071879269629980) (lf 1103512761596231716) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 128107132035269) (lf 131407411994799) (lf 126455380754476)) (node (node (lf 837765199746654370) (lf 1103512764549021776) (lf 837765199746654370) (lf 837765199746654370)) (lf 16040714443) (lf 25636356158) (lf 8486511174787770613804))) (node (node (node (lf 918828892453732493) (lf 1130488177992351752) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 136352328261814) (lf 1044946176573243466) (lf 136352328261814) (lf 136352328261814)) (lf 122610177917086) (lf 3424567)) (node (node (lf 102815008792731) (lf 1130493676490096662) (lf 102815008792731) (lf 102815008792731)) (lf 1613893) (lf 66527500755045) (lf 3408255)) (node (node (lf 15235080355) (lf 1103512761730449446) (lf 15235080355) (lf 15235080355)) (lf 12175256455500821782594) (lf 2007267) (lf 1572928)) (node (node (lf 1062952877763674276) (lf 7969876220142187741192) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 123709085524113) (lf 3482023) (lf 119858981978166)))) (node (node (node (node (lf 1089541) (lf 112163071557696) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 828753600296828940) (lf 16040452263) (lf 16040452263)) (lf 8120901705) (lf 3178773)) (node (node (lf 1812127763) (lf 1103512759717183496) (lf 1812127763) (lf 1812127763)) (lf 12953559197) (lf 6778806307) (lf 3162443)) (node (node (lf 1946329101) (lf 1130525562596212762) (lf 1946329101) (lf 1946329101)) (lf 13826064578) (lf 1630361895557480490) (lf 102265050841116)) (node (node (lf 1324114368627269666) (lf 138003608961118) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 42336231399437) (lf 2039929) (lf 125358956118106))) (node (node (node (lf 11074117765) (lf 128656283091016) (lf 11074117765) (lf 11074117765)) (node (lf 20669939748) (lf 127555697704992) (lf 20669939748) (lf 20669939748)) (lf 122610245066907) (lf 3277089)) (node (node (lf 1237015) (lf 1130525561656688652) (lf 1237015) (lf 1237015)) (lf 105015911309471) (lf 1603338648727093284) (lf 3457381)) (node (node (lf 4228112407) (lf 134705744511008) (lf 4228112407) (lf 4228112407)) (lf 12101532535098123517960) (lf 1957999) (lf 123155772080156)) (node (node (lf 10994520702001000833058) (lf 1103509465208782916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5436465227) (lf 2056429) (lf 105564659515436))) (node (node (node (lf 1207006483456303108) (lf 125359358771296) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 105015642841239) (lf 936849888703545382) (lf 105015642841239) (lf 105015642841239)) (lf 6510338139) (lf 3178801)) (node (node (lf 118757323341960) (lf 1130514567077117972) (lf 118757323341960) (lf 118757323341960)) (lf 1597507) (lf 16040927463) (lf 3252619)) (node (node (lf 1297089473536073756) (lf 134702523793446) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 128106595131529) (lf 131407344681134) (lf 105565330604086)) (node (node (lf 1053944579064422562) (lf 1103512765085892696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1712209) (lf 17248821441) (lf 8043618185729653817398))) (node (node (node (lf 647215) (lf 1130493675550572552) (lf 647215) (lf 647215)) (node (lf 1414164371814629418) (lf 1044953873154637912) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332690018337) (lf 3522875)) (node (node (lf 120409073885339) (lf 138001058545686) (lf 120409073885339) (lf 120409073885339)) (lf 11953940561512800755716) (lf 66527500738633) (lf 94568469331996)) (node (node (lf 1351717) (lf 1130507971483648042) (lf 1351717) (lf 1351717)) (lf 120410416455883) (lf 2023651) (lf 128655746220096)) (node (node (lf 1062952877763625100) (lf 8560262102494514708488) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1008921229322190992) (lf 3211529) (lf 128655075131446))))) (node (node (node (node (node (lf 286739) (lf 8633941019886220738618) (lf 286739) (lf 286739)) (node (lf 909359) (lf 6124985642184786214924) (lf 909359) (lf 909359)) (lf 680003) (lf 3178765)) (node (node (lf 1433759) (lf 1130507969201946632) (lf 1433759) (lf 1433759)) (node (lf 105015911211163) (lf 8191327250706466537534) (lf 105015911211163) (lf 105015911211163)) (lf 141302345490649) (lf 3375425)) (node (node (lf 981886983952629915) (lf 1103509462121775126) (lf 981886983952629915) (lf 981886983952629915)) (lf 112713432342661) (lf 136904835915977) (lf 7084324429206577840156)) (node (node (lf 125905692565667) (lf 1130525563669954602) (lf 125905692565667) (lf 125905692565667)) (lf 129207314768067) (lf 2056371) (lf 136352864600136))) (node (node (node (lf 1409392645) (lf 126456722931776) (lf 1409392645) (lf 1409392645)) (node (lf 167130062766124) (lf 7674755343157132083220) (lf 167130062766124) (lf 167130062766124)) (lf 16711950553) (lf 3227927)) (node (node (lf 14161191059) (lf 1130488178260787212) (lf 14161191059) (lf 14161191059)) (lf 4362592315) (lf 15369789603) (lf 3211601)) (node (node (lf 103364630364300) (lf 134701314785312) (lf 103364630364300) (lf 103364630364300)) (lf 1646665) (lf 9224444023324234498218) (lf 105563585773596)) (node (node (lf 127005875298467) (lf 1130511271360757822) (lf 127005875298467) (lf 127005875298467)) (lf 114912724082829) (lf 141303956185273) (lf 126459138850916))) (node (node (node (lf 1122313) (lf 125358016593996) (lf 1122313) (lf 1122313)) (node (lf 34638307581975) (lf 828753601907441700) (lf 34638307581975) (lf 34638307581975)) (lf 1126021967331803290) (lf 3211559)) (node (node (lf 10134659209) (lf 137998641659924) (lf 10134659209) (lf 10134659209)) (lf 860289795624386718) (lf 9003074085041039229092) (lf 3441003)) (node (node (lf 14966579355) (lf 1103489671851704356) (lf 14966579355) (lf 14966579355)) (lf 13490495625) (lf 909415) (lf 102266124582956)) (node (node (lf 129204361732267) (lf 1130522267282505802) (lf 129204361732267) (lf 129204361732267)) (lf 7449862223) (lf 2007277) (lf 119858310889516))) (node (node (node (lf 95118293049477) (lf 136355146301546) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925142) (lf 8560262118987189125158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123710025195727) (lf 3375413)) (node (node (lf 1269787) (lf 1130525562193559572) (lf 1269787) (lf 1269787)) (lf 14161584323) (lf 15504007335) (lf 3473785)) (node (node (lf 3422904355) (lf 1103496269055787046) (lf 3422904355) (lf 3422904355)) (lf 8560262142083443753096) (lf 909393) (lf 128655075131446)) (node (node (lf 3020201997) (lf 1130534363923857512) (lf 3020201997) (lf 3020201997)) (lf 12396644407632502292552) (lf 3227907) (lf 8043645207327418089526)))) (node (node (node (node (lf 1204357) (lf 119859250413626) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 7231790286609372577804) (lf 4228243495) (lf 4228243495)) (lf 119860928987282) (lf 3326221)) (node (node (lf 9731940489) (lf 1130517864806744072) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150619963546) (lf 8560262135479863541828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 140752589668568) (lf 3547567)) (node (node (lf 18143888236565) (lf 1130494776270176282) (lf 18143888236565) (lf 18143888236565)) (lf 918844288368394372) (lf 136355080077512) (lf 6863008536317934354460)) (node (node (lf 1026915284114751620) (lf 134702926594110) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1053962173263995074) (lf 9224480056518695862450) (lf 128656551526476))) (node (node (node (lf 4630683653) (lf 8634058116775067467840) (lf 4630683653) (lf 4630683653)) (node (lf 417827) (lf 8560145016600784257046) (lf 417827) (lf 417827)) (lf 6376087627) (lf 3162395)) (node (node (lf 12013756563) (lf 1130496974353940492) (lf 12013756563) (lf 12013756563)) (lf 4228309039) (lf 15772442819) (lf 3359063)) (node (node (lf 2214846491) (lf 16845832224) (lf 2214846491) (lf 2214846491)) (lf 57730333745221) (lf 15906726117) (lf 7527172387765978988572)) (node (node (lf 126456052375714) (lf 1130525565012131902) (lf 126456052375714) (lf 126456052375714)) (lf 130306155323533) (lf 9445854497302812229816) (lf 136354877866086))) (node (node (node (lf 17717329929) (lf 8634112166567665778764) (lf 17717329929) (lf 17717329929)) (node (lf 101717107957927) (lf 972878685588357156) (lf 101717107957927) (lf 101717107957927)) (lf 745549) (lf 3162411)) (node (node (lf 14563860617) (lf 1103475377126588436) (lf 14563860617) (lf 14563860617)) (lf 141300197744825) (lf 1892455) (lf 3375473)) (node (node (lf 999903581552459926) (lf 1103500666968145956) (lf 999903581552459926) (lf 999903581552459926)) (lf 15638143177) (lf 7449960551) (lf 1409068)) (node (node (lf 102816082649251) (lf 1103500669920936016) (lf 102816082649251) (lf 102816082649251)) (lf 16040730831) (lf 7449862207) (lf 128654404042796))) (node (node (node (lf 774704907479523460) (lf 1103464381204840456) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 136902151184567) (lf 1044939579503476798) (lf 136902151184567) (lf 136902151184567)) (lf 123160269373598) (lf 3522869)) (node (node (lf 10404368998033204142098) (lf 1130534358286712852) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1859779) (lf 9076870068535266394278) (lf 3416479)) (node (node (lf 15235063971) (lf 1130525563401519142) (lf 15235063971) (lf 15235063971)) (lf 58829979623499) (lf 203416228479026) (lf 125356808634426)) (node (node (lf 103915460010125) (lf 972878683709308936) (lf 103915460010125) (lf 103915460010125)) (lf 123709085556937) (lf 3318163) (lf 8633977046484216512566)))) (node (node (node (node (lf 1597587) (lf 8634058113476532584506) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 8191020978444014092300) (lf 12819226795) (lf 12819226795)) (lf 1777753) (lf 3260687)) (node (node (lf 1204243) (lf 1130525561388253192) (lf 1204243) (lf 1204243)) (lf 12685107373) (lf 6913040483) (lf 3342661)) (node (node (lf 1946378261) (lf 1130511268944838682) (lf 1946378261) (lf 1946378261)) (lf 1026932878649892996) (lf 1630363545429098570) (lf 8412535038512355262492)) (node (node (lf 1368103) (lf 134704134553680) (lf 1368103) (lf 1368103)) (lf 5436448843) (lf 16712130743) (lf 1884262))) (node (node (node (lf 11074084997) (lf 8633995070778330677320) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 1044936278955327514) (lf 12282388627) (lf 12282388627)) (lf 52232909905947) (lf 3178785)) (node (node (lf 10537312403) (lf 1103496267310956556) (lf 10537312403) (lf 10537312403)) (lf 106115691405487) (lf 1603338648727339076) (lf 3318163)) (node (node (lf 2080595991) (lf 134704670638112) (lf 2080595991) (lf 2080595991)) (lf 48933703852041) (lf 15906676909) (lf 8633977032190565351452)) (node (node (lf 58827831877675) (lf 1103496271069052996) (lf 58827831877675) (lf 58827831877675)) (lf 1062962225558880396) (lf 2056411) (lf 7084387488397454164012))) (node (node (node (lf 1155085) (lf 126458467762266) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 855785095410728998) (lf 101717107859607) (lf 101717107859607)) (lf 630813) (lf 3309867)) (node (node (lf 14564139157) (lf 1130507970007253012) (lf 14564139157) (lf 14564139157)) (lf 140750441922748) (lf 131407277777123) (lf 3359091)) (node (node (lf 1297089471455674396) (lf 1130534359360454692) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 114912455598217) (lf 131407344877774) (lf 128654404042796)) (node (node (lf 1053937981860438178) (lf 1130534362313244752) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1827023) (lf 210014103650366) (lf 9150638997438796218412))) (node (node (node (lf 918828892453707908) (lf 134699301470216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1531963) (lf 972891881070067792) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3522871)) (node (node (lf 120407194837147) (lf 1130494776001740822) (lf 120407194837147) (lf 120407194837147)) (lf 55530505183301) (lf 8121032807) (lf 3441023)) (node (node (lf 12013887651) (lf 1130534359494672422) (lf 12013887651) (lf 12013887651)) (lf 12175328513094859710530) (lf 2007251) (lf 119859653066816)) (node (node (lf 1062944631225090188) (lf 8560172030501967134728) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1008921229322191048) (lf 3547567) (lf 123157516910646)))) (node (node (node (node (lf 872488965) (lf 8265060184905422045248) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 972878683977744396) (lf 16040583343) (lf 16040583343)) (lf 66526963769417) (lf 3195157)) (node (node (lf 5570224147) (lf 1130534357481406472) (lf 5570224147) (lf 5570224147)) (lf 12684992669) (lf 7181492323) (lf 3195211)) (node (node (lf 86322065875085) (lf 1103509462390210586) (lf 86322065875085) (lf 86322065875085)) (lf 126457663258818) (lf 130307900137643) (lf 8043618171436002656284)) (node (node (lf 1324114369164140578) (lf 134705745166440) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 5436448837) (lf 206716307046488) (lf 128657491050586))) (node (node (node (lf 13221601413) (lf 136352864600136) (lf 13221601413) (lf 13221601413)) (node (lf 20669939732) (lf 936853181466918944) (lf 20669939732) (lf 20669939732)) (lf 122610245001371) (lf 3326241)) (node (node (lf 1252030385236402194) (lf 1103509461450686476) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 864796144299327662) (lf 130307766132901) (lf 3539301)) (node (node (lf 6375596055) (lf 138004682096672) (lf 6375596055) (lf 6375596055)) (lf 99135754527527676485861384) (lf 7449960551) (lf 125354795368476)) (node (node (lf 10994736874783114616866) (lf 1130531062973005892) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6376005711) (lf 2056381) (lf 8043645201829859950636))) (node (node (node (lf 1207006484530044932) (lf 128657893703776) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 100617327796375) (lf 972878685722574886) (lf 100617327796375) (lf 100617327796375)) (lf 794719) (lf 3211569)) (node (node (lf 118759605059732) (lf 1103496267847827476) (lf 118759605059732) (lf 118759605059732)) (lf 5033730115) (lf 131407277777063) (lf 3375481)) (node (node (lf 1335331) (lf 138001058676774) (lf 1335331) (lf 1335331)) (lf 128107668971721) (lf 131407076245678) (lf 112162400469046)) (node (node (lf 1417261) (lf 1130534362850115672) (lf 1417261) (lf 1417261)) (lf 53331750412361) (lf 141303889002688) (lf 8412553067204515938358))) (node (node (node (lf 148439304618014) (lf 1130494775062216712) (lf 148439304618014) (lf 148439304618014)) (node (lf 1414164371814629402) (lf 1044957171689521246) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332689952801) (lf 3244351)) (node (node (lf 120409073901723) (lf 1130507970141470742) (lf 120409073901723) (lf 120409073901723)) (lf 112713432342723) (lf 8121032777) (lf 100066027552796)) (node (node (lf 6778298403) (lf 1130514568553513002) (lf 6778298403) (lf 6778298403)) (lf 120410282221763) (lf 2023635) (lf 1638472)) (node (node (lf 1433647) (lf 5534689831825006821388) (lf 1433647) (lf 1433647)) (lf 1008921229322158224) (lf 3227913) (lf 136351656640566))))))
set_option maxRecDepth 524288 in
private def p26441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24fc5c2819516ca227c0f5898d12ee05940dd810d16c2248c01e8b7d00e208040ef85b9169a0b0415f82c9044e2cfc32e89d70bc60eb41d385e10c9e270c4e681bd004a0b7c074800c8c8b2cf43224b65837604345b08923134a034c49f810f11dd19de10d81690cee06aa0ddc1bb127d2d2609b80be93bf012401088ee837716dc5a68b8901162d9444f8b8d048a269412a80d91212277c0dd80bf0c4a178c31b815708ee11f45a44b8d9712022c5c28195169a07ac4c682010b7216dc15f82c902aa18dc2f1861100fe2cd45a34b65970a06540f5898d1712086c4bb8165040216e416082bf05922d9a160cb85032a07ac4c68165040209145b282c095c7089c571819a97171bac3224b898b7e16ec2dc82c705862e1e13682da970b2dfc0ca4b838dda18c25bfc5bf0b7a16e42da81f903fa085c5bf4b7d832a16fc2de85b90b6a020c5be81f9170307f45bfc16b03b92df60ca85b90102020c16182c91662077c2df85bb0122275c49f82db169a094c4bb8203167d2dee1e9847496f303bc31885e58bca2dde309807e832b06544d24b758bc62dce31b8156965f16fc2dd85b9165d2db60aa807f16d72d0431b4b618b7216dc0834b5f85b60afa0cacb51131a06540f0895703c6230c01e820116c216e42db893f169a2dac44f8b6d021a01bc0408b31020e091412a8253124624244bb809d02ca2d7a5b6cb4d04022db40a68149028a278c4848923166a2dc604e807f0c22184c2f185e50c6e18c45b7c15708ba03ba5b6c2010b720b1c1618253059225dc0b28b6696d700f42df808f031601bc00a80d3024a2da60a28b1e96c306545a8898d0b7e16e4041808703fe086c4bb816503c2078c4ab88c3007a01bc0868b61057e0b2449f8b67113e062c0698015163e04925b3cb4d02aa18dc31d85e30bd2184432285ff00fe06740278049099e0f8401289d7157e270a5b0cb51131a06540f0895703c6230c10d897702ca07fc043824504aa2d844844b65833619142f185fb169a2d7c5b1c00100912d8601e818b002a2c7c4918137013a2d7e05f819b16bb18a4366864a96b702fc0248b598c4a2cf637585fa964318e43a8c6ed0c3d1b4e1c983748baf0e9c1c641bb812e027459041b98bde19320cac5b70ea206540a6846113c506562da87570b721d1c5a8898d037206ec36987cb093216dc3a8819505422cf415f82c3048a086c4bb819b0c9217a430a807f166a0dc42eb851716af1bd4362c6ef0d892cf616485b50eae16e43a38b51131a06e42db8751032a24fc59f89d716860eec59a8371167a278c4e6847107e60e325aac64d00fe17bc30c4b538b7216dc5a24b518b7216d45a7c21703b106565a6893e831b06340088194969b04b42dc85b7025e04c44918b4512112d2e0b2819a969311c44f14b4788ea278a160c2c112112d16054810a9687089c03f865d16831bac3084b3f8b6e16d4113865d0bc6184403f83bd13cd2cf62dc85b7044e197433185e30bd6184431e807f166a278c238847702b2043459d810712452cee086810f022223bc4618b39807601ba59ac5b70b6a0f0c4f3cae513991b4e4f385830af60a84369821b0eb22a8c27884ef09ee1d52369c6d30b720b1c0a68b3513c52cde58e8956966b16dc599c4610ea12cc62dc8b2b8102020c1634b1d82d206aa4f3c6d30b720afc13989a48da7279c2dd857b0ae61b4c13885ac8da7279c58e85a9134917d62fa86d293cf279c5958758965f020c596c2db05852cae2788b1d082e0a84594c5d315df2a7c2cf49e7963a1d644f385730b7a160c262834315dd2c9e1718320964b004c00c818a964700e455e4b21963e248a58ec2c116392c7e2dc85b702152c764ef89090b6e10444f1814d16370f5c23a467784a62692160c25513490afe1608087057d17de2fb867696032c0433c4b1982e605d42c74b17853a2be258ac5d50bf317e43784b1380c60ee257ecafd0cf12c4611f8b0f8dc22c3637786688bf317e436f85a2961705bc00d4b09807a063a583c5f90d0e0b32582c6870ce31bcc3384b038de22c0637986668db71b6c2b74aff8082063a57ec6f30dbd17ce2f9867504951abe37986ae95f716e4146828f0472075a335c6e50cd52be6031812695ef085c0ea4af5842a075a579c53107060ec2200c5d10ad61bc437986ce87ef0fdc042840095e30aa41244aef89fe1d2a576c00f002e0c3a575c16d02d62b82574c28d15c205ac573c21703ad2b161758ac495cb0f4417583908b6717642d94ae38c8a1bac32e42918b720a5c1484ae18b720a4256fc081010a11b256ec29b0b992b6e366862895b30c7c26cc4d909c2163a0b7c16d02de163a56bc3d106392b561e9839095a70f6c0464ad18bb616ca567c5950b612b3600b80ba95970d8c02a4ac986ba0152563c6eb0d492b161e88388958716ec249448989121732560c88b0872225a55fc3cb068211be171831e88d711bc044846a956f0f2c55b4abd81260d5c02a4abb87960d3418f4ab987960d3418e4ab7869a0ffa55ac5390b0a15dc559c29f0b992ac614e85cc955f05c40ea4aad8b4212e437086b98dde1ae2555c5850aee14e42e64aa9808604aa54ac4eb15292a9e05380b102492a961f683f501192a8e2d08aa18ba62a7e36f8a9d8de61bc254dc0b102092a662a1854500fd2a5e11882a304f92a560b882150365) (q (ReplayFast.packedGroup 6 0x19ee377867a983304c40aa80bf1333266431d4c178d9a195260ac5a1045a2c42609c5b70b7611ac23a83ed0925304635686850c1d303e1e58c0d85c60c72605c6e30d1530260b8821503b9301e23b846a980b1adc2f64bff96a616d45ff4b4180fe2d040254c03801e00cc095810898031b3430b4bff8112051c48285cf17fb15744844bfb8b6a16e44094b0786960fea33ccb070cf11b8e37286e297f3186403f4773922a2d4c47f42d58b6a16e43b985bf0b762fe415082a705561df43b3826d05a92fe62da85b90ee616dc3cf84610baa1bd4377867b17b92fde116823e97e707744be47e9859216d42dc87e917e52fd62da85b9100e1fa615585b5054e1fa25f9c2a90fc12fc65be8bef899e155a5f6c45f0ba92fae116823c97d326a41e289b497cb16d42dc8be497cf05141634be583b6076400a8087163d2d4e0a18b5297c316dc2dc8be097c716dc2dc801f004222cc46b8be18146047c0844bdf84620aac13f4bdd845a09fa5edc5b5043e2ece1e7855c8de31bcc37885d48c3f187c37685fc966716d45998bb301d12f66116827f0cf21bcc36f85a09783244428a8918965f02045974ac1958221d2599c21f17822ccc2da83db0ab92cce2db8b3313392f5e100820312b511c61ed847097ab2f2c1634bd387862ed25e8c08f17312f3e10f8bcd8b6a15725e4c0a316d1231e0b4818a914f020459c4115822a231c451810f114d231e08c811111890456463890b022a22a25e0cbc1043e16e45e4821f0b6a2f2e044855c97930b1c13682c2978f24cc0988900978b04b4495812f026224445a988fa978702fc04e809911892f0607485b51765193e375864e92e71ba42d048ab92e622ac4574bbf829a11d25dec5b70b6a2b944bf45e9840e01fc30a85e90c92151c5be42c1842e16e42da81d903ba077c0af82c097731b743244bb7817e23ea5d9c5410ead25ce0f381e3128524d62b389348be318ec2f1c6dd0bfd06ee0748207032a16e45db81bb02922d4c12a890f057e24a4164812f019223340878b6c8377065447b80e9176e081c2dc85b50376256c10b81d903ba2dfc008816b125225040988b8d10fe159c2b2808f00aa25a41b189728377065447b8bb301d22edc10385b9125204c403f86110bc618dc5dc8245057e2cc416485f1037622b40ef81e1128200f40378bbb821a05525dcc1310bd62ede2db85b5078a2ed657289649767025c04e8b69121d2ec604482c6975f16dc2da8ae4906316d42a38830975b08f45d5cb0f0b4122ae0f088aa9753008402446698cd208f2304c6ed0c112e9e1228b4a974b024401e806e974705945be81bf1743191c5cfc6ed0ca123264648648973b0f5c5b84b9b825e044403f805d0c221bac3034b99806601ba5cbc0c702492e562df8033006a04a25bcc3c916f12e4e30a807e9723159c4c04b8f82be07725bec16503392de62db85b50bad2d7e2df85bb0b72161c2bd826916bd2dc62db84748ce7085c0ee45f183c606ea0cac0e9032a19cc2f8491395ca246245ac049000202fa3e9c0371595197e376865e8e170f24046467396fe2d4410d85b90b6e16d412982c703560224096814d028a00640af8169072219cc38588b50fa607840f188aa916b081c49988b51232272408883c716e11c2e2df81270b6e22bc4a18911125625fc4c381e7022210e4385467382922d4433988fa832b086c0ca816916f203a42f8c5bf0b7616e42f8812d029a05240a282db057e09144894b2d924a01fa2f5c5eb00fd266636e862692f316d42a0877c9227081c47e8913013a02fc5be89258c4e232636e86148bd717ac30b45f1843616fc2dd85b9165917be2f786648377081c5a14195843616fc2dd85b9037617c42df85bd043606540fa80e9010204b40a68149028a25e4106899911ea24344928951078e2dc4086810f00de00ec4644b8d80462e260248b8580fe2d065a085fa933303a410d81950be225e40b1812d011207845bc899896fb26741e3807e933316dc2da856713321f4c2eb899496f3094c0d54979843606ac129897896cb1b3431a47d3841a0f1428a85e5837e17943284673802a2da400c85b70b6a02240a68149072223d44788901120a078428a84390fa517c62df85bd043606540fa80e90be2094c0d3867316f22d944bc4b798b6a1eb62a387ac96cb16e40db854f0ee119ce2da87570a9e1d522f8c01516d2006400885bf0b7a086c0ca81f5032e16e42db85b505420afc59882c7059201bc044812d029a052408683910be223ec48288f5040e19ca5a6c1e1168517c62df85bd03ea16d45a68b650a2a17c43b34b65841a25244e4867383c20f1c5a145f18b7216dc2da85150eae1dcc3cf8231049219cc2f8867b04fe10e40f08950969b24444c3897f040e02741e3843916f106562dc85b5169903a62df85bd0b7216d40ca80e90cee086c0fa8b4d82e2077233bc0e912ae25dc0b0819503be16fc2de85b90cee01e409681f5042e0b1c1618b3d848a0b2457145eb8bd618a405f467781d2255c4bb8161032a077c2df85bd03ea0b0410b8b7d07762cd4046814d13c50b0610185b900fe2d0c30a82c90bd20afc3248245033503a65c2819503be16e40f5898d040203a4096814d13c62cd403f86150bd2192433b897716862d2c1648245057d03a62df85bb0b7203a410d81bb858e0b0c12982da81d3) (ReplayFast.packedGroup 6 0x20c2332c14f0cca24ec1ef812d0112021c2da8c1d078e0b042f4892a8ccb05344984629863e0c9c02646258dde1b642b745ff854e1d6a2f0c12d183e18a4366864b16b5152636e8627183d117e1a483fe87bf053c49442a5855230fa0ddc5b70b721f9c1558804829f053c15283df017a022404385b516be15740dd43df87be18ec31e86dd0d9a17fc32486170cc6012400f8003003a04b404480870b6a080c22f807f033a04342a4855d16cd117e09680890102021c2da8203044e01fc0ce81df0a9201bc2ae88c287bf04b40aa810d02b618940a681b30102229c08885e10cc2199422f86dd0d6e22f44a885ff0c32080c01e80710092013c03f802507be306c4dd48a788be2472312c5b9036604b404385b5129217fc36e863b0cc2056c0aa85e10406089c0ef81e103b224422f0c10d029a043c088845f117a239c101822703be229a0a7c12d0bc22c742f080bd0366053c152812d121e258c04e8c1f0c4a306431388ad021a043c36e88cd0cfe229c5c6895b04162fce13d82b28bc302f42c3857b04d60a942f089630b7e16ec16b8bf5171e15044bb4b8f8112021c5e64b8d83be07ac4a082050046089c02485e30cc12e160ef82268c4b06cc48782a5025a021c2da85b902220554312863d04f61b344ad860d03b2077c59bc01f00b5189604e8b3701d917862df85bb0bc20b5c5c645e1848e2f8c0968081171e2fcc4d585e1003a007c01288b3134e01bc03881df075226a410183bd16850a9609680810b720b241528245057e18941238b8d171e2f8c5f989ab0bc2007400f80251166269c03883a91352080c1de8b85009d17860d98915013a02f40a780890b6e16ec2da804b0bf61bac2f0800d05ba0e4423589a909260b7c4d38c2586860c725f9cb8f0366245404e80bd029e02242db85b5184a012c2fd86eb0bc2003416e839108d626a423b8bf2984b020400e801f004a22cc61289a697e706cc48a812d009617ec2ff86eb0dba178431d800d02ae0b7c61989a697c7021c2da85b902be05945f94b8f817a06cc0a785b7064e2f8c4d58b8f134e0cc44d6848508d530ce040810f0222235c459803b184b0eb40384b8f811230325c6c1b30b72091415f8247017a053c09680890b6e04345c681570c761b742ff804f064e11ac5f189ab090a26b41988b8e97c70c9c044832d171f30344d34b8d836616e412282bf017a053c2db8c06966f16dc31886ed0c72301c0ab4625859216e41528245057e0aa44b142a5836604b41528b37121e307c31286290dd61b342fd8617171a01fc5c7894912812e3e0408049003a007c456806f03d62f5a5c6cbd312de05341658962854b0a9459bc12d163b080c45a42a58366043405e812d0b6e16d4487809d183e18a431386cd0dba185c31980ed01de2ed409685870af610e44b7814d04d6258c3f482a506e201fa0d9c12d010e16dc2da85b9028a2e3c61981b3163a258c4948c4512b62f940ee81df002a042408682cb1886055460c863d184a1b34466860d17c2016c4564b1d8112021c2da8b37163a30240a2812d17c625f46248b8d00fd31266048089010e16d4109855d13192e366198c09125605144be81b317192f8e0d98c33028a04b4624800117c602fc1058b2c9893080461ac12d17112cde60481b31866051c0a2812d135e24ec4c3820b166e01fc5c6c6110c2a1bac36e86370c4e0b2c61a4b37828e16dc2da8c4883672e3c0a38145025a16dc2da8245036625bc4d78c09130e082c59b8951171a31265ff8c4795ca27225ffc089010e16d41e28bff13c506ce5c78145025a06cc4b1892917a631144ad8be503be0b2c1028b42988b2e3c07382d50112021c2da8baf12ca14542ae89769887007c01088ad17c2233261dc0250666012a5e9c5b70b6a2f4a0d9c089010e16d40d98b1d878e157459a4949804601224a1c213131906ce12280870366250c58e85b70b6a2b944a44943836630241228145025a022404385b70b6a06ac00c8391135230ec4bf41b39812091407382d5028a04b40d9851512fa084c59b8b8d12852cde0438b1c8367091462181b309d609140438b368367022404385b5036615840b48956988730240a2812d0112021c2da8bff136a263461dc20b171930ce5c780e705aa2d4c47b8c0911f62ebc48085151212022404385b517ff13ac2b04b8f97fe30cc0968c3b041e22d25adc0870b6a16e45a5819b171e24aa45ac62b0d6e19340cd800700062d6a315c6030c5622d2620c3c71669232646481a0987730cc0a28147025a16dc2dc8be3126226bc02485fb0bfe1bac36e86250c7602fc04b845f187530fe2db85b9054e1f7261ecae5126530ee084810d02ad30e63668680986b04b42db85b9017e055404b8c34986730cc5ff4b6b80fe2dac0ad4bff96a6051447f808717fd30de2db85b507862b944804c33828a091c5f180490bf61bac3088203186530d60868108986705140a389af025a16dc2da8ae5135230c61e1807e985f0f0c5d789a88caf1adc32b4c2d924609ec4c646938dba1a4a615c16b03f12c3e2d08b0f17d530a601e81eb184f05ac0c54ac780fe0f9c5638610984b026c04c890f16a623da5e1c5b70b722f0c05f80970211231e02088c69847016c0258c218bc6182a60fc09d017d3006600807e8cd31bbc3344c098b6a16e46044c1d8aba24fa60dc3ad13a1))) (q (q (ReplayFast.packedGroup 6 0xe4c1fd43e380ee16d42dc8969130226ac107821903ba076409c81b382be077c5b3407780ee0f041de8c55183a250a03bcbb50cee159c5da80771812244c5fe8c4d027201fc30986ed0d3e194431886110dd617ec07381b280ef0f8c0a785b718ba2ed46268567176a154403f86110dd617ec1f1894312ee00140268327065a30344e1400580fe184c376869f0c622ff400e80050002000c00f837501de2d9c4618393021a077c03b43e3976a0f8c6048913189a04e403f86130dda1a7c32886310c221bac2fd8c09176a2ff407383d70cca173c0d943e387ae316c5da8551189a2ed404585b50b720f8c0ee81d902be077c6338b6780fe185436e864917fa2d0c0cd824505490f8e03f86130dda1a7c32886310c221bac2fd8bb517fa039c2b381b39286263461681b316ce0f8c1ba4bb5976a0f645e74bb5976a31b61ec8c44976b053c2db83d918ba0f642da8bb512c6279c1018c6b12f92ed6102807f0c261bb434f86310c221bac2fd83d917fa16dc2da855718da09ec5b380f30012001c1f18b3506ea2ed2636c3d90b6a155c2ae821917de137419c898a98d705945c74677832a159c33b4c698bf6013a5f7c5b512b62fbc6294b6797fa2d9c0794c678ace25da5c8cb91131931861eb83d918c2318c632c5cf0cc9318e1e589aa98c30f641e589d698bf0f6c1e789d098bb11d462d46658b6e16d42dc898713c62b9413d8665139126664cc815a98b704e409d89ae9193232403f4c5984122d2a62bc6ed0d3d31562db85b5077e0ef46234c5380fe184437585fb009a000c3f44c51979e26d2627c5b70b6a0e42626c5671369312e19683e698930b2c4034bfd98662ff2622c5b5043a157261fc3cd07b6275a392c2cb0e4930f60a78b70986f057c3f44c33829e2e7245ac247116930762db814f18370f6c23a4bfd8b6e16d457284310866272259ec15f167926d607489b497f7007c02f4be38bc6194a5e0c5b5171f2fbc3f4483183c620c259dc5bf0b7a16d42dc81d903ba02340b58b3a971b0f642ae4b678002012a5afc3cf17992d6e0f08b328ac30f642b04b55843e157259dc09103f92cd626787e895330f3c4f3c5b5137708642ae49a5930e22bc4c0843916f225fa30dc61b00fd25e648284391201254648483c51201244e4668912928716dc2da89e6922725f410689b491ff0b545e0892291ef14541bd48cd8416250a33fc24503550dce2f186a88367082c13d8009001603cc1b981c2829f022404385b50aba06cc49f814f0366065460489310cfe24ac28a85b70b6a30f233fc2d5125609ec5fd41b3829e302404480870b7e16dc2dd85bd0b6a15740ca82d7119a06cc16589b512fa15944d9867f003205a41c881f5135214543ab467f829e021c2a4c4e3035906ce0a780890b6a021c2ae81950b7616fc16b88cd18121bbc0d985bd0b7223fc47b8923131a20c40fa8169029e30240d98c2d124604b404381ab134a091412b82b31212152433f48f7825a23da47fc12d136a23de2a58b42919b02242da80870aba089446689791369233611285b90ed2089404485b5010e15740d9814f181225e461648a78c2201fa418c2cb04f61eda377c201040a25f20a7c089010e16d42ae814e8db32444314c1650fd117862db85b50786244a1efcae51351053e0a7814907be15462a882110426258a2a8c977041e26d21efc14f02920f7c09680870b6a16e42a88977127e26d44f18b3500fe184437585fb0bc226340ee816b1292255a2f0c1b3124604b459a807f0c261bb43288631010216dc2da827b02ca06f40ef8b3b01e210e44f34551829e05241ef81b30b6e16d42a8896f135e24742f0898704f618a41e28c468c5317844c38165025a16dc2da807f0c261bb432881c30a2a311a2f0c12d0112021c2db85b50b72077400c815f02d60e444a889c900460f143f4807f099e184437586288aa3053c0a485510db2178437785cf12c51bbe37781490b9e2f8a377c3c7025a01fc30a86dd0c9216ec2df814905ae1fa40cd8245114e20c4377893308720a92453c4cf0112021c2da85b912fa077400c832490630b2c37746d9829e05240d985cf122915462dd85bf029e052416b83c7036604b42a8890f122a242c0b282cb0db118a62fd86288bc3022404385b70b6a16e41b48391003207745de4551878e04b403f86130dda1a7c318814f029216dc2da8ae5078e04b42f085cf135210e428a85508bc316dc2da85b90bc224c2332c515102d1786499827b0a2a10e440b414f87be053c09680870b6a16e447b89050bc230dc33288fb03ba00645c7890904221fa404484cf06491fa65aa819c8ccb053c04480870b6a2ff40a788f704120f7c4828c37036623c40968baf120210e428a88f300fe184c37686310d3e15461bd8009022603ba1efc14f029623dc0a688ff0b0e15ec13583df0fd20a942f0820f025a154432686b70c3201fc1b88baf1201154610782a903350f7e0a7814b11ee17840a688ff041e161c2bd826b07be06742f088ff025a16fc2dd82d717ea2e3c48485510db1178604385b50b72057c0b281dd11f50f7e0a7814b029a23fc2c3857b04d604b404480870b7e16ec2da864d0d6e186416b8bf515322ff20a7c14f07be199410782470bc206cc48546658cca053c49847e7810e1572377c3c70db3084403f86150dba19240ce853f099e) (ReplayFast.packedGroup 6 0x16e410d82c704a60b0c2df85bb05b50a960a785b70b6a16e415281ff0582042c00a81dd17ad0b060028203121d0a961528077000a0b54160854301d10b0615283bb179e01da152c00505aa01dc15282c1042e087c074807f0c221bac2fd88f70a2a17a44b242c18b6e16e40a7810b012e2d840868b5300ee0b0c16382c9048a01fc30886150dd61b7431b862702aa02fc47942a580ee0a840028919121e0a941dd83c518a10a960028077029e16e403f82c10c2a205c48886dd043e19245d382c680ef16dc2da807707be001403b8773122a16dc2dc814f0216025c00a82d5054a258c604897d0dde14544da821d0aa20f8c09f89af0c330f6c62243e387c601fa2a8c3bb18890f8e30a86dd0c4e19fc05f42a5800a01dc3b982a5026224c2152c077000a24542db85b9029e042c05188d7175217ec3758611040601fc1dd83c30cb901de2da85b715ca001416a862b00ee302440b8b530da618ac03b8c09102e16dc2dc814f0216028c04b8017002a2d4c46682a51202237401083e300fe0eec620847513910f8e30886150dd61b742fd8627009602fc193824507c50a9631580771812205c2db85b9029e042c0518097002e00545a988cd054a01fc1dd83c3078a2d1a152c00505aa302430886150dd61b742fd8627054a14544688bb700420914025832707c706ac045831c854b184437585fb13bd01de002814f0b6e0a9458d8076854b18ac2a888c516a625043158551118a2d4c2db85b9029e042c00a809707c6161c2bd826b000a0b543bb82a5078a0dc430c42a597ca16dc2dc814f0216025c5a9807f0c22185437586dd0bf6189c45c82a518860122152c07f0c2a1b7432486110dd6181c0ef800505aa2d0c29f82a50fd206841b7800302c2091c02f88f503d622923bbc777187a23ba462c005029e248c40b8919121e0f144628b9d00ed231600282d500fe184437585fb118a23c4123853f11912316002890901422ea44624909800a2524024890d003a00940b5801b05c6245a47dc2cb02a90f8e2da85b9011607741f1462b87b231141ec890907b2053c2db847507b2250c102862b188625bc5e98b888c570f644a18b53029e16dc2dc810b179a086400b820511f60c944928165099e2cd45be83c30c9a241435b82470c5523ee45a88fa92870814002814f0b6e243c23a800513ce24440b285b500ee24742f08b8e92832594492c8b512012426002814f0b6e11d403b48f78b6e16e40a7810b01462ea446847778b6e16e40a7810b012e2d4c00282d5078a14543bb48ef800a01dc2db85b9029e042c04b8b5313c622e46208b2c9187185c03f4817800a23fa1f1c3bb000a0b5440b807f0c2a1b7431388b90a2a25941f18900917324241f18976902f0eec3bbc95b11f6091c03f8925176d1db60108b408da704f448489010a2a23ea1f1c247017d01de09e8141120a2d4c48e400597fa0f8c03b83e3000a0eec5e7469f859620121f1c0050776053c2db83e3185e197623a89ae87c70f8c13d85b917fa16dc3b641bb854a06ea1f1c00517fa053c1f18c410c320f145ce865c8ccb0b2c0dd465d8b6e16d462346198b7e16dc2dd89b505ae24fc165877687c700140268bbd078630744c3404d8776279a002cbfd000a013403bc0e90b6e16d403ac5410f3d01362da8005043e01dc0268bb318da25a2026c04d0402053c00285b9043e0b1c12280770b6a2d2c32686b70c3201fc09d8c5f0ab9013603b8005043e2f6c0a785b9058e091416182c90b6a26046048b5103ba25a40ef815f04062b8a002c07717fa053c2db85b51282001460486ef00fe184c37686310ca21a7c02683e30cba26ac4da8ae51352145447b83790012002c1c980ef037e04340ef81e31166024403a465d8dde250413d80f301e21974003809b021a06f40ef81e303c21b4c2e78b9d0cc91b4e47788c312ae0104456465d8b7216dc2da88170a82275a1f1c04d00ee00146048bfd131a260463081b30aca262a0d9c34b09c60c8a026c0771282001460486ef00fe184c37686510c6206cc1f1804d13550f8e10e807717fa09ec07980f1000e026c08681bd03be078c0f08b5f11c222e44a68c450082021403741b398122604026c3cf1889001603b894117fa16dc2da83e30aa201fc30886130c2a1bac37686dd0bf618c434f8649000a01344d58963136a2b944d48b7d11ee133c16f8abf134d01364a08bfd04f62d8c079400580ee25041f1855100fe184437585fb17fa053c2db85b5000a26ac631896312fa2b9459d89a9010606cc55f89a7004a01320d9c07f0c261bb434f85830af6133c27787e906961b4a002c3e3000a25dc61985cf12dd00164a083e30aa22ff44e181b30cba022c267854700fe184437585fb12860014026c04d064e0c8a4e1c3e317fa26346198c648cbb01fc30886eb0cba16d42dc88c90fd209140af82a5170a076a0d9c5b50b7206ca456c09100dd06ce0ee81b303b10f8e4a085b507b20f8c10089c3115a31ac4b148ad80fe184c37686510c620f645fe827b01e603c4003810d037a077c0f181e1178222b24e1c07712820f8c10083d90b6a31ac4b443e387b20f8c4f3897c87c70f8c4a083d9040a279c5de895b17de0c9c03f86130dda1a7c1ec8bfd0b6a15742ab8083166a1b4e1fd800b0da5250609c812f126122b64568ba51281244e2da8bf08cef)) (q (ReplayFast.packedGroup 6 0x6ec07382d506e208145a980050b6e16e443f887110f2091c09e82cb00fe184430a86eb0dba18dc313814f10da028c5dd8108829f026405f4115800a220a02cc059037501de01a85bf0b6e16e4601405986de23f402c824712bd016602c87e2809b0134604807718da23fa03bc04d181200142df85bd0b6a01dc44389a912fa31b44da8515029e024c1608055006a00dc0198b9503ea22ac08a870c858326d4002888706c61ca20a7c077009a31b434f40778b7616fc16b804d181216d42dc8077126625fc165827b100e1a0430c8541139901de2dd85bf05ae013416080770126053c13d84590fb115460b48190829f024c2dd85bf05ae302449582cb069a053c49585bf0b6e049c2a888ae87bf0ef41e289d680ef01342dd85bf05ae0b0460483df172209ec22c80770bc216dc2f4c081010a11d22f0cc090b7616fc16b80770b6e015432e85b7084a11aa03bc5e900ee09ec49d82cb0cc911662db85bd0b6a16e401a8033172a00e408a83b70e3e1c8c1b7871a87bf31b402642c1981219fc30c82c0809b01344878919122a081416a85b50b72242c09982cb07be18c447f8923078a2d0c0ef853f186e076a1efc04d122a243c102890b026624742f0807f0c221bac31b82cb000a21d41ef845911fe248c35a8565124111662da83cf0aba155c10c84cf0db10f7e48e890b123611fc0ad404d809a26a4498812f08b22fa4396899112c6080c03f86130dda19444da8005110e1a7c04983df0d6a25f21efc203000a221c2df81650a2a06fc0ef81e311660f7c5cc472d936a1ca62b289b28d6b024c2df85bd0b6a16e41b187d300aa004401981fd03b51a7e4da8567135511664b1863108b1192601b80548c630f6c2da87e716e11166498812f135e0f0c22c8a99079e080c03f86150dba19244be820312251166498812f040626bc1e1807f0c221bac35a8439135611fc22c4543845a09f222cc113072e116202cc2a70a85013602685bf0b0e15ec2dd82d700b218c44e6893305961ca44e4814b04d615045fa463180b218c40a585870af609ac2dd85bf05ae10cc0dd46658b6e16d42dc8805100e10e428a89e280b3013410281390b6e016449982cb0cca1ca44e4847507761a7a394c5cf1399199649982cb139a16ec2df82d70b6a16e44bf827b0a82201a02cc04d0b6e01643188665127e11d41e689348ccb081416581390b6e19941e284750d3f16d42dc808b03b2077c5a14665859604e42db84750b6a16e40458c3f03b2077c59f4631809a18c433285bb0b7e0b5c2c3857b0fba24ea332c5bb0b7e0b5c2db85b5059619942198541105d19962c3857b13c610e43324631800a227c2e788968aa304442198728844316fc2de85b50b722e040ec40598b7616fc16b804d044201641608551011e0f5c04645518b7616fc16b81270aa209ec2de81f908661dda2a8c2050b6e24ac45782cb022215442268728858300142da85b9113e220443c851504f6312202cc04d0b7616fc16b872d05821a7c33f82050c6201dc4b7404d8b6a016410c8bcb0b7a16fc2da82190b7207640ee816b03fa077c02682050272203404783d901192036002887905962d0a02cc5b500b21f8604487e68fb30d3402a472d8b7616fc16b82c10bd1016602c897f04f616fc2db85bb05ae24cc1658c1b0d0316dc2dc880508c2272202cc059079e16dc23a82c08aa304e42db85b5115e24ac08882cb02b21cb4394863d06e23002160c5bb0b7e0b5c10281390b6a16e433f869f0fb209ec2a8843912760b2c403837100fe185c366868117e60b04066899c8aa316ec2df82d70b0e15ec2a847dd887215462a887bb03751f6602b85bb0b7e0b5c1ee85870af624ac4d286658cca15443ddc0cd04d51a7e2df85bd0b7207e4093869f04f61ddc21c893b106222f23bbc5b70b7220143dd82cb03c622a234fc5b7115e24ac4c38111059610e4394467f800a16dc2dc888110f22b0413d869e80b301644ad827b0b7e16dc2dd85b905ae24a416588050872306c4b745518b7e161c2bd85bb04ca0b4c0dd40598aa208142df85b70b760b5c02c8c1b0c63023c09c85e904f605943bb86130dda18c432881bd03be2e6433f810d01e203b404e89788eef1b4c61889d08da70ef403f467f811e16fc5cb8b988bd316ec24885b71256261c4c082cb087211fc41640598b7616fc16b85b70b7a0ed40938c1b0b7e16f40fc85b70b7616e4248867f04f617a421c871f101a205440287bb00b2054c454467f8b761244457892b130e26041cc82cb08fe207a2a8c005110209ec2db8c1b0aa101de21c85cf00ed1976249846a8c57109424945e98b7222f449d89d102220e6438d45518b76124400285b70b722b0444b888f10f211fc40a45438b6e16d42dc87e10fba0dbc3ec43df81a60492160c43912f2091c4b742a58e1e0aa438c414f8066015203bc9e30b7612444eb85b70b7209ec2e7881508fe24fa002c077058216d42db8ae500ee053c2db85b50b720f7c08580150ce60f7c5a980770a8603a4152800505aa2f1428a8bc68a8701dc0a785b70b72087c16182c70592091460d85b70b72053c085809716c204345a982a50a86306409f893a8a8723cc09a890487bf0a9403c8077000a053c2da85b9121e0f7c5a8821703ba077c1618b3d058d0f7e03b85b5102e087c5c642a5975e01dc15282c1829e) (ReplayFast.packedGroup 6 0x110a468c02300950f7e25883de919b005c05280a7064a139627284e90b1d0bbe17782ed0b1d23161e5831e917b0d2418e48b983be0632459c645033522be1a2831e91570efc34d48a982920232453c5930319229600f832d0742227e0258c2100b9226e298852a912f128c262488785860b1414c8886912711dc236488f885a03ca076c27b0416016432780ed000e070a076c27b027203b2445c2c5110f08cc570488385720232440c14d106119060b181bf0c82061243fc55f0aba12a4295487d8142031243cc017063921d60ab805d10e3182431c486d87b61ca2434c3d7064920c610f8ad2905f0f5c191482d894614aa40fc6210c15205e19b8483009e20562f88156901b0b8c403c3d70639201622981568fcf2fac580827c8fc70e8402e47dd81262b2a3ecc01f00911f4e1e5831c8f7f120c0ab46f389821bca3bbc44908e907c60f881ef0b991dce34d8b728e5b2bac0c54729843e157a391c2e306491b565dc86d48e3f178c025446f87b211ba38dc3cb064907de29981f483e707dc2e581f28e1b087c16146f385c60d1418946ef8a621732376c05b0d871b0c30546eb8bc6013a372c091075a01ca36ec2e306251b6e29981f88db32f8c02546d78d1a0b32174c2e905ce163a36ac13b077e2e4a369c13b0d351b360248b590cbd1b2610f82c48d87178c02446418c82194a360c3530c911af62d4850c8d77195461c82b28d6f004c56646b58b722ba2359c13116391ab61048ba28d471b9436d46998dca1a6233ac6e50ce91a7e37286ba8bcf1b742f3469d8dba1aca320c6dd0c81188636e86208d371bac453468f8dd61a72346c68f0d1919f6347867c8cdf1a3c337465b8d1e196a34bc6d50d911a4636a86c08d0b1b5434d46838daa1af22b7c6f30add1a0634286ac8cff1a1434b46658d6e1b0a321c6b70c8518f6366863c8bdb1bb4348456f8dae15ba006c5ed0019179e2f3800c8cbf02745a443e3825e0f8a0d9c3cb036516ce2c885b28cbb164456746518b222b42326c093156d131e2c984c68a4f16d4293428d8b720a322d5c5910b5511162db84448a5716d429544478b6e111a224c5b70891110e2db8442898b164c26244cd8b261332264c5930991132e2c984ca8a5316d4294452d8b6a14b2292c5b50a4916b62c885ac8b6316442d845af8b2216ba149c5b905250a3e2dc828e851716e4145444b8b6e112a31ac2eb15ad18c604987d2800b001444f462f800a224a313c005111d1866002888a8c2f00144404615800a21fa309c00510f9184600288788bc300144384573800a21a222ec00510e91166002889a885f14d42e643e38136043c07643df895e006a1b8c5df0b990d8629c81f486b70814165822685b3197c32842d58a720ec2168c139048e307a160cc170c6906ee35b868280ff0b642e282d080ef1a1435140598dd618ba026c07f132a013403f811501ce161c2bd8b5304ce0b542dd85bf05a60d6c4c8805900ee30243774077809a01fc08a835b00ee039c2c3857b16a6099c16a85bb0b7e0b4c2db85bd0b7206ec1b8805918120d8458f8109010e02040d5816903ea01cc09580d505820f8c497436180ee2d4c00a80a30356037c041835100a90d6e026807700fe2d4c2de8361010201541ef8be106b6037a1efc5bd076a2af41db4361809a01dc03f8b530b7e16dc2de85b916c2042c051812b01be023c02a835b86c20d6c1d8436f83ce00a402d414f801a3014326407f809a039c002814f00fe1dcc44380d301b226b42b9804d01ce1dcc49889a9000a221c03b813118121bbc2df836f16c101fe0268b53000a01fc445890101a603644e383df028e10444e443df938e2d4c4808005111601dc2df8b610256023c02a84111826272203fc14f18121bbc2dd85bf05ae013403f80d301b20b041ef8087028e10bc1f18939082224ea1f1c13d05960f8a217c3c317fd0f8e2db85b907c604240868b6c87c7005404b83e287bf01342dd85bf05ae3024377807f058201dc5b0812b011e01541ef842f12721044609893a87bf0eec046821d069a0f7a217c04d16c2043460486ef058204f41658b6c85833024377804d16a60b04636895080ff2d4c002887110f204f4165842f10da026422c8147112e0f0c03f86110c2a1bac36e86370c4e056c05f824508ba06ea22cc0050b6e2d8408681550c7a1b3430b807f07760f0c23a8896885f001444085bf0b6e16f45f080a310d207e458f81e30f7e051c2178896829f01340738005029e1dcc44389a900ee034c06c89ad08b22d842b9c147082226ba22cc9ad1262258c1018005110e04c42df836f821a04ac047805506de0d344d5436f8da6120c5ba8610829f01345a985870af609ac2dd85bf05ae053c4b289331202091c16587e4829f01345a985870af609ac2dd85bf05ae06ec10280e705aa0dc40a780d9058204f41b780810bc201fa1b7c04d16a6161c2bd826b0b7616fc16b81bb01ce0b541b8814f01a6036403b836f0ae60154193845906c616ac13a4459840a0b0409e807f0c22185437586dd0d4a189c2f081470c26043422c809911c22394473847b07cd184e09e8bc3048e25b4208896e8bc316dc2dc8b610216043404b8459827a184430a86eb0dba18dc31380bf048e23ec49442c196a623cc09982cb00fe1844375863702b60554481847d021a24140a38b60829f)))) (q (q (ReplayFast.packedGroup 6 0x2442120c22b0481328e1f8808c994316442ec85cc96032c042a14afd854e168457e8542993f0f5410c8c9e82f305e40b584c6993f077400c8390993b13dc5e08c7798ee1bda64dcb030ba532661828af6992f050c0548104992b2f2c2d24c018a063002649c6c519231b442b54c8f97c21b82646ca9d17d9322e1508bf4939b27344f74c8980260642643c87d01c5321627c8aac928316444a04c8382d6132a640c4ef0a0e0c7263fc305099531f62a08b288bf317e45f646f98d2e1be42e94c7b9232168a63cc30b0312132a63bc6e30b4119b6279866c98a3052c0624b6789ea2d9a5d1c2df174523361ec88cc986f14cc61b4c038052300a5c2c13b170923f601388fc9847007c611417382e6314261cc3bd187131d60a38c249817009c6054b478a662d1a4a8c4f312a131ce15485d498e305343644c6f8b6e16e408480170b6a041c0448391028a0132495c52f12552e3e0a38b8e96e300cc5b84aaf842a2aba632cc6500e6004400981d701160e2a636c0fd088d31ae07e8c67888a16345704c65810602140eb80190715318e1ed8219011931861eb890298bf06040f44c5d8166090a62dc23304c9315600a800f0321314612781ae989b05a40d74c49894614bc263487d90fa03921adc1e106b5311e1ea82190a42156a5b9c16516e5311653a8a810a2a29aa620c4fb1881310e3c18c4189fe1eaa376c01f0dd92e3e0588b8e9063023c4184c3f82c2083c0cd48f3811e23ca0c7c16b031d30f6256801a95df2bbc2e84c3985be0e541ba4b9989ba2e6257ac17115e91bf629884af070214922acc6fd03021c0a2abc5570116156261bc1cd03e930ce01f806e96cf125c5b385a0982f046460b4c318bf2174243ac02710e92ede0b08bb6985f046c0ab4c2d83720672612c43f0209307e0c584ca983b16442154a718916173232bc1bd0cae29c260cc40f0b1d305e0f3805a982704f45f14c0582623012605c11900b93026310863290eb046443a481f804e207a602c8150091300e0f3805e980312842624bff82c2066a269c54709a52ff62a38bf98552174a588cb110b411b0e00f86c296fb08245be46c38d862fea5fac6f10b412fce5d58ad096b72d6c30b4bf181fa08cc1464bef890a03725f4c4a1098d2f9e287850d0942132a5f1c20f11692f865868242903f046440f4bd7870614925e9c53900da0ee25e7c2a70ba92f3614c82c2979719a43704bc7830212f240fc05d103e02d25ddc29917752f160128bc380960bec2f685fc8cdb2544336823c923716e448d4bc18a8e17425dec68d0df5256e14f895a977703f40924bb784061fa25dac5890b1a05ea5d9c0af014a04925d4c233174f0a5c1464ba582c208440ce471f87ce1c7c3544ba3877a0e541ba82f9173b1a4c3504b9987b20c7a5cbc3a9172b0b941c44b91840e2e4a5c7c43d02152c6658c81aa971b0a642e64b85887203ca5c0c2f30b1d2dd621f8ac496e708240d14b71811e01525b6c0e706d2111a4b2c29512c92d9e37086b9096d2d8e2dc82950b992b762ee8adc8e371c6c1b34b61893212da5afc5cb024e049401d807296970e0c1db4af789422bda5a4c4c7098a01144994b478946071c2934b3f8a820c5e24c83170a2d2cf629f849f0a2d2cee14f853900da07e259ac3010612006a596c2a905992c7e52a8a5b0a2a299258ec5db0b592c6e53581e314412bde28284c495d3109c2d74ae3953a174a56bc53d0ba52b4e2c985370b9919b6341866c95a308ac11f4acf85562a8a566c4990971135e26b858e8be717cc37b4acb8496168c2fb86e89593007c0258c2117f52b0610a817103592af601f8072956f1e543c482f70efd2a660bb81790b1d29c61008bf893cf05a40d648af85c622ba4f1c3c30d35277e10781411725275e0a289d1850e040a4e6ca71065a29da4e4c3d90645271e0b581d48de31bc436f49c387320e5450749b3803e0e6402e49af88720dd24d6c51506ed26ae610805a935300bc05a49a7842e02324d2cae5158a26762988526932b086c0d5461f8662187c025499181320274500461f8c3e02d24c6c0af0215262e022801a83cb058c0f281bc930f12ac4c0c5990b1d25fe04280830ab9019614d853900ca07e216cc201044e0b640de497d8402058c0f081be92f3022c04281ad002201524bbc1430152031249cc3d1127125be1438af692db14644b4c2a1036a0a2a4b2c2b504660a2a4b1c2ab1629256e036812a92af151c1f2c3e5080116ce21385b292a3125c25c494d8a8e174a4a1c427091d25062ed85cc927f15042e9493b842e0b1249cc2eb063d0c5e25b869f0d8d0c361868013062d24d6048807292670b94187493184560aa412542e78b12131c262804505ce0c3a497c1cd052124ae251852492530e0c221492581fa1112491c4a7003524862c9842e923b129c252801a92370a5c2e6491998160b3248bc1cd0a4d245606b8124922707341454911845a0a02487c16b03ad243624c851c9217085c1438be692130f1434d4905801e062a481c2e31849240601f807091ff01040c848fd8232016a47bc59303210ace254852483772fe40dd82b291eb0e74015805e91e700cc03848f1828602a408148ef8a720eda473c08501061ca4254855c91cb1094246487180b621c40ab48e180722b2246ec02b0742017a416c52f1059235e08181070162) (q (ReplayFast.packedGroup 6 0x8ac35141e983d205e42d7858d053203f4570828d057216442ed8b630a762c5c5e3c9a716070df41eb8c6c95d7039c09241e983d22baa577cc731606330a4b2c4990a31166e4dd8c808853150428c41e9904a07a407e81790532328c2bf858d08162b9c570801115ea0c4c4b28afb08e624ec2cd8271085209a4065812492cb03f40f48635088d07a60f4882581fa0a642d7858d15c2259407e8c65088d16be07e8299124a112457d8aee83d307a40bc87cb03d205e41128824885316342bf85c3183e09c42d741e9853203f4651858d051a2b8410b84290afe2be40da8ce51276269c1f4827106fa16c42d78c6d09e2170c2cd83b505ea015c3a78181178e07a432d86be99cb03f414c8ca30b1a2b8457a857f081616242c885b9011226ec6408b1c983f03f414c893b15f6307a651c0fd05321124492837d15f611ca60fc4470756049a42ac44d10a92d26064812487d30fa4651466d845619b258ec2ef06492a8655085a292af08943ba484f953a2b5a328c3c907190f961b483b084730da417a83b082f30a640bc823907ca176c5c6884f01fa255c3288c1e92af16041398b1c909f05e467282388ca310a4139865087cb05e411c85db171a1e4c27885090a0633945a4845b08a6213c1f28832909f20dc4ab884e948708943a742cf807e04a211cc299059e33dc07e8b49148608e260fcc1f15ce1ad40088019061e13224c0cb3509890b3e14c82cf19fe03f45a4898115f624ec2c68aef089133fe42182cf82f233dc67f82ce92772b8449d828c99ff140c284882e99ef1e4c575c44d19aa08944104981853203f45a481790a1208cc4c08aea99df005400c840e99db08943e74ccd86121322173c01919dd08e64c08c1f04720b9a521c535053233341858a4299cb176c5c6884293030a6457d8b5f010a11ca0bcc98119da2d2422d817919ee0a6407e8cc108a6212c3f8896d0456339267bc98101fa33b4660829910be1fdc1158b4908b615042e88ce58dea2c34672823e99eb0f4c1c54aeb95c20a3410b8aea99db05e4671c82308a6333e3e282251039208e3e4822510452d2607e8ce3088d0b9e5a482e7089126060bc884289ab1b9c34884d484732604666823904762cd2641c4a109912bae64181d7108b004400c830e90872114229844d1085260660f86b5098d20e62c984a1130120ce41984531071290e14c8c1f0a6a1314263830315d6290a657c22b0491307e2c584a715cd05e614c817901fa0b3c4b2cafb07ae11ca2cdc3cd06fa0ec2167c535199e31b20bccc1f060a10ac5c6859b19ea25940bc82b5059e32ba0bcc30b060614d414c817919f532be1858305060614d414c817919e6290c570801512ee248c0718ced195e192220cccf70836106267ec5410ad5316e230840092cb14d460f830306160a642cd817912ca33d45c68c5b059e0a2c2c582390316131a62dc29918b505e60bc8a428b37259460f830b060633f4270859a98b70c142158c5a99fb290c677c015081e33ba67dccf30515073e0bd81cf011933e6226885a98b704944bb80de92cb14d467a8c1f060a0c2c181896515ea316c2cc8a430a1a05e267bc861083a20e267ac5df171933b629a82990d6a047c59183b4983f2e3467685df0a6a307c64c8a870b3614d46568cf500d233bc5214419883220fa67ac2990b12163420784cb01f21ad2676c53519da307e00c8013094a307a676cb8d0bbe10ac29a8299195a01a40318a8719da0ec41ff808b0112290c6798c83002a129c1458ae1018a131426582cf023e18c40704ced8a6a32b45438069171a0a641c88a4319e6022c0448015190603141458ae1059e047c5b880e0893f127c29f851895df0f4c23943e58a820f92543c26d19d92a162a08aee950733cc1464a43853233cc00d80f915cd28fe51f8a850906290a51fc47d08f628fa520ca41150611fc5434cf3847208ec00d4cad995a0eda678c0b51642055a677c5930b7208e4253858e92db15042e8454f893e153c4b685d298b70ad462d4ccd898a33342664ced856a01fa675c54709ee15aa674c4ef19cf0f6418e4afb810e053457d4c998a6a32625c6c5930a6a2e32422c853089e2112672c0b30249338e6358c650a6a333a670c44d10b1337e0c084f919bb168455686e10ada19a2573cae115ce0a3266dc58b051533660598ad099af08cc15d828a967b054c596485790ae113c42446f98a9e1be459e4c839906075a3fac7f5089a1fda62dc26d18b533563e3844d0f91334e669844d08a21cf2669c85308aa1cea149c23305251d260c087489907129c6414b8d8b722e32445c10511160a3a137c23312ca0ad42cb826f15ea0992646c28d0b460a8464686de92471334263830b1245334620d885c999f0a6407e84450b12163435a84cb0752049a666c58b0d69332e2cc8268999311042c74bcb84562f2c2d1496992d2174a663c2a1051533160c08cc3845608f2635c29918d52e061788b8098cb319414c80fd024d330614a8233056a0a3265fccbf0e72114c39e4cbf88aa115c4224cbd807a01c265dc81d08ae1c9a65cc40d0202111265bc3c9071513d627a85a0996b16e4119898699670bac1e8838a8daf1b5c37d488b820a222a658c06b03f132be0428390995b0e441e483b898f70aa463d4cab97ce1332654c015002e07740458390994f024c02a4ca581ce) (ReplayFast.packedGroup 6 0x34a604883c9074e01c400983889a4f128c2934d258952245a691c0fd05322452690c2990519347e290838a9a3b05542f8c5f10095346e0738bde9a3308b42b74d1784620a8c1244d1592ca05f40da81f492270a5c48949178a66245a689c4eb1765053e0b0814f187d305e0138c169a2301b44774cff8bba124263cc53918f1327e2908c9e906305344184b69852e30da5a5c5311695250e2ec894295d314dc67f45978b722da2138c5970bb209c45744d0f95ca0132686c32d1a170094025464b8c961804024800303392c2e01b8b0a895712ac18e4d0980860c3a48cc9190b411bc6378859e9a0f01840fe4d05811e01ca40ec81d1041340e26684c7094a0c3a133c58b0afa099a680cb830bf91ffe14e812a883f107c3ff438f871e013267fc4a7030e131a67cc237021533de00d80f91505326e1538c9b17d52cce22d848e903b113c40e4573966615ca651c22d194533962e2812a99c305341464cc185520a9c3d84ca3854e09fa5a7c04d169e184a57dc0fb15f5316e25184c718b62d4602284c496672d4459981e30c2d1f8e01587e2992305140854905802a2412647c12702562da40518bc900860134627c2e500352d6e1c784a505ca132a5a7c5b5169e2d6a5b4c019002a16dc0858b6901121fde627804c85e30bc41c442b989460ae220fc7f7083e1faa21bc67b0c4a10dc13f4c8d84ca03441354c85843606b2640c11f01c931de15382cc86ff0dfc1d840f781ee1112633c5991802163a2ffcbed0bfe1d72632c269015a163a62fcc0104c9316e251852b184e131a600c23518011b9601f86e4987b052c0714c1f8182037215cc2b90a4d300611b801a97db0aa41558768976708740d64b5784ea29f258bc45b10b92c0603683b495c716341324887854e09f2441c6750ded216e5f5876890a70294053858e86e32fac1538b00857314cc2518371098e061c26280450a560b9415c829f0b2616d4429885b0b9a177c44184a30b2616d42ca858f1766006a441c2b90a66128c2958371098a131c022818710a60b9442d83d50abe021c00d80fb15c5214e17283d510a50dc62998887057214cc14f85930b6a13044418c0106e1220e25185330a560f542af8189030e0ae425185330a560f540438883070e006c07d840d15c711cc22248839676210a3d0c2a712990ae625185330a560a7c443818703122cec15c84c505ca0f545718388857314cc251852b07aa164c4438b3b110606240c3817d09e21e842af85b50a660a7c6508b5705720e1c14f801b162e03ec5e3c061024d2d5e2da8533053e07e40308b57070e2c5e58b808c96af0e24178898704522eb258bc0f708d2006c57dc40d08891e8629984a30a560f542da829f110e03d459d8189030e328429e80870aaa2bec286829f09e205f41c48017021611d447283dd162e316c3d04b178b4204940598c8e95f70e1c571c01b01f6243605b8124910f0a7c0fa488382fa14f43b087751986199c54e8bf890b7103400d40f5853e128c29981cd0a4e216c07a80fd18ce0a3c10f814d110d03d607a8883108503d644180f50a660a7c2da8ca10571217663b85d081eb073425185330a4e216c2c9852b07aa0e2417882e5098a243414f885d0996167413a817d03f2018457184f10a7a073414f8afb011a03d41478b0385422a8a57dc4f1082e087c145822919292b8e278853d15c60a3c08f85a10dbe2a740728631091a116c2e84af98c9e18da571c8810e52123428283fa921b073414f85b50466261c394828a90bb167442d85330b26177c48d485b894614cc0e6852710ba216c441c1cd1675218615b888290bb20ac14f80fd18ce2204147485b8b26210c42ac5330b6a2b72429cb3b071120ae14f806103f12096150893e8feb13e43fa48238a821fd61548aa28fab10743e147d1883a206a37cc0fd08911bb60f386ec8d9f126428b46cb830233722d7c59909dd14ee0c0874e88cf1ae464844238fa2089441543eb8b2a0faa1bec2bb057a0df21f5c5d90846141c2d5437d853205e407e8af9011a0df42338c6c8573216c227884c83d30fbc31541cf87e60fac046417983d205e442e81e902f2073c15c8854839f073c0f481790532106c42a80fd191907a63c981e90b1a16bc0e782330e9e106c29d444d895630f20f4c793089a07a22fcc4f918ee25b229dc18117961fd20f4c1cf0a761f1c0c081e919c114ee0e7829901fa0a341508519883617e20f4c4991909073e0e7817903d2219215cc58d0b5d07a60e788610d960ae43ff81e919810ae64338cf909320a6407e82b9051a0a3c2c681b5124a116c28c42b981fa0a8415c82b708a6213458b808d06fa1124201853b0dee2fb228cc54112da2d5c28c46cb839e218467c81cf10c220ac43384990fa20a6407e8453109a1b2c3ff8233051a2b8415e8af9178d1b2e0c08cc504562bbc333856f08b6100c492465b98220f9a32bc68f0c0d1016100865683d303f467c41cf839e07a40bc885c84df2b8c36741cf83d2217c0f481cf0cb609bc24c8853080a11842a085d10dee14ec3b1465b83d2208a2cdc0690255073e07e82990b5e20942c4858d15c22b9c35a8af515f2073c07e82990b5e16345708af5036a0a34150840b0b1215fc0f4808915f6166c093844700ae0da448686cb0cb6317c37c87d483d307a4351c44d0f21073e58181ce8a77))) (q (q (ReplayFast.packedGroup 6 0x684504815f000e021c4ff8247141a053450b83c30822284431a83491429021e0968089010e050c0a58a01142e0f0c50882eb0a4207741c88277111d097e0618a07025a097c5068259142e052c5f189fe84bf053450b82598786380a127c3491ac905d60a481450cbe27fa061c175018627a46f38e208187030c0ba8a030292283404380490c0617bc12781ab1a8605a4504835b1409093e6f38174818705d404388a31142008c0128a05141e05a40d681ab0b32097c061898a836337945064175836237640ba41b193fe03740d88a1b1c32344a0d8c9e9025a387c0d8824f0002081c2f5424f825a06c43668b891402084c0a28a0c82eb388445188a101be093c12c817505de344c6fc8e239bba286a710c08702ea06aa70fc3c1078a284c5088e1d869218d20d8c245010e06c470e84e3143138762b28a1b0112021c275855e9c3737644f44e1989d600646de4e1789d636f270ac1490189384e1de8e1185be0dda2b0c21d0ac1383e2b28a1a95770d346b08aba9c1b0d345094dd59baa0fea705c2cb02b5382610e8dea9c0f024c6e84e058ac62862322c6450095380e6938a109c0304d45014dff8782284a6fec09314260d4c6f74dfb9572284a6fcc35309c625e418f4c5f8266081434d4ae398be2b8c6fbc0d11415317e0678c5e9be319140d04de1879e378262fc8a31142317c5098df7141a097413182ef1571317e06683bd0782284450d82eb1a4e18d46f8859909d6014462f4ae381ca095c50389e9048a0eec50a88a31142039412d825104aa28346fb8a13066e013c58e85fb099e2b8a6fbc2450776228c45084db13d2039412b825b04a2281c58e82ef099e1f4c1a0834b141e286461d85fb15c72e2c5714df5833619140274df385d62ae26f8c3bb077e0f0450b8a1b05d60c74029888093170ba44c54def8ad228626aac083010a157a0f9c1ff0402080c1038a09140e355450d417582d228146f78171002201541a98a1902ea0d1c2648da7141228140f981e10ea537be0ba8171141205f404281f303c237bc1a98347143213246d387529bdf006418e4ded863a021402a4deb8ace286a6f4c5671425379e12b8a0a9bcb094c505465f8cbe28026f1c3470071378624284729bbf02a44eb4ddd8aca28626edca151bb303645054dd783c21ab26eac3a5141d374e02789e89ba315a450948b5916a27fa6e7c29902553736501812f12ee280226dc0cd1415135e26d84d69b970d145cc4dc9853e01840954a3f8f261dd451f8dc7854e1daa660ccc10f660aac3db4db5852e36d26e2c2cb1109289e6e28a27073a284a6e2c3a1072a28425cec395173915462c985509b87011418a4dc1807602ea6dfc04301752dbe09b8b650c7a2dba6dec3d9064936ee1d38cb29b73164413a899e9b0f00fc6c34db7884e16aa6dac291028a0a2a6d9c17d16d136c622a87009b5f02bc08147498e921de201cc03900a936b61a084c4977b2ef46394ab38a722aca6d5c209119136a62c9853715b9369e50284b5141d369608881569b470a5414749238a6a248a6d0c53509891cae4a6872a901f203c228871c967f0ee41da82f506d22cfa080c2970202072467d410180360404541423b8946005c0e6823b122e20b414883d502020e226cbc3d50e5119a61968d9689771ae4334856d09752eae5d58cc29b3f15b411e4d9d85ae09d26cdc5930b22143a6ccc1190ab1354e1d380911aa5365e4de80451b0d36560b08d93840606726c8c6091815363e1d689009b1b0d041a589bc9b1717040a6848e9b1300e436e4d878b261b726c2c4f91075360e2cc826a850308b40db82809b0314cc6bfc4a90a4d35f629b84c69af70e0c6364d7987b60f4c1594ce1828e33825a7c5bf0b7a07d45a747c1929a1f026bbc47f02b135d610088c29ae7172c0934d7182d223fa678c099026233c25cec2df06ee2e7417d4d05806634126b7c03d126909f63fb82e5009908c6155823104f933262dc8cc915c135b629981cd051e0a2c2c580af18ea14aa6b5c3db16a935a629a84cc9acf151c2004ae3841e06822bfc57f15c52f0e01282df073a2f0a6b2c3cb064512de17b84b6977b2ef45964d638fa6358600980549abf357c3d584f30f5d1d663d581810eb1357e27c84f70f4d198e31e86629abb02740774d5b853a049a6acca9903a9355e1e9843f1729235e0a2828711ad35560b884df0359064e26081929aa70f241fd4b6b840a2daa637cc6f08b935461a08c0e9a9f007c0254d4d810202241fd427f846209fa4ccc131133202fa5a6c2011699352e59184928c1f19fc3074d49806e06440c58d478a6e13126a2c29f0a663282520c5d9092528fe51f8a409a8705c410a81aa9a4f0f4417583248d7b0d6435e45e78a5e349a203c4070bcd35061c184489a7f08740d84193808a064a69ec1a7031533d62e184c685e71624222844905e633d268ac3d307112d0e2a384f7159d1aee2a08467159906ee0a083bf037509e61c38442837b09b403f416784f2059c35d81bc8d2f0efc5a1468389321a0c34b8d15097134ee2a08b0396060b5a649cc930a2d34e60228c4e9a0310e451945f38be617520d7c0210136043c0778d01009505ce0b98325163a006412c81ae9a6f0d044064d35813604bc0774d3386620e7444f4d3188fa34be09a81569a5b02a463a461f8042187a695c5211375) (ReplayFast.packedGroup 6 0x5d605f84cf012e03cc4ff8007048e2df450689a7141102fe00b83250796284c07989ff07760f5c50b813f03621a6c2fd801708220c8450a834306a2283c68689e8812f02fc1eb8a1701e627fc1dd813f012e06c42f540bf802e0c7419380bf15b618040ba8dd288970d2c1a08a191876283a0d1c3c10c96286a0bac0bf0c5a1a04193834d068e0d445018a13141e285424181a302e904e60258003033502fe07989ff002e228c45080bf026e280405780b1064a04e42728a1307d3286c1a58ddc8273005c45188a1064a13946f540bf81e627fc04b80be81e7005c0798a1b1b7a03cc1f48a1a81e703cc04580ad0156005c45188a10272281c273832486f7013c193831c8273005c09c83c114260c4612f8ddc827303cc04580ad0156005c45188a1027227a42b285671432284c1b18ad8827304e40d880f30116005c192831d099e07761938c52827302a41bd8a0081e7280c2258a1b000e005c32f80a9140204bc1888a1101e6133c69340f389da281c0548a010362001c0ee88c316ca0c44508844b143604e450680ad0156025c00b88a311422324314824514120b1c13b80f3085a0e44291858f0aca286427083248623112c50d83c506d2001c0ee8139141a13b450380a9140202b40d88097002e0c9426783110eee285a225c1dd0abe0fa645088a3015602b4272437b825e280a188c13b1192230c1228b65058e09dc5c241dd83ba28240548a01015a0f5c1e883d9142e112c5088a1b027610e428a83110f3d077609c8a0d03ba282c12a8dcc83bb0f440548a0103620eec4618b6507b2025c00a8a110622077413b8b8506f50c4650883bb0362186c03b8b930bc61444495831108720dee1eb8a1686230eec00b800f06f60de416f8393141e0c4419383471ba504e609c83d9027202b405588a3114213942af8139943604e41f485cf142d0fa600b88688273286c0548017000e133c32a857d07d204e432fc3bb078e0f0450b8a1308e62a943e941399436280409c82a10362005c007801511862d9431e85cf142e197c1e98d790a5a172c2998a8303a9197e09c8097000e11d4239842d08ee03cc50182a702b50fa60548a0102720a842768a07015606c400a83e88cab133c50d80a9140204e415084ed140e02b405581b1002a228c450858f09520fa632f8a0902ca09ec32a81c30a2a28443148017000e0eec1e0838b14260fa43e946558362025c32a8b9f16ca2ddc07983c5085a2b94508465f83ba2e9c0eb44ed9bce197a273c4e709da163a325c0171c2d06c632586cd0362192c00b82131c2e286a366c64b03fe197e00a81aa8c97080c503431f80320c946938dbd0642284450d83d7142e0eec7028327069e0d4c1a28a1513d2283c4e1847b004a1c7a12fc34b0fa507ce1658b6a834715a42b38a191436066626e8d2682eb0f745088a27077a0f9a03ec807002601f450c87dd018707cc50182eb14220b8c50782ed002e001c4508a13144e0ef46ec8a1509060ca41f386a70d4a315c34d8c5f187204c40978a0d085a27fc500882f018a32d4648407d9ba2201c0498d60800f030c4f48007064e01f450980811416036450a80390652283a061c00700fa284c0448337065a277c50a400780fa284c00383bf142e030c12f89e8818701f45098007077a28440618a1502270d4431a40c38186281c03e8a13000e0efc50b814d141a052c4ff82471406051c4c8848305962662003c007141a05240a689ff142e044c2088a148227044c70d400780fa284c0ba8a030186281c096820f118618f400389ff0296285c23f8e0a800f030c503812d041e2e4c5dc82470346001c2f54113940605d40618a07025a097c6298a17041e28340a4814513fe28044c8804f0c02044c5b74175899e01f4509817513d2280c0cc834706a2283c50a84831a4e01f450980c3140e04b451383e70d4a080c34d419981120c8a0bac4cf011205d4325831f05c6223c50741758186281c1078199141a197c0ba464b899e02243258a15111e283c45786cd1431223e0128c348c9704b41a18a0f05a300945a0407d85a201f41a689e885a301f44f4808100aa004c007864905a228645918da7141e02241ff8d4d12461e0c1978c41084e2852168c0c3140e080c03e89e906c60b4450b864b111d0b46168814b13fd0b460a38a01029a28340618a07048e0b445ae8a0d0186281c03e89e90c6230fc502488f80fa27a40618a07025a230c56d84db13fe223c50b814d028e28341688a00911f01f44f482598822376a03ec0c3140e04b403e8a1904b228340a68a170696192c6078a0f040600945c4464b878e0f0c50d8a1105d62e6212cc88f13fe280c0a58a1700fa2864096808901020b2c12c815b08ee11f41ff835f1429096644789ff0296285c0618a07041e04b431b863d0d36192c2678258911f030c503812d17c5197e5ac804e80fb197c508825f142e01f404486cd142a223c61d89df9206283a447c0c3140e04b42fd820313c51b360618a0704be285c19d804f0bc6277c5068149082227fa32fc0c3140e01f431a8341141e00941018c34810f2a640ee407d8112020412f8a170786284403e83270666375203ec07d1436021c634425f8186281c096814b029a27fc5f18a0c80fb01f40618a07025a0f1c50b814b029a22d450640879716016403e80c3140e097c2678b7d033a)) (q (ReplayFast.packedGroup 6 0x28060f18b3693ff05144d349e9887e2b524f1c2190a42243a26dc57d0b16160c26d49df8a6a0fbc18283b093870d8c1ae8bd2935f19d412449ad8a720a246588cf282a7054c5de4999834e05ea4c8c427148125e61f783b092cb02cc575491b8a8e2a8a473c54704dd232629c891a9187124c59180dc917b0f3c1ff44678a82119c5b048b58a56149410c855e84df09bc2b548af80860c4a451c1d302f5228614c80fd15cd223e582824886f714bc1bd460f80560be4307805c8f3f060435c8b0d1b3e12e2391c49515ae149a15ac0eb0b123502126c24d0b8222043cf821f029a1c8c14e814d043e17a407e8b87058d093610f814d0e460f6c4478881043e0534391879f053a04ac5e483db056a2e3c0cd85dd10da1664473858f049a0b6a447c47501fa0b1a3cfc21f029a1c8c1ed82c301fa11d23bbc13102ad1c8e0938d5b17991c7e26f8d3e8213040c08481470885025e1e280968d9b0bbc18e46618bba2d8a32fc54112c917c619885f11a6119563df8b211351192e04d861e8c870f0c4d74629824e00ec09245eb808200f4094449f836e127a2ebc0a30209152601d807089b70bbc19044d188d203da240c53117ad112e00c81d503b6086437e43e9896203aa1bcc4a10a0a33321adc29f02490c7e1ee848c86230f242eb42d38b86172c16942c1846633e212fc53907f5096e29b84ca84b314f42f3421d8a5e074c59a889683bb092c20885d4836708c45ef81bf058203ba0d5c2f506d234420d1c1b70461068605b895a83370534239413d8a66073429540eb8706226a061c539160102fe14e82d6812f0b7c4d64095807e313a024c5570abe0f5429540078a620aca000c001040a28341008a09040e286c1018a071bca2a52000c0010186012404a8007034627fa000c00713fe025c0758a07000e27fc06189e91712000401185eb140a091405f40eb800e27fc04b8049010a030c4f4869b17262e242fd8bb90006013c0ce8327099e0c8a05fc1690092020c0d5407d82d2262a003cdf700fa001c0628ae3048a012404280c31146228450180e504ae095412d8251140e283458e82030266133c464404981d601241eb8e01142d012607580bf142601244ff813d027e283450b88811bd5012605f8a13009206cc5038203018627a403e8007018a09140ee85fb171631640cd81a11412000c2678d270e4602345088a0f0432096450d41dd817e284c06189e91a1a013c5078327181903ae05f8a13009206cc5038203018627a40758a0f004a0cb45a040eb809206cc503820305c603ac5c941c3864e18d2075c0eb063a02fc50983d91bd503ae06189e9064e1baa05fc0490366281c10180c313d2001c1e580bf04be023410c8a0901d62e4c31485e3099e30ec55f8a0e81d702fc1e58007011a087c18840bf87d20c7c10e8a1114360f2c00383e9017e0c444d38a090a2a06cc50381650092080c03e8b7d0c8e2e7c62b81c304ee0fec1c98379085a03ac0ee40bf817e0fa418fc4cf1ac902fe02481b3140e080c06180bf13d10c461ad8a0c843b286c1758310809306cc5038203018627a400383bb043a120450689a714120c7c50984db0896286c55f83c5141e2844012893900920d2c2fd8a19171613445be431f863e285c0d98a070406030c4f4821d090228341e088811435112e00384db14360f1450883bb0366281c10180c313d208742408a0d134e28242678b7d0c6a2e2c2fd844a89b70c7c50b81b3140e080c06189e9043a12044408a0c863f06cc5038203018627a410e8481141a001c1df83c70786284c50d8a11043e1c2a10ec07d000e2b8c06240bf817e1fa20d9c31f043a286c0d98de886b704cc50141b3863e087450d81b31bb90c7e18f8a13000e0f2c046431f9bde138c18f425987ba0cb451382df009614fc2fd868f06ed06160b080230096061432186028187030c50c8e0704b2286c1ec80c31432280c003808d03fe087410c821f140e2824506816509b6133c0ce8bb90cc20d6c50285691c1a192226dc0c3143237440498aba84b33774061c54909b627fc3258a1b06a62e640618259142d192e2a48de88c5b0d4c2718979064515261b180931ac50c7e18f85488c37095c072448193fe04f445a437b8946132a12fca1909ba097c1e780830abd097e50c8a0b04be28541af85a909ba143212fca1906f627a450183cf04be013c300863d09020f3c003808c8903087c5068133059612040ad44ed8266382a1bdc7dd06c6004c5cc425f8662283c26e88ae848f0b8c6e541dd821628020d8c13513c5068e0d18a170786284417583bb117a02f406e41a38776001c23980bd17dd03ce21f8474817f000c5c4407d81e627fc03e80978262280a03ec1a3140e025c4f4807d017e133c0d88017048e0f640ee831c848f286c2b28a191436005c2b3825f1425068e05f84eb09c6388a04bc097048a03cc4ff801506f628341238a07034606ac1a68e0914250dee0d180bf000e0c6c1a98dfd1432023410f8e0e8347005c0078dec82eb021418e407d82ea01f4506417582ea27a404b824501e627fc00b8015048e281c0d58e091bf501f60ba89e90776005c003807d011a087c50d8ab91bfd01f66fe809300fa284c1df8a1682eb05d41dd801706f505d602383bb0bf62e2c2768a130346281c04a817489db005c1dd80f3063a011c273c34901b9) (ReplayFast.packedGroup 6 0x33a400d830f180200dc5eb88370c5e09b463385df156a334a060c0c10aa614d427f8832858712841ec85ae8183154c2788be909421314022859903162c9425340898aa612842ce84f107fa14dc2628b230e2213c42508d7d031214dc2628ae90796164c04483f707fe0eb4181801b0106166406085df11920b0c3fb88530856307a060c0c101060194136822110a6036a1fec4f10aa60f2c25086af193220f42e5852f07fa020c04881bb068213244638841825632fa30dc8c70c36037241ec6af09421c42357c4f107ee14d45f484a11b4201141d2818b18b616bc4bf88bc894f129c67445738ae6013205bc0b7183d0c7e2d186df0d5e0c7a070c0c10b3209a401b80e1022a2e7a41bc0c104d200dc317882b90a60382266c4f1099a0c0c491481b88ae211a3f5c0df01c600d465347c3807e04aa3ddc7bb04c909ae2cc8c8d0c5e0c642cc826b09ca0304207478588361e4a3c1c2bb057a023239dc26504d20aec454473788e6051c22444ab89de0f5c255473583ea2e140fc472f889e1cea2afc3cb0d9915760a6808c8aa713e43ca4469954a124a20ac493091e11a4552431f8b32100c2c6826b017a105215bc26d17a106ee2cc84ef063615720b1c2f102c506ce22d831e82c7058c3c186cb0f85058e3c285a10dbe2a7437385f50dc21b1435c81df0f0606cc3f58295059209dc0dd82b702c614e4341883c82c7058c41b84570e6d0ade299855f0e5e154c15b87350cc21154420472f8a6616e439785dd15ba206c15b41638a8217e4566865f127e15ac1df8163056210122a9c1cd00ca14cc14a8d250aa6155443f886107022a7c4d68da290370a54692853d1605157e37086b91b66254215bc1cd052a15e42ba828b07aa245c15b855e8f0b168437086b90f0606cc3f58785103620cc626883c903706cc3f587830f0a20cc0e681fb0fdb05f466e4785852a177469d8785052a14cc0e68661105615e42ba828b07aa21820ddc2770fda2a8c42e856b040a06ea3f5c7eb1b0a206c3f7c5a10dbe19c454e82a917f231cc5fe8919078e04d45d58bb7195d1fb629e85470a821fb469287ee980b0a7c5ecc06d024d20262ee80be836720fc40481b30fd61cc46c282ab17b2045c60a44318bba0b6a0d9c809021a20ec3f58d85055616845ec8cdd19be30545678bf50dc204ec218817f013615342a0867b03651a0e2a086829533008c60242b38aa60f4415948358c6a0aca0edca9903b51cce64b826a8e5f1cbc22b845510691cbe39984530e5d31a60858d5a9887310c66141fb853e07ea632c58d0d99314e0a28124989b2b34621c17d176530fe1ef8916986b0e044574c119a9a12420fdc53900da07ea147c297051d21b60e68cdb027914a629482871a8114a6298838301d614a4254886c91af24a46bd858911ad303e1ed847291af0e0c07588d7088d09e65e6827900352d8e2988b6284b306d412c4bfb8a661732492cc6b124a07245e64bf1850e041a5f7c599064916be0d385ae97a3177414e82da97930a645f84bb9813a10b407743978d722d8218bc397062d2ece14f806d0a7207f2518c29f0a6e328226ac49709a928be240858912511b262c68bcd03a62b82167c043059d0a3e0e6892f051e162c119814d0d92245a2d5c58f05123562043c217010d15f62d5857d0991129e2538169098d1f2620d87c894570e645fd49e791e6154616a8bd08a7f267c178c2f109f2310a178cc410f0d05d6189830f0a6a2fa20b9c2e3068e05d201bc03702d205cc02a8083010a279c3168c0d1771099e21d83d305e106b614b828a82e705a45e48c4d006e06b40458c850a7e02f41a385510c5a099c6a4858302e528a61de839907ce304402f453f868e05a4316853f177205a401b8c4d0182064448e8d488a7f18b45e48c4d02d22ecc6428347006e064444b826704da28ac29f8a3114520b2c5174a31868e18b45e48169189a3214133826d17661594515453f8ef614fc3be4a2b945628c45f1c2cb0ee9099e1338d48979318b45e44bd78b6e163c5e6c40d0816006a5e4c34702d22ee601b8191094235225cfc0a7107206425c3c4a3160a22d21eac13d07aa245a5c2c03d03212dfe0b28209037d2dbe042808108e52dae29984b10396149a5b2c04b1a9e008400046db852e073436d4b5d87aa347a5acc145050a36ba044c08101120ffa54fc295051524ee2d18a9f17f114b615f8cf312750e161c28447089222042c4852c969f08045c94b458b86124a36bc6d712992cde1da8c330761223e1c1800682f7072c258817a8cf33124182850c8547223c166427f854619e413f4b218a0a2fa2582c5550565260657489808e230d2c6d646f3808a1bca152c7110549198e113866302b51c4615382ab0e2109fe151827e846f162c11b8980841f083c1058a549603043c63b40878b0215e42c3858d010d2b8e0558e1495b70aac2ea45198556146256bc12f1b4906be09781ae8be300942f84ad5829a378255fc2971ad92aee2dc8b4e952b0a746834a078b72281a513c3951c25136e2ba84da9437177424743f587ea23922b0c4eb0ac115ce5bf8572943316d46a24a1787aa34aa50ac10f1a69225e29788969427050c5a24a118b6a0f642db8ae516aa0132507c0911b1d28361a5850e94170a6467b4a09846e3192503c5bf191d281631a8c0f0769280e24985c30761))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c331471f83be31241bd84b3064e0d641ae82750e3e293c52f818513dd22d65348c488e2b1c5438443cf8706120445a8d55079e2cda38ac2250e292d4e0e582b88e671ccc5d347cd9892228c5a947c78b4a1b7c54e86e10d8a1f1c3e64bd58eea1e5c6e3894c978f1d843a7876b03461e62264c50d099127e62ee89f8976b13c462480c08e3b115c38e42e98a6a0ba25d8cc5917432e845bf4b9f860626b25c2c78916f7113c3c84b6d95c6143a5b0c50515c519e633c837a96a72cd42864b458e022c16228879096071e143cd4b01844a1d1a174c2e909952b9e426883e85d30ba460c482787b622d23e6c82710511f1e11287b90f421f3211cc56b07ba08e2384c70908a21f1a15ac1b501ce0ad2569c45b0a7a28ba145c28b058a2a4e145814515c12a361aa849293f730f4643497989522c144e3852a85ff0bfc298838112f127d607e840b070e11223d6c5410f59112e257844b13e926be2e989af0ded21364268864843314c444d82190a49213617b884c8ddf16d437749f98b6e17324fac381113527ce36e833484fb16dc2de85b5009a09f456945e1870220b222ec12f026211745a985e0866b27e44fa833b065e0cd44f949f993ea27e4198832913f527e64fb8337151927d64fa89f906560cb44fe49f993f20ccc549471f9a861c7c2f340498092149a571c63509ba24aa10cc21903a92a2e1ef852693eb2a3c545833913e92b4e1dc838c958713843664ab585de006a558c21f17a920860458bb08e9b08943a647278e12115c3e247158e4e114441042398d721b145b082390d9d11362268c6681872ecc59d8bd3018605ac02282e51a72282c57d8ca88e27328c5808bf6836715040d9896c8d5f1abc389844f0e291a0e29c8682953f2fac3ed48238ec2208c06087ee94f7046c5964859889e204c07e88589047208c4144a7796e227aa0d9c1b30ad5208e3ba80c11045277e64c8d2713bd29a62ce850c947f2dc40fe483b883a20ea3e5c2250f9528d621f814716f526b629a8be71ad1217e020818e86ff14d4181837e88a7212c229885e904f1ef4413849f10052606425844f10b1248e36587b492330a6c5e34669864e19a245ec407124516be25685ae90db05145f844e5852e21b2203c4a509c9021e141808684bb0974571409f813e101a455c5d91b6d21fe0158d3290a70e4c55b4139840604e2423c135115519a619c8668841704d46bb41678416059a420c52f18b50ae629982b88e7b106c39e483d8a6a131a41bc01300d6010c65647f7854e31f22e5c7ff0146356a060c0510ec203042a9431f855624fa060c31f0b96030464c84cc8b970c7c06087f709e210942e58667153a1e642a0896d17f2116c50d87748b9708ac250823f198602cc0be8c8317d235f42e548338b8617140fa481b884a1e2a3fbc0c1063e154c64c83fc8f17177424947398bba07a2397c72f08ae11443c5472f8e5e1ce23f9c0e50142038a07fc0ff0fe6111c2c68ce08fe703fc224473f90361cfa3ddcdb10f25058e2ce81628d5f115c22887f28b97172c5a286e50255186e2ff85d28a37113c3e344e586063682266c79308a61e22261c905164a062c207816e894f00f4020812a850314d42664251836e0a045b6851a837708cc45040e18bba2ac2044cbcd0885014606084a70aa6038429b8b25098614bc2e5831f02fa128404484f1084a01441b383ed04a23004613818b0b5e06ec29e8b5504da0a2c357877484a3129c2a980e10a6e2c94044831f120a16f40be852f084a130c028804109ca09b41288839081e004427885cb0b8612842cc848f0c3610f42778ae70eea14f4357cc9b0ed5094612880dc89cb129c020855301c2130c18f80510112109407240e1863e154c57b8301094e011460084f1094202240708ae9130210941a38045183e2e7c1a08ac281c3129c18f80e104da0b0e4ab874e81c30224212855315ee0c040228c01094213c41618ae901c22602161caf7060201146008c990942164c278818b0b5e0b0c0dd8a1118b60d04272838908762392317c5b715a50c3e171830e894f154c2788089063e0fde21283f687fb1e2422b870087ef2fa42e18c830682124a0ddc599034e16bc0dd821f04c90c7e27f877e81130224060426b8a6e2602060c4f70f2d0226060878507ee0d1c2a984f101122ba425340898aa61284278859907fa13bc29e808905422a82044c55301820fdc1848089060230041fe826b184e13c42cc831b1932130c18f8c5b0712164c25084ef1422139421d84410c5e09b41a18293147d18be1fe83f7011203041a184cf048a29dc51a8a7b14be29a409d83bf1b550c7e2a980c107ee0c241808c0107fa164c2788599094213bc50884e506362d5418f426b8b2613c42cc84a109de2844272831b189226ec5aa8bb517ae09aa1fec55301820fdc18483011802326425085990b26069c1fe44a78b32154c250859301820fdc1848301193230041fecbd710850fde060855307ee014627884a10992225c2cc8051006e13bc18d831916aa30043dd43f78aa613c425088970112030464c859906ce0c6c65983f709de1f845aa8473191a1634221884287ef030427885530942132426285370b9632640d3818b118e00f442040c18182154c27884a10a6e1314171859d085610642a984f10942030429b84c51afa062457485990b26) (q (ReplayFast.packedGroup 6 0x8ac28882ab099208c4657824b092a2dfc312809f0ca50a9618f85a10dbe19c454e83fd10460a9409f85a10dbe2a7438c84e50e5512961e781df094a1b842d044a58b421464374868d0a5212943ed45298cf62c3428c831f10461444152870f059a2fd4551854317d6088c09a854b02fe179228cc31f0fc90f3e18f882307fa168437086df0dd22c3433d8a9d0ce21a343658cc1079e146409fcbfd027d14663db87c109cb12a426443cf8e0a1ecc38987b085170734145438583a633ea18fc4f90b420e1418f829b0dce1a0c1fe4385870a1e6218fc3850592168436f8a9d0d961f3c1e7831f0f690f3e2d086e10d722b3424c86c5085205fc16c42bd870604f42728589057901960e6891307aa019443043858f760ff42da8531070a2b742ba85dd05362aac28c8b44870b0ff41e784a9070a248c264851b8d961ee21c2c5310cc215dc1c28519890224a429e8b1689931684370867b159e08c429e81b513390f3e2d086e107fa19ec58683cf0992248c56886cb022e2f7c3dc43cf8a6219842ba83cf0709132625986cb0e0a15645d544b1839a34942aa828a895b013c10188b283bb2a7433881dc894b1b843748b0d0cf61a3438944538952319a1fbc1b5110d04fe5d5822b0fea24c46398af10a9604fc5db43858d961c221aec4b11145022e297808a83b712b40ed43558b7616dc23584930b6a0fbc328804d07da2efa163cbe50b550af629488d68117022c5c34237810a0e1211ac235046d0ade115822d0eb5069615b84f90092069415b82bd018201445b487a30ede14643b242bd856e030402881a5057a13e416342b7899a17740d2829b056e0c3e69d8798856f069415b83fc858f012439f42b7856e0af642a853305362f444048b6903ea085c48582c7122a362a12dc50f133d096669d8862834b01242a980490f2a0256365874e811320ec66f87d480930124250808904b614dc590809503fa00fc18740b7853e18ba04ac29f07f9022602480b7011202543c240b78112069429640898092022426680958a0a0fda044c049016e02540d283fd09422ed404484cb0b8606f41aa84cd0b4a1b9c2fa82bd04b220a21aac5bd0b32164c11980fd10722d7c179c08518c9022605b81a5012a0ff45da80888377146c3e24089908a06f40dd84cd037a022415ecced0fee2c02044c5a50dce17d441480890b8a0966542854108b615ac1ee849081132114576835d0112116c542877c837b2074112851b0e9902de024852f16422b8c6244089989e0222024c3fd034a02dc14f859d0092177c0de40b7834a338c024c04904b2105c17983fd012a2ed42d086e70dbe17d454e835508b6123424783dd0b8602dc2658589094a32dc22188570ad6173c4a640b7891a0c2415e8357016e24721aac7ad10b90af6246848f06aa33d212cc1a504b22ed42d286df153a2f5212cc2f300920ff404a8bb5053208cc12c8bc905420af415d8aa5084a123422d8b1485e70bcc29b859d19560ff42ce82f3053e14dc1ae850d1a050bce0d28bb5009214b417987c686bb02e43e142f3976a0694024859d0a5a0ff404a82330532096411980fd11420bcc42284c884b3169436f8a9d0dc21b1442b854f130101261fe84a306f631242978bb508a6168436f8a9d009222d41aa825911ca171422d885d178214f442b8525087e04940598c150ed5012620b859d07fa0dec62481a5012a03d4296835d06020c2405b8049003514b63ea84d1844a1f42024c4a306f614bc119804888a706945da85a50dbe2a745ea859d07fa128c1bd8c490a5e02541198a6906b20d741808309016e006c024c7cd02e201220dec62f1085069604a83fd056e06945da87850379076e11a899883b316640ec81db011631920dec1bd054231f4229433f8b9631a2167c26d0861069616784cc8093069402442cf8a5e16d42c980e107f909661ac8a8c812b1d8426683fd0b26096420b82cf0a6e02544118add152a286c3c58583079a096c6be835507f5025616785370b260ff45da85b501ea2b742d080950dbe2a7425185370c3614f45628524812b2ed416783fd0b6a14dc2c98add16a603d4251837b0b421b7c54e829f17da186c5fa853d08b6149457d8279012a2aa2167cb8507fa2ed41678823140e2cc42d086e10cf62f1a167c5b707fa164c29780e1058509661fe8bb50b26167c36f867104b214dc19f82cf10462d6c56e8a950cc2160c026825b1afa0a8455889b511c22fc41158caf022a1864309861104961af41e28131099e2eda167c2590a6e164c1fe829f021a16742da80f501c21c7c167433f84b214dc2c983fd053e04342ce89f910461c7c07a82cf84560afc23b859d04ea28fc5f68a4b13da2b2c54c8a3a84b30ff412c88230bba0a745da859f0dc219ec5868ad1059e02cc68d8124859f0a743708b0d15a202cc0928d3b10b2212a12cc52f07fa164c2da80e104b20dec17a8477021a2ed42cf86e10dbe19c454e86e70d0a2c34661881d18f62ff4498893b1532215c1128567067e2c843a542598a5e0ff42c98bb50b3e1b841bd82cf0cf61dac567825904610b3e2da80e1053203f44fa82cf15061b24268852c97e317740708a1b0f16352c1e683fb06aa1162598c179053a03f46b98629126a2f44691878a940f0a742c980e113f2160c5ad84cb009a281c5988abc97cf14146414663840a) (ReplayFast.packedGroup 6 0x8840ef82b50ed60604298838301f601a41ef80eb0b4213240da86e1088e19ec652408b8f760c1c11081df056a02fc045876b16861e5a045c7610f760c1c11081df056a02fc2ce805101160606110876b0f2e168437086e70dbe1b142fa8a9d093e0d743d2408b8706022c33c40d7817e02543fc80f90f760c1c11081df056a035a07cc7bb060e08840ef82b510220aac2e981950dea218c33d81a281af14f43d680fb00d203e205fc0bf0f361eec18385b70b260a742ed842f099902fe3ca87bb060e0a742db80bf12821e6a034c06901ad02fe3cd84cd0442060418381df0f760ad4298876b045a1e640db80bf05421f9a05fc0bf0f7505e63dd822103be05e44094129825206d4652428f81fa0734147430599a22192181c05117e90886110874e81f703ec2068d40856b13940bc42218f7613345d987bb03420a7c1c28c550442129c00d42218f7605ac59d41f789de0f644dd41d38a660a7c0fe81f700ce074a0cac2ab0ba61bd433d8231056a2f7a026c17d176900162c18c790a6e00142628305009a0eb45b886270ad21162026c5bf009a0154041822103f101362db85b515ca15ca002c5b70b6a013400284c103d62b9447740058b7e161c2c1857b0b0a14dc32b8305060628fc0fe83ad0c4e159c5cc8004809b16fc1b085bf0a6e07e40d0853703be01342db85b509822b941d8404d96f218c40268c6f0c2e184430c8bdb025e00140ca8515078a119c30a41a19766256c14f8bd90146172c0d084c105d63442032c0f500c90a3e1478c6a8703164c1c046578b26132c2de858e8c87143c29f455d887e345227ac2df073a190c32b805c89ab0f342ae445d89aa13d213ec831049908460c6875912a5062e253818a80332844009827d0d06185400282110b6a16e400c8baf009a186433983c50c2e2aec30881650a2a2c9422e81df0bc91a0e2db85b500322654687427d8b722dc402a808501262cac13e45e18b3a2e7c02442398a7a14b2032c4a318f2164c14b82bd039a245c09e85e119f633cc6cb892f00ca36d42588a9b047114a62ca85288ca7092444185d48ca305f40d2462f80a21b2a203c5990942101c6d0830b19d234f40ba4625907a012230dc7cb0ef1184e346866f0cfa1c4a080c1890201177e14b81cd1115172e0c48187003516ee39e87408b13080c5ff40bf8bb602fa2acc34715ed146604a8822866b231419a40ff81fe13921fbc56d07ee1c8a07fc2990b6e14c41c185191af603fc2bb858909121562045c82d0116271a2d6c53518fd16ae2ee89208b4b13744e4459b877a0e546254285850a26322a9cb81071114b60288aa28a53140c2d644db8392076a23cc2a10099119e0b282090bc9068620381a115d2006c0c488bc8803116c200445387062102225c8e70ea90e062da852f01c10d766758479178109462cf86e10d8a19ec542854108b609421acc4db164e1312189c30306163002183c6a30f2506ae23381ab19250bfe0c0875680d30c1c0348b4a81af112c14e806901ae2d2a162c233122509e631a8a05076d08661c18af31696086400888ac847316d422941d3839609e20b1c5b517f504fe2a0823881f30f7c24040d7862622bc2cd4089813e12cc296813f01120fbc25980d7083a058a044c13f012a208c06b84b301f20bfc04440f9813e0254411813f01ae105c24684930b8a14a4259818d01f213e420b848d08b6168436f8a9d03a503e607c82a519e6338400d82c504360d720e9c0950bfe175206bc0951046027c0e9829f027e035c5d9859d096614a413a819107022dac1f788e50a7a116c61840d7813e074c036829f027e025441185310b6a1674259842501ae0d642d584f9133e29c21c0c59d0966143c27c8a7c83a702542a9813f0b3a12cc0e983ef0a1e13e45ab41d38aa604fc04f8095104614c42ce84b30926171429481d307020bfc1da81630a1e2dc44f941d3813e0254411813f0aa6124c24685c50a521674259827509f229f428584a90b4a03e40e945a5857e17fc5364553827e027c04a8477072604342ce84b3084a143c27c8553090a09d40c68a3d14fe294409a81570c7618e42f186091292300c4f88b711441154e04f8095104614c409f84250966167428784f90aa609d42dd82990b4916ee29486dc83a70a9463881d28b5714c41da83b9186a04aa2d2c095057e17fc53745598a620ed4292889b00c6318a2a9c635076113264138524827f13e404f813f0aa616821acc06d03be0e4c2878359064e270c50f8ac913dd04fe3c2813f0991154e3708b0d18861d8209fc095013e208c27285ff027d139614c85190b12139206bc0d712b509e657d82788a9f0d3c277409589f2025207cc0f912190f3e18e87d307ae33fa04ac09f079e0254259852d92b62cec5d9835f82d623fa1acc35906be2f4a0e9c6fd133a074c00d45298172166a28cc3830df113961c184811af603fc60744c98d963352252c45b191620221e7c7ed03490e1600c8c88863f2fdc4b28bdc854b0e14505424b828e30420c1c18d034904fe5948ad30de1027e27c809f03060c7c2d086cb0dd21a344118bab17e605f45b4813f02362cb43de413f8d96168436f8671153a04fc3834183863e027c36588230f6a36cc66e409f863e208c1fe83cf03be12945f985a10dd21a341528a7b0b421b8436f8671175605fc0c188030cf6))) (q (q (ReplayFast.packedGroup 6 0x11c0558c6101c5065608c8194839f06bc51940ab808e02ac63080e4815700fc055825d14ae28e40658a5f039e04346df41cf8266017c40b8a5c82db00fc04181df03ce078c5238a5502da011467981d4835710b40d54173807e162c2c0858d010625740ef81e302e506ae61c8a5a82e70b1c52a416f93d60554027403f80be29740cc824d13d60554027805f14ba05bc50e81cf14b200fc0d58a5f1472120c0b9895d12be180431e856914c60a1c2768a56850f021404085e903361ca46b5849309ae17142ee870d087a1b22140c31d04a30d140db41cf8356297c12689eb1472017c52e848302e6055417a8d0b0c0a1a042b3859b14ca296c175863510d213741b34181877a296a0b7ca39049a27ac00f81ab14be05cc0aa805f14ba120c02585fd0c021814304863d0d022b5c519818114b205bc1c98399039d05be0aa805f14ba0204605805d07ce28941de816e830309344f581ab14be007c0aa804b0c0a1a042fe860900be2974241817301020e843f1859b181606020cac1951449093602f8a5d0ace15a45328a6306a61692116c0c7145908862eb8a3283cb28cc0e7cd5714b506ae0b9805f14ba257c4ae8085036e0d3c561882e82e706ac0b941c194ba06de2b48a628357298402f8a5d08fe28e20ccc56714c905ce53081b702e6066452d417380be29741df81ab0d521a9c2f18c570c12055402f8a5d040a080452b8a55038228740e78a591a9e05cc4f541cf98721f8c2168439021a21b451941c182aa023c02789ea8357055402f8a5d07ce0e5452c8207035506de02f8a5d14c2068c50e808f13d606dc2b38569033229945318a5b048e166c52c41b79472017c52e88470d49066602f8a5d0ace15a4532819914c506c64818a5e8347068c51c41ab8ad203e453241a380be297453083bf108e055402f8a5d0bf61a941f383a10732296452d8635068e353c4f5415580be2974042832702aa297c1948c0d14b10606512816f832a296a0aac05f14ba02140aa8a63065605ba0aac3270b4a0554532416f920629620aac05f0ace297207dc0cf1459017e0488093143a27ac3ec80fb14ca024c4f58091143a021404185fb0d1e017c193815514c2354452c833314c613745cc89390ab60b7452d8511073a0f0c1bb415593d6054452f832718c229642d2833314c50546198833b14b203e61238a6280f334dc52c405f8bfa18242fd864f01f6299404989eb0122287400f8a3912ba257c07c815100f204d4099812f0262298452b8a33145a09344788ddf015234b413b8a5500be296c0f2839d148e05bc52c41518c0218f42fe86090bf6016404989eb1472024450e808302a2289408c8c1711fa05545008a4703be0b2c52a89c702d6295c13b896f07c628ca0a8c18102a1065608681111466028c612418f9592300c0ef81e3148e278c52a418181f218d417585fd0c1217ec32780fb14ca024c4f58a390122287404083f119662d742888a55040228040f1810d0222070451982770fe6040a0a8c5fd0c12024c4f58091143a296c0a8834114b20e7447a8bc31806077c0f184b3148e217c52a415194b603e4300863d0bfa182451c8091143a054423b815b044a23d40bccd5114b1054652f80fb14ca27242d284e90b621e0420d878681f3387452d80f9147203ec5328151012228740bc8a250c0218f42fd8081036208141008a5714aa088c0aa810d022228cc05189d082f3180431e85fd0c1204644028c0a82a304d40998a6115aa295a07dc15114be03ec5308d5114b2081c04989eb0122287400f8a39069218d452d83c5073a2e6c51981790fb103ee51c81350122287404983c7040e03ea0a8cd5114b2081c04989eb0122287400f8a390662012c2fd815114c20f1c09a869a82a3024c0488a1d1472354452c89eb003e0cc402581510c0218f42fe8609010a020c4ae895f02f228cc088812f10fe280402e805b02aa192c52d8a550726077c1658a2504ce271c4878a5700820a0c291851f031e0bac3888ad9098905e62fe86090bf6354452c8207012627ac0488a1d003e28e40bc8c5f0d36295c0988a2d0152017c1ce8a5b087e34b4509810d14020a1c52a405f80be01740f1810d13ae29520bcc08101060f1452d8b75087e073c56f41518c0617bc2fe86090bc6081c5238c1718060dbc0f38a25073a0434088822714b628cc0a880a3172231d41e38a6082df02a4049808110fa0974131898b02de10f467740fb93d6007c5c440f994c212145b740d791d623a42e640bf893201b459f83dd0355022e5928905081d01a61108957099a01a405f808b00a20884365879480d302fc04580510b421b8433d8b0d00d21eec14e8307094214d42c985990442077c15a876b17ee2c3c059817d09960c2c1898bd703b606d4575891081170c1c03487bb0442077c15a80bf0b3a022c2e180d7070603ec254852b12f206d407c8c99050210642cf86e10cf61d843dd822103be0ad4118876a81f30c1c03480d7111e14f405f809501f1035e05f809501ae05e407cc0f90ff105e605f80c100d21eec183822103be0ad42ce8c9902f206043ed841f04a106063dd83070442077c15a80bf0b421b8433d81a30ed505e606b80bf018205e456787fc81af15043cc408b817e025403487bb060e16dc14e89210ff203e429e888f0a82218a034c0bf0116035c02883070f76) (ReplayFast.packedGroup 6 0xac50e8a39023e28cc097806908ee04340ab863b0bc634344f58639170610b46ae822c813b0f041de8a6514b620c450b8cb314ae295428880ec810300e452c806314ba00ac50e8a39023e28cc097806908ee04340ab863b0bc634344f5863f0d0218e45c186370726020452f848d14060ca41f383c114ca20c450b8a5714aa03b413d851101e210b45724081807229640318a5d0056287451c811f146604bc0348477021a055c31d85e31a1a0202031c03914b200ac50e8a39023e28cc097812300d2043423b800312ba257c03189eb004a055c31d85e300960c9c1988a5f07960fec1d78a7080c700ac50e812300d2000c06a8a5f07960d340638a2d07f625744af83af0912104453040399aa2000c01c8de313d500e60158a1d1472047c519812f00d211dc08681570c76178c01c804e80af0e4c1d4818107cd00e60158a1d1472047c519812f00d211dc0868a5d02ae18f419c8a630de60552015c069021a11dc02b802b14b200e44f58a39013a297405c832700c6170c1718a051a1102e66a781770c02298431e8d2e813b00ac0bc4063892631842484039807201a40158a5901aa123402ec347101900e60158a59000603541ab80c7007100ae034806314be027451680d50056043423b800313d6229452e8a390eee18ec31c85e30c1230ec02e8a6307260f2c583409d80c6032c52f4063813a28b403180b9146601a423b83311a9e180431e8ad7147102e606389ea80c728e404e8a2d014200ac086806908ee000c4ae895f00c60e4c02e860d0c7a055c09a813314c2295c1eb897704ba098c3c180b9163a0bbc5c7844c80c728e4015810d00d211dc001806300ba181c306868f0c7a055c03d81350266298452b83d716ea27fc4408a5b163e3842031c3a1073a29740318a5a813b00ac086806908ee1044530809d14721ddc31c860900ba0e4c1ce8b7514b50276015810d00d211dc04e839300ba06c4306409d9466027409b802b021a0e8c02e860700b203bc2168ac50866296a031c3cb021a000c5ba8a61147217c403183fa836318f43bb8a38835707fc04641a3809627aa0cac3930752296c1de817307cd05de00f8d4f0bfa1804304863d00ba26cc56b839303c905ce37586a882df1bac4f5416d80060e4c1d0854914390566235842d13d634342fd868f1872296c1e98c3d08e500fe05380a505c625744af803e82ab18044a48a46807300e407141058822201c53041039a1a1814340859b011d02ee2a883b2811f18d452d408181aa27aa031c34d13d501860f386c280bf158c532403f89b20c82014c3a10c1d000e0308a1d011e27ac0018a61147204d402f8a5d08fe00a41df803f02aa02040418a5500c6077c02786630bf6180452b863d050a056c51982230da5020e09a83bf0dd62d3a031c00314c228e409a805f14ba11fc1df803f010605dc0ea828303e6295a030c00314c228e409a805f14ba11fc1df815500c20f9c355863d02ae018c5128a390052020408681110441018602f8a5d0742018452c406380be29740018a61147211fc1df8155004e04640318a5900c2196c02e40618052017c52e808507260e645ca8a5a8053000c01f858d088a00a4086805f14ba000c53083bf007e02040578b590206295c144814114aa28e46ba847f059618f40ad4029947200a450e805f14ba000c53083bf007e055423f806114ae0974516806314b2000c5308085082206c2031c3a10cb61f8a030c00314c204d402f8a5d08fe00a450e81570006298402f8a5d08fe0efc0aa863f0d020f9c2e7839914ca25fc52d8521041e068a014c05f14ba000c53083bf007e28e4014825d14ae0b2c1058c5f0c6d00a602f8a5d0006298451c847f011e28b43bb863b0bc605ba001c03f02aa28e4126800314b200a44f58d0b004a17ec30080590c7a0414519806100c63472030c0bb143a28e40828a33021e289401f80a500c23702082c00314b2055402f802913d6342c2fd868f00c200fc52e8081015e041463a81aa8177000c52c815500be00a44f58d0b0bf61a3c0308a39007e29740408111032a28cc52d80af020a10b461c402980c228e401f808f143a00a4088811914662894057807f806a02ea014c00314b2017c52e808f143a018401f8a39049a1f8c3038059005209745ac85e9145a2ee4519402980c20554029802880c3000c52c803f147209340aa805f14ba0434030816d011e28746b983a10fc62c4c306863d0ace299413e8a5700fe0b2c0ac881909060d4452f416d80c228cc086800314b200fc51c824d02aa27ac68580250bf6180468e80590c7a018e0ab847705962b7c52b842d04ba03bc04e8a2c80c304340018a59007e28e4126858b0b0216340aa805f14ba020c4ae816d13d6342c45285e3143a018403182c716ea295452d83bd169d05b6086800314b200fc51c824d00be29740478a1d0fc6183431e856714ca09f4055c8fb14ad000e0018c6114bd00a651c8a5700fe1c92001c0ab13d6023c50e803f147209340aa805f14ba02042418029021a04440ca8a3314b605cc6d783bd145209dc1448003080a2952014c0ab13d605b4171802882db017c52e8a39007e09343df86390c12120c05589eb011e2874438805d02da0e641728a5a849b04cc0988a5704ba28b2014c08f143a00fc2c0858d12ba257c0148027148e28940528b0a8157)) (q (ReplayFast.packedGroup 6 0x120c67840a3811e29840418a1d1a5a32040418a1d011e29846968121087e284c05483d3028e000c046803301460eac17589e903a20a944408a8a8147020c50e8033011e298421f8a1301520f4c0a38d05071a306c61f408f80e6297452f80a314721044516814308f604d40ab863706d2000c04781ab108d028e0418a1d00e62974013803314be11ec1df802b144a000c08688f307260ea452c802f06520f9c35486930d3a104417c82fd084228b416e809f07a223c45f78c010e7501ce0418a1d074e01cc08680a680e7028c220895f12ba000c0418a1d00e629841d38a5f014a03dc4798a0f147227ac2f88a58814b000c0418a1d074e1c2c05280a791e6009a052c0a312be25740018083143a01cc53083a707922bec51c813505d60e2c013851103fe00cc682801b03be071c0af8b6b14aa06fc57c80628147020c50e83a7158901ce1d3843f028e15741888d29002e004c2578121021601cc2998917091211c2041c083147101fe31d807e8107009c0158a25023237cc004403b87ae0bac1c88511158a0e4c0158a250c6a0c9c23a803b028e053431c86370c7e28cc51c8a5717061824340810f07c6020c076827714ba295464f83e707822992047c3d114b500a60158a250286073c51c402780560392004c009004e070c01489eb1846077c047804503c6309c52a4029814a0022013c029001200ac512802714ba297c52d8399014627ac052c0031bc5028e19b889e8053002452e802b144a009c01489eb0146296c1cc889f0672298c379808e814702840044029801228e40678a2d026229740158a2518c22984050847f14b60e6443a400994ba00ac512802714b222943f189eb0c161884004832914be00a405a400994ba29640158009144900a60158a25013203ea004c7e30c1618844d48009005102861a18634811f27ac3768a46810700ac5128393074e302c50e407f8056289404d812f0c6603bc21680030e16018c47d815714ae085c03f8a5f05d60d2457289a50952231203fc477079211f42368a6080c7087c055405f80f2298201fc02b082e037a01cc03914ba0b8c01f8ce7033100fe1288a5c807700ac512814b028e28b451c8a33021e1dda01cc47714ba296401c803b007e27ac02b8a5b0c6a0d3c0e0403f825a296423b8a5d005628941a8863514b60ef41ca8a39019e21d45168a1d13ce04343bb87730c72315c51385110a8a1f84532403b94ba28e401c802b144a296401784770076298409a803f13d60d4431a8a5b072a21d450e80cf145a33c408689e6807f11dc01f403b8072296423b8a5d007628b406789eb007f015c01f8a5a80af34341b9859a80770f5c52e8a390056289452c802f000604c4678810d0232043c50e8a33011a07fc02b8a5b00760cb44f389ea80af0f5c079403b877a0e5456340398056289452c802f14ba297c1948039145a026451c848d02620f5c32a810f1466051c01d404394b2297423b89eb1a1a040c30283670d02166c52d8d2709ba066201cca5914ba297c194802b144a00bc24683d7029600e424985c5024a00ee23a842d087e2e8c52d4039891a28e401580e50e0200ac51280030232043c50e8a33006601c469680ba805700ac0218a59007228b4050803b14ba05b406389eb00ae023a01dc3cb00760c7401586b6807701a41f780828073010c52c803b14be00ac0348477000601fc00b80a31466018c02f89eb004a00e452e81a30c0218f408283ef0a9228e456b8a1c8073017c4f5807f008629644ae895f00720f044668a6480bf01fc4ae895f014a2974053835314c6233402f40a780d200ec24683d710f1029603f80171571018e05380a5002e010c52c803b14be25744af832706520cbc031407f817a00ac05c807f13d502e601d804701c5023e6e08a1c810700ac1fe40438076297c171804313d60d1c06381051459010e0218d5114b9010e0218a1d05c6015c1cc8a5b07a20a0202bc03b14be0cdc6a786050d0217f4304806908ee0f9c1e083bd14ca063c52d40438076297c0158a0f14ba010c4f5833702e6015a021c04300060d1c02a40578056283c52e80030a9200ec52f806908ee0cdc02b4081864e0d1c0ca89ea80c7297453183cb15b100ee01d80630102296402182e30dba342429a8278810301a406a89eb0076287400f8477010229742428a3914c204d40418a5b07860b7c1ce808f146603c40ad812301721a82091ca5b00560dd421685d7028a0b2c52b40f18c7602e62f187d8811f044427a408380c618d2040c06301aa27ac01c83bd011d00ee0018069005603544f5895d12be2ce42a485390102291c011803b14ba12141d38a711472298452d81ed026a0f0c52a8201171100ee1ee8069000600ac2a48b3900760b5401fc4250c6900ee040802b00760b8c1a18dbf164e00fc0ba408180d2000c0158549167214e406a89eb12ba257c0f581ef010229545388a6114ba0efc51c80390106296419c86f314c502760b786a88103121c0f84063884a01a201cc02b00d211dc0b68d0d06e6312a015c06908ee04340158a1d023e28e4519812f007229640318a5d02ae18ec2f18d0d13d6020406a8a5e810301a40158a1d010200e452c806314ba28e408f8a33025e11dc08681570c76178c68689eb0c7e1a0431b84170652123405c809d158a0f9c1ca8a5a817300e452c806314ba) (ReplayFast.packedGroup 6 0xa9c1fb4081804619142c440798b421b9c2fa854715463274675845500f101fe02885a080f709c4034407982820efc1028ac680ef06d401d4073857e0a5c145402f805e2da2031c4a301d605ac229819318522d2a02fc9ab16c901761ee840080b32c946734057950e0252023c4a117d2130c021cb51098d00fe119873280771e0c149401b852e07f4419806b0392006a01cc5410a7202fa019c59d0cf20122017c4a3027a061c0c4823b070e006a015c5350b6e164c0d082b501c2208c1be8bc880530a7c036812903f5009e4be80230db1005e153852c8013005c30d800919ba108a00bca430e91005623b80688013108c27c861a800f319c58c40039472001c52e856714ca000c52c800714ba15a407c40038006001c0048a1d004e297423f801514b6015c53b4003804e001c52e847f002a296c1e1802b144a0c9c0018a59005e0b7c1ca83e70d521a4c17c4003864e001c0048a1d004e297423f813500562894001834713d600cc040810d1201001e01c8349005628946a88a59005e009c00a8a5b000e28cc04d810f087200a405a40078076005c5168477000e005452d8027078604d422d8773021a325c221840b0fa5005e01c803b091611dc0158a251aa22964017801514b6000c4ae809919e2010c0868a1d0fa6005c00982ed021201c4464806e8077000c1e583fe8073005452d8d5114b2009c1e18135000e297c01d89eb069a00ac512801514b6009c6a88a59007228cc01f814308b600544ae895f12ee0f2c3e9832305da261c22182c08073026c0878439135200a66048a14800f000c00389eb069a358a003c1ff004e001c193800306920f2c52f8411145a00a404640079aa2296400a800312ba257c01c833314c60f2c19184dd160e138453280070d9a084c1068a57010e295201cc04703fe00ac01380030796023406d8029802a296c0a18d01005100ce01088150095009e00a8a5b14c200cc1de8a5d00f22984013801514b600cc1e28a65007200ac512805913d6008402586010c7a17f42f685fb0c9e01ec1dd800305be0be41c9839d06da0dac50e81af1466051c631808d14aa018c086897d197a291a02cca61004e005452d8033077a29741e28a6500720d3401f814b105e1f4c2d2865d002e298c41f8051018900fe01580de8073297c193880d00b22962019c02714c200e401f803314b900fe01f8a65004e297c01c815113d601745918a5880bb00fc532802714be00e41938059865e169453140398072295c099802b144a01644f58021040a2d0202cc03f14ca00e452b802714c200ac0018059041e318c0a580de80b300e452b8133004e297c34d86370596056c23b84830c9a297201fc059143a002401f805e80b300fc52c802714c2000c4ae895f00ba0c9c0198a5d079a1b9450783ad00b1017601c8a57042604cc0158a2500ba1db44f5405d807e296402e8a6080b30a7c12f848907f1010e1ce881e807f005452d802714be00e452b8133042600ec4f5802b144a00fc0218a1d073a36445bb4043864e2dc201fc02714be00e452b801514b604cc109803b13d60b7c0158a25005e2e4c48486930c6e0be41c9839d143a23cc08688fa80770cc41684039804e00ac0728a61000600e44408a64807300ec530814d000600e41e689a7002a296c52a851514b2000c01f83630c62291c4be865900ee19dc04b403f8aca298a01dcd5100732974530800311020662019ca5f064e0ca44068a58804f009c53040098056289408c8008804f000c0138a5d00660d3c0db40338006009c01c83d7063a0bb400a873708d5009e1eb848508bd00560158a25002a28e40138a1d023238740044027804e0e9c52e8a390066298423f83bf072600540e1863507ce0d4404e4033947200540158a250c6a28d41938351146627ac0d7842d180e00ea013c027147200540158a2503862b1431a8b75085a0d4451981af13d5009e51c803314ba00ac5128a61026a11fc617802714b2005431d85e31a1a044c4f540339c3a0052013c0a1002b020c50e80270066005452c83a9068e24ca00ac043021a0bac1e88015146600fc530813b0056289404d8083143a297c4d4861d00b203bc2168389074e297432a8a388087020c50e8027006600fc53080151466297c0158a25000601c41d383a914ba2964194847b008610842ce8039011e16ea021c02b144a026c3588751011e26a201fc083143a01cc1d383a914ba296401f804302b100fe0398083143a00fc036802b144a297c1d48a59005e0e9c52e832907260054519809b00fe291c05189a90e62188c1a9867f14c612d417e40a380562894047c10f147101fe0398083143a0e9c52e80030d8206da01fc083143a01cc1d48a5900060e4c1d38a5d00fe00fc037407f8056289452f802f065200cc01e89eb148e34342fe85ed0a760bf2039c02b144a01cc52c83d3002a28cc0418a1d14be01fc0098033071227ac2168331035e28e203fc07314b2020c50e800300e200fe0868a390056289452f80151466026c4d48621025e195452e807f029600fa039c015010628740158003157a0d6c480401581062874001808f14c20f4c21f8147011a01cc0868c75020e00540078017015e01c403789e912260eac0e2829711022d1c39a407380e6297452f8083143a023c53083d3087e2e5c52c802b144a00bc0518a2d1472)))) (q (q (ReplayFast.packedGroup 6 0x128406580430b2608cc0758bd70a6e02bc02880db01c206840788075052e16e4119858f01c62e9c0d6803f016230a403e83b681e308cc06d85b90b26163c02880a301622ea403ac2a10de22a8c230807481d7061c26d40e181c2012461485990942032c02185930466061c5eb817d00fe1b84586872f052e317409540e18b32128402182330b2616e40658049030e163c14880b11569036e14b85b90b260382057c043046616e400384a10b26166405780db0faa0a5c070c1cd07aa04f40328cc90aa5036e0038043150e1342021c043094201fc3708b0d01b614d43b58beb02fa132c03480e112ae010c06d81a10e9d03865868bf7016619ec14e85ab0ffe0ea423c831e81b701fc3708b0d009205f4023cbeb0ed5010e03f86e1161a010c024817d17d61c744054043808e010a002c0051b51011e29a84a102fa132c189830b0b261dac38084510b3201fc370867b161a2fdc08b8911036a076c5eb8790808701fc3708b0d17d616642508043019608f41148593008e061c5eb880e808f010c25080cb00fe1b845868beb0b26203c03f86e1161a2fac2cc86c5047a15b41148bd7034e05ec0ed8813036a10a2021c07f0dc22c345f5823d0452010c40785350942132c1858007080e164c2cc85b717ae076c5b081d8808701fc3708b0d17d6001c11e856d080e14d425086e70bea1b1402884c1008608644098cfd0a820f741f28516808701fc3708b0d17d6203a003c0470086128407880070a0a32642cc80db0b7208cc41c826d164a241420780e101d61ad407e8cba81d7164c420821d1991038625080f1000e326402180db04da0a6465d40db80fe1b84586817d04da216a021c043008f01fc3708b0d094203c40be8243016608f4114850500a2166429b855908b220e425080f1030e032c64c859304d62f5c058835b0e5d010e06d8c990a0a01a4250852f008601fc3708b0d01e205f411e82290b6a20e42cc82b317d6164c4208047184e099c22083f500761daa06dc0af0592128407889050a0a3264659807f0dc22c340be823d045e08a419385930b3201441228069084a2a444ed80db151e0d1c03e89fd095a299a06dc39b199d032e0c48c79009102d628d8810814308940be852f0b6a164c05086f700d2032c2f3853d01b6038405a85d304660a6466340db968a128c07583fc8197077c0be80690a5e16d42c98c271852010402280cb168a2d2c1fe40cb81c2373c05ac051161e1da2050c6e300fd02161ed819a800f021425085050142351c26285c30a52001c02880b5006e108c1698261118e036a05ac505094202840038897098a170c2948d4700a21664277831b16aa0b4c21140a18b3202141a3811506020c2460088390a0a3264250859306360d0c0508b350b9601f42d78ccb04ca052410f808d0196210413380b481970c6c28285990b2612841a18085068e04541808309180220e40508b350b5e01f4132821f199605240468d6b016b0fd403440858a0a12842c9859917ce2c841bc8c49060216f46338343068e028459a81a703ee076a003c0070a0a268425085930b32133c122831909d6000c50480850a5e312438880430b96319c6138a79008e2104535843b088208245b98a7f0daa28da042c505193232cc53a80b514f20c9c259808506860d4453989f105be0e545e240858a0a001c4d085990942164c2758a0904d614140428c99196629d405a8a7d0cba108c3c58b02816b141464c8327094212cc1a6834113e2320c6a38a731ade2f0c5104007810a14144d08c990942166427785af0352001c65980b506920d0432e8c831a8e35bc57a8b1b188a1f5a003c319094214142778c990b2614bc4958043000e2f3456240b58a0a29e418c84a109de326465980cb06860d1c05a40cb8a0a29d464c84a11a8e13145398af50b860e54622852910a102d6250850509de26842c983670612001c59a80a1815a20aa042c505014214f464c859906360c642758085000629e405a80af0a5e08d413282a10a5902d619384b3048a29f41a18351112e29cc4f8838b004a29d416f839505f61a5433f81b90c0a04e2050c4a101e2141464c83270966166454084ef0b5e00dc18d8319010a27c453c83c1014229f41a18d47112e29cc57a838b004a31145ce8a748143164c20b80af06ce14bc4958309046a2f5c562408586920d0453e8897015d01662cc823304ca0a8425080590a0a08e4277405989421664042862500b213ba042c599046616e425085931412028402485e10a6a26b460680b51aa218d4051808518da30cc1da40a18efe16641198ccb0b7220e425084bf09822c9454382330b72164c50486cd0142157c31a80af010a19244e680cb01ee2eec20740f7810a2cdc3938225197503ce39c806881e316b402440ef8bba356c125833e81db01b43ff4029816600a2072c5ab00d1038e2dc858f051a2e04058840e81bf12cc063c59d0011031654b86ad1a2d02fe61581fc8177045459780548173234c46a85cc816b0d14403400f84e6176c0078068815f105c03480c10b421b7c54e86e70bea06cc3cc40ab853e058a054c66b0dc6330c02685a0814f0aac2e9402b81fe00aa052c4f90ad5028e2c982e881432db4286409d81a60b6a04bc5d9001f16cc21382711482123c4fd83630fba1fac0078c50811f09cc5e840878b6a16dc00c838e8107) (q (ReplayFast.packedGroup 6 0x164c2c8804b0bf62e2c01380211abe133c58183ef0f36164402881a504ea0092010c02700e20c9c00080730016004c02586030cca01842c985750b8216442e38021099e13ac2b28955138212d4280830501820fbc2938525158a085420a402780e20c9c00080730016004c02585fb171601844a78085138a0234048856513ba15846238511004e260a048c4eb0aca2772046c00100c2253c00985930b2225ac6af84cf1b2902160008061129e004c03989b9096a01c4193800b009617f42f682df07360bea039c34100e302c400940618026164c2c8834905e100c643d84b511110086051801380420d24009802107da01a2009c02100260d2c4ec4025800636544a24013802600c40108327004a00041a5834112a6002c02585fb0bfa2e2c3048d9512e201c44c480270a22158403089e50a2a272a038c21b12a617242e3817100e2024449e81fd117e25bc1b78111123d01c626a88a913c210444834061869632cc6dd8393180622fa009c03100420c9c01280010b92171c267834b06823634005804b0bfa18042f6863d1a4e0c944e5801305ba018417c8393073a22fc0488071126a314c4d381f480c3272c2bb86b7021a21fc45f811f127a247c22485f1025e27840ab814d112501664a985930b9216442e381fd117e00243ac81830726300a018c02106962262010c5930b2200c4287889900422762018c0250002164c2c880310a1e254c02c89bd10a6093c4a484cf079617ec2fe8b8b0c1236546018971117e086c27580911aa6279404689cb040e04b448440598b260c341d6839300c222fa018c5930b22143c44c4025804a164c2c88a0c804b26c42e485c105ae2f8c49e402187961dfc60680da8017032c444803110f5000605f8001054202bc03985c90b8216446ce859101d5000605785930b9216442e3800102d2063439a80eb1a85000600080af01e201cc2c98591001600946af8327099e0082012c0d109e2164c2ba85710b9217042c88877110a224412a81491abe13bc4bb821f169221cc234810f0b75002e00080b309ce03c2000c0af0b2616446af807301e20c9c05783490632035c00080c90aea15c427884ef001622444378059004a104444a405990ee17242e082d71b8a1dd2012c5c1043e05342348084801701cc0788327015e0d2418c80d7000203242ba857109e213bc2678593009e17ec3018b8b0bde229c005835f0b92171c0fc898312b223e40488c1312f6220420889848017077c2e485c10b8e06d41008b7d03f2089c493809105962584440848f00d100062ba857109e213bc267859310d623644658c3b004a080c2fd85fd171618242f68b7d033a233c0af800b000201644f188db073a0be2000c1df03d6000436188f507262d7446d40d78b2613ac6b8856511d9028e2c980a2815f03c419380730b9217042e3834b0692363444c89d9004a02bc06b804b0bf6180c2f785931ae225c410180dd059222e411340dd9716037406489070b2635c44b8893d0d66091460989b10262080c2088d2713c2272c638890913c903762c98d7112e2080c267819d02be23fa057c0f106960d240398593015e0e1438d40af86960d244ec8d8d016622640128327099e03e430f80dd01c625dc057893c81f30264010890681ef1cd40c640218b26315407b802101c503de2e485c10b2209d470a82d681c70914136825704aa038c3ba89610596249a078c59307960e1418e40bf808a164c2e485c7031a0e1447b8315075a02fa039c5930b2206340398a0d133d038e1018df1009501ce2c880e300e603ae028879a80e716443cd8565134616442c98d5f0af217240608555096217fc039898e81c717242e082da81c3143c4e940db86760cc44de40cb804a008c4a340b18b26164417840af821e247a056c5930b220842051c5911abd022e4e988990efe11bc19689bc80fb1e8430986fa80ef15040374075854e0c7a019c007006501be36386f712d2197a031c17d03a501665848aff0001010e5f58770807f2e845b9403d822e09fa01dcbf918e60f1c154822b0d1a19bc2fb82cd19862bc409a8bb6805713cc24b807f0dce1a4426940118a06165445540078b3201fc3708b0d0b26128402185b90466163c01d81df000e01240be82430166022c5dd83fc800f1664021803b150e001c29a85b90b261284119858f0022132c2f0830b0056076c5eb81df0466103c0588ae105321c52015c4a10022001c01d81df0bc2010c20380590b3216e42c982330b1e00ac20780b1007a094c6908b44807b010c01d81df0b3200ac17385b90b261284119858f000e00442f0840f015a00f429a80511b0620d4150853d154500f61198af503ae0aec6c1402b8022010c01d81df000e00ac0514011800e010c01d81df080e14d42dc859309421664119858f164a2414260840f005600445eb803d04f100ee01f800700ea101c29a8599008602bc2dc8593094208cc2c7807f0dc21b14028806900fa1c24051817d0982018c64a856d0f9e00445eb803d07720edc1f983c906d2110403b851c802316e42cc801102d60bcc03783b9076e0f24220803a814716e42c984a10b3208cc2c7853509960bcc619827880fb166402185b90b261284119858f053200ac1738aa70316028a03ac03f008601fc3708b0d009205f412180b30e4e2eec0dd40598b3a138c02c403f8b32) (ReplayFast.packedGroup 6 0x1dfc030806f016613f42d086e10d722c34568808909fa1fc411f856d096d01be037807109fa1fba038c09f053e208c27e8cdd0b4205f43708b69161a19ec03a87da80df13f4491809f09fa208c28885a101121b8436f86b90cf619c403782f716ce12dc25e856d089e1e445dd85ff016a09246eb8a9680df13f42d086e10f3e1f12006cc2d0019018602a877480bf01543bf8775018e208c288805f102213fc00e405f90461fe427f8db31755015604a883b00aa1dfc02f8061012a258c40884ff150a01a400085dd16c61ea2030c05f0efe116c5e585a30dce1b7c2fa867109fe01a42ee849107ba11942318ceb0ad6081c2e78caf02c21fa202fc0950ff101560c180690002015402c88550182177414d85a10dc22c34030806f1a7600040598855012a017c400406f800216e402c85dd053604ac0f881a480c3000402a8855018201642ee80610166372440482a110422fd422d83fb09210186000805510aa03042d086e1161a016404a8c150fbe017e328824080b3000442a85dd053614e40768ab300da30144fc88370b2e06440fe40558002014c02a829b07fa14e44fc8b0480ab030404a87170e8608ac2d086e10dbe2a741fe80010cf6177414d8539006227e43908791159e2b6c15582310a2610da029c00110a900be15e802e809f00d4662404b854208e2022c5a10dbe2a74370867b19462bf45e78017027608341e385e4803b0a9c00e8afc807702a437b8bfd17f200ec2b289728073025403f86e10d72014456680390ca1010615083dd08b6030a01bc5a10dbe2a7437385f5127e33f44b682b1055e1a5a01ac667153a2ccc639403180022322002c00507f9009e2a08acd0d3e01ba009c013055209144118511013e16740188035004e31cc0a98b150dea1bdc33d86751abe186c3d181df0a6601046bf803718e22afc062876e808306d40e68a970edd009e1228823013e00c401a8027167a116c3d182a90aca2a8401bc59d05e2105c24683ef07f9009e1548687109e091401a809f08b6009a01ac09f0e0500c61548245013e208c5518bf50e06116c29e802788ae11443c68a2f0f39004e1548012804b08fc011c667153a15942e940218aca326a00ecaa3182a2c3c2a6802d03c21902009c4f71235002e27b800b0d5a15944d7400b8a8619f42b286fb0ba50006009800100d20d3400540138002007459185930b22366c17880010efe004c2c985910b8e26f420e884d16e209e200ec77f0026164c2c880211b360bc44de832913a5004e2c98591003a143c00e801300020d94066899a803b00740128041004500960098001019e164c2c880308027164c2c88013004a009c018c2f113b1009e6cd8025803a004c4ee8001004e0d8c012402780260074011c9dd0aca2762009c013003a00042c985750ae215e42e485910b8e0d4460e8c61105e18d43bf84850a4a0ec406c80d50862009c31682691046008a013c013003a00042b884ab006e2dc40224023909a264a009c0130b82009c00080d9091e1932009c02700020d340098001004e024c1b186310002164c2e485c716e201540fe8035008a0364011894f117600c449b40458b8e17240fe85930b82251405c88b1125a00c60958d98804f009c018804186a20002018c5c10b2212442154027803a2774012c567139d007600e85910f35008e00080d900490076011853d08b621740138023003a00042e485c10b22014402988811b39009e011845b0a7a1dfc20e8c30804b034c471402380d2007400085c101b2123a00ec01d00d1008600085931b1100760008593003a265c010877f00460cac6c48992804700842c9859104b5008600e80010b8200844cf83650925008600e8569132d0076000834d0b26164432140138b22164c29f400b8b8218aa000c591003a004c267800b0002164c2e485c70042063439a815f004a008c4b38d93171617ec027832718820382011c0270ad2171c2e48593031a1cd40af84cf009e17ec5c58d930045009e2c98591064e143c334402580260004012401d804230a4000816b11ee0114020801d0b2606340ef8013004a171c1dc8593004e22dc4db88df156e0c9c08e805e804f15a42b38027137a13744e040279a1a17f430488dd117e13744604021802600040108025911a15a42b3889909ba2272010c0130016000401089670ad2008e2b3897109ba25d2010c0130b22008401184cf0002164c6ca8647171618242fd804b064e310428789d300b234346c389bc804300044a585690ace254c26e89548027002c00085930b22142c6af889913a625c4101856713ca022c1938013188e272c01089530102234412286031b7217bc164822703be02b407981828043164c0c68c2903be22fc6a78c211455004e2c885931abe142c4e9856713ca080c4c4801302ca00840be80250f5e1eac4a886bf0cde009c1228df4804f36e41648beb05b100962c885930a16357c4c480130aae14445d58bb08043004c2c985c90b22171c4a981f5030a1d640408009048a0252005c0010b2617242c885c7032e002c2858d5f1582274c009802112a607d43ac87550ea6159c22e40218b2617242e3816901ed004e2c981df031a254c0f089888017002c00084e309d6274c2b389e4801700042b2856909d62752000c001002601cc00580310b261e52005c01300e201cc000800b064e))) (q (q (ReplayFast.packedGroup 6 0xff401a803115a200643b5401b802e1d8200cc11b0079005e03d8002802b126400a856b19261b441cd8396802b0e7c18b400f801e000a009cad10552008a005c33d0efd002627d877e800b1c6c002400380061e6a003ccc3153d001619a877e8007005400487010026002c001800500fe1b8458680070dce17d433d805108ae045c3b5879719d601e46518bdd12222fac1f082ad1699004e002807f0dc22c340058bf70ed5002e00483fd0026000c29a800b0012001403f86df153a1b9c2fa80510f3224fc67e896d05420f74161845b168a0dfc0188cb90202006a009c003000a01940198003000a02843a7400b8b72000c14a80e500120ff2001c0030f290026002807f0dbe2a74370867b161a000c2ce800b00261de4004829f002e1e34227879100ea1dbc1478bc9104a1ea200bc07f0dbe2a7437385f50dc219ec5868051000600a4036876f0db61ea449f8cfd008225b2009c003001601a40028051053a177400c8183007e0962005c069000a002c1c085dd053a0144187400b800a002c14f81a10092004c119801701fa2b846148126802f1e4400581a100a5004e00581a1009205f4002807f0dc22c34023400b800a001c0058049002601240be800500fe1b845868043002e216a009c01301fa06f2009c2990bd61cb2005c06913be001400385350b3a14341ac40058016004c002802100d2177400e838101820adc00f81e9034a05f45d587608043002c0098069056e007c39c83fc803f1dfc03084ff02fa2eb200ec003004100160058003003a01a4002805f0e72009200ec01f0015004e0058003003a077c015810d0032004c3d1402b803a002c03485b900e20ff2012c0030e7d00760058003003a01a401082950b7216ac1fe401d801601a4001801d0043017c39c8182803b177414a8b8d07020694060817d175634ec3b3401380160b24380801901ea1d8c06080370f49002e3ba82c31046002c00981a101ea01240be82b90bfe06d400e83710eb5007666180231755004e005801300761bfa009c2c30016208c2888003002600943ad801d009a0082012c065005e1aba009c2a9045602a4012868b14f5002e41180030b3a1d94004822b00061de4009851103be0a7c3f782a90046002c11e876f02fa30da00bc07f0dbe2a743d08b00800700ac00b80030a32144404a804503be1dd43f884f90b421fd42a386e10dbe14f4424867b0ce23494062880a8057005c04f80030a3200ac0498b7a80571dac27c8017012a1dd42d086e10dbe19ec54e844f0f22027c00185190a66020c5e78aad08b6018a00bc04500060154025880b0056212c2a0801707fa00e43ba402b805614f402b402b80aa011401588490006012c405807f0dc219ec6c081b50a86000c02a80450096202c1538775003e0ff202bc00300aa0114025880b00fe1b7c54e86e70bea077c00b852d0ba2029410281410d2d012e015884900fe1b8c0018297046601dc42582c50096349202ac05500ae000c14f844f0f2203f45e482a10606116c314892480af1dac03f86e1161a19ec02a800300d200643ba829f00e901561fe8045808a022403f86e10006014437385f50a7204fa022c799011201fc3708051000612cc02a817d17c212ec05982f518aa01640228003052e08cc02b81cd19ae2a4c4ad85de80b301645a5806b032101560018b69008b015428887750ed6022403f86e1161a014400181df17d605fc022405983960fa202ac5b50122000a01fc29d0109000e06f809500fe1b7c54e86e10d8a09141648055000612642a085f90cbe24fc367845b0282059c1b4856f080610d402c400381be025413684b301be02540c1805500fe1b8433d8b0d0dbe000c17f802b150e1d1c3aa803f00b62fda01fc0df012a000c17f8a87155e12cc0c1853109d635fa001c4b301be02540c1818d00aa01fc37086b900a2167425c8a51092a142c543803f00062abc26f899d0ead00fe06f809509661674028818d14a2142c2cc850f00fe1b8435c84b9093a125425e895100aa1b9c2fa8245032e00fc0338a490c8e315c040853d142e02945138a4c8103060c0c6854f149e1ce43e4406780fe1b8435c8951048a067a02dc02d048a000c5d889110a86039c04d82a1029e15fc24d8d411a3210243c8405988861e4202ac0df0c5e0252012c0251621014e2278788803f01a400cc29d011e014c00c8059003e2b9c1678054803f00640298059061a1774047847703be0a7408682c905e2143c522815d0c7618e42f1860900ce1ffc511805b003e02744fb4067937e2dc403789f71292294a00cc0530bba14dc6d481a1016e0204077880900ce028c00c83ce814709b405d4053811e028c02980c10f35028e2128a1b01460d546d440a3884a286c40d83dd0e72023c02980a7094a028a053c17d034a1e6a051c7ab0d76219a049c0fd039a0a3c6d18919046e2182048c06900e314e4038408d8e921d743bc866d0ef500a65f58bf702fa00a2000c0010155022e0008162810b0004377408180021982039c001156501c60008adc80df00040f8406180c21d8402a8bb50b421b7c54e86e1161a01bc034804906f60e043ba8bf918e614f422d892b074a0ea42488cd919c901be02a8061168a128c1bd8c490092091c24040618002015402485350f32208c3b080a90a8201a437b80a70cc21daa02ac05500be) (ReplayFast.packedGroup 4 0x16024857b006601bc017800900e60a7c1c2812b1b86004400240078066001c3338a9d00372ccc2ea400f802e00f2004c0490af60102001c00f00060024279806900761e5a009c03900d1003e014804d0f2a312400187ad0036004c5fc80b30dee19d40348931006600dc05e88c30089000e00b800300520aa43b04003800601a4024802f0066005c02580310049000e0018069009200bc00b804707fa00fc021800f07ba0894225400380d201240178c49008e01a401482a9002e000c02180390a8e0172026c02f009201a2012c025007a006401f85570f5a2a22001c06900061fea00ac541002900360b0800c8057005c015400b9292002a008c0d3002100d601a8010803b0074008404b948600a2002c0370009011e3d6826f07ba010a008c04700d1003e007808c8007004400140499156000a023c097000501162be80028087264400140419462000a01fca19000500f600785fe80770fac00140399286000a01bc427000500d62d3800280671764001402f8b2a000a015c00f0eb900a60078774804b003c15f40238a06000a010c5070005007e2848002803b16a400140198e0201a400c8003001e1dd42ec879500221e5c03e82c30ed6115c01887888033003c00187750036176400c8427009e1d3a00cc00f00061dd400d85d9084e)) (q (ReplayFast.packedGroup 3 0xa400080030ec213c411582a9000a0b345de86d705461a243458687161a19d434c8a9d15a224c45fc802d013215345d2800d171617ec0ee84130ade126c170800b0042007c3d3400584560aa401a801d09e201a4009849308b60f7432985f304de359c098854b176d0006000802915de116c00940018056000411280170e890006001803509e20004002876b052e00c404580070f2a00543cc40078ebe1e343c78233004d0016034802917d6199c54e8035003a0a9c00d400180d200640018023003e00d40d080010082155c3d680e9002e021a001c069009600cc001817d000a001c01883fc800f00dc00b800f000d) (ReplayFast.packedGroup 0 0x2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26441 : (runProg 6 (evenMask 217) (s26441,get4 s26441 0) p26441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h20 h24 h28 h30 h42 h46 h56 h64 h76 h80 h84 h90 h99 h106 h107 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4149 u20 20) u42 42) u84 84) u106 106)
  have u67 := (R (R (R (R Z4150 u20 20) u42 42) u84 84) u106 106)
  have u5 := (R (R (R (R Z4151 u20 20) u42 42) u84 84) u106 106)
  have u69 := (R (R (R (R Z4152 u20 20) u42 42) u84 84) u106 106)
  have u26 := (R (R (R (R (R Z5078 u20 20) u42 42) u84 84) u90 90) u106 106)
  have u43 := (R (R (R (R (R Z5148 u20 20) u42 42) u84 84) u106 106) u107 107)
  have u63 := (R (R (R (R (R Z5156 u20 20) u42 42) u84 84) u106 106) u127 127)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have good : Claims4 f s26441 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R u7 Z1132 7) 24),Z6885,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,(R Z2082 u120 120),Z3355⟩,⟨⟨(R u71 Z320 71),Z5984,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7768 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u46 Z2467 46),Z3610⟩,⟨⟨Z644,Z6212,Z644,Z644⟩,Z1741,(R Z2690 u20 20),(R (R (R (R Z4911 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u26 Z882 26),Z6476,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1903,(R u121 Z2957 121),(R (R Z5131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5609 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1177 u88 88),(R Z6999 u28 28),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R (R Z2268 u12 12) u42 42),Z3415⟩,⟨⟨(R u65 Z415 65),Z6030,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1553,(R u121 Z2535 121),Z3665⟩,⟨⟨Z686,Z6288,Z686,Z686⟩,(R (R u99 (R Z1815 u67 67) 99) u107 107),Z2761,Z4973⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6564 u28 28),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z1937,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7457 u80 80),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2339,Z3491⟩,⟨⟨(R u76 Z522 76),Z6098,(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1602 u127 127),Z2602,Z3789⟩,⟨⟨(R u7 Z725 7),Z6352,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u99 Z1845 99),(R u63 (R u56 Z2827 56) 63),(R (R Z5019 u42 42) u106 106)⟩,⟨⟨(R Z1047 u5 5),Z6626,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u7 Z1987 7),(R u126 Z3200 126),Z5242⟩⟩,⟨⟨⟨Z287,(R (R Z5772 u42 42) u106 106),Z287,Z287⟩,⟨Z1384,(R Z7594 u28 28),Z1384,Z1384⟩,(R u63 (R u43 Z2413 43) 63),Z3547⟩,⟨⟨(R u76 Z596 76),Z6152,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u1 Z1669 1),(R u99 Z2647 99),Z3859⟩,⟨⟨(R u1 Z814 1),Z6414,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1862,(R Z2877 u127 127),(R (R (R (R Z5092 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u24 Z1077 24),Z6702,(R u24 Z1077 24),(R u24 Z1077 24)⟩,(R u56 Z2036 56),Z3317,Z5427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5522 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),Z6889,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2100 57),Z3373⟩,⟨⟨(R u71 Z331 71),Z5998,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1490,Z7796,Z1490,Z1490⟩,Z2488,Z3615⟩,⟨⟨(R Z650 u69 69),Z6232,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1754,Z2706,(R (R Z4927 u42 42) u106 106)⟩,⟨⟨Z909,Z6486,Z909,Z909⟩,(R Z1919 u69 69),(R u121 Z2961 121),(R (R (R (R Z5138 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5613 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z7200 u80 80),Z1235,Z1235⟩,(R u76 Z2288 76),Z3427⟩,⟨⟨(R u65 Z424 65),(R Z6044 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u63 Z1560 63),(R u121 Z2544 121),Z3691⟩,⟨⟨(R Z703 u110 110),(R Z6300 u80 80),(R Z703 u110 110),(R Z703 u110 110)⟩,Z1829,Z2769,Z4983⟩,⟨⟨Z961,Z6580,Z961,Z961⟩,Z1957,Z3117,(R (R Z5179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R Z5712 u42 42) u106 106),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z7502 u28 28),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,(R Z2346 u110 110),Z3501⟩,⟨⟨(R u76 Z575 76),Z6116,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1606,Z2610,Z3806⟩,⟨⟨(R u71 Z748 71),Z6380,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u99 Z1849 99),(R u56 Z2831 56),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1054,Z6664,Z1054,Z1054⟩,(R u71 Z2007 71),(R u126 Z3206 126),(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨Z291,Z5956,Z291,Z291⟩,⟨Z1391,(R Z7648 u28 28),Z1391,Z1391⟩,Z2431,Z3564⟩,⟨⟨Z605,Z6162,Z605,Z605⟩,(R u65 Z1695 65),(R u99 Z2656 99),Z3864⟩,⟨⟨(R u65 Z840 65),Z6432,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1871,(R u56 (R u24 Z2897 24) 56),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6713,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2057,Z3322,Z5439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5545 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),Z6895,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u43 Z2196 43),Z3382⟩,⟨⟨(R u71 Z364 71),Z6014,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1498,Z7838,Z1498,Z1498⟩,(R (R Z2504 u80 80) u110 110),Z3633⟩,⟨⟨Z654,Z6248,Z654,Z654⟩,Z1761,Z2719,Z4953⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6536 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z1923 u69 69),(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z5149 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5643,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1248 57),Z7264,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u46 Z2299 46),Z3443⟩,⟨⟨(R u65 Z431 65),(R Z6062 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u63 Z1572 63),(R u121 Z2551 121),Z3726⟩,⟨⟨(R u7 Z710 7),(R Z6316 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1833,(R u126 Z2806 126),(R (R Z4992 u42 42) u106 106)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6594,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z1971 u110 110),Z3121,Z5208⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5748,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1370,(R Z7529 u28 28),Z1370,Z1370⟩,(R u62 (R u46 Z2358 46) 62),Z3519⟩,⟨⟨(R u76 Z582 76),Z6124,(R u76 Z582 76),(R u76 Z582 76)⟩,(R (R Z1653 u80 80) u88 88),Z2620,Z3827⟩,⟨⟨Z761,Z6392,Z761,Z761⟩,(R u99 Z1853 99),Z2837,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨Z1064,Z6680,Z1064,Z1064⟩,(R u99 (R u71 Z2016 71) 99),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z5275 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5964,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u76 Z1430 76),(R Z7744 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2451 u127 127),Z3572⟩,⟨⟨(R Z623 u5 5),Z6172,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u65 Z1703 65),Z2666,Z3880⟩,⟨⟨(R u65 Z849 65),Z6442,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1885,(R u121 Z2949 121),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨Z1121,(R Z6846 u28 28),Z1121,Z1121⟩,Z2069,Z3331,(R (R Z5454 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5587,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1171 71),Z6899,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 Z2247 43),Z3388⟩,⟨⟨(R u1 Z389 1),Z6022,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u126 Z1536 126),(R u57 Z2512 57),Z3654⟩,⟨⟨Z663,Z6272,Z663,Z663⟩,(R u99 Z1794 99),(R (R Z2741 u54 54) u61 61),Z4966⟩,⟨⟨Z935,(R Z6552 u28 28),Z935,Z935⟩,Z1928,(R u121 Z3059 121),(R (R (R (R Z5153 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5665 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1279 121),(R (R Z7413 u28 28) u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2310,Z3470⟩,⟨⟨(R u76 Z477 76),Z6084,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1582,(R (R Z2582 u54 54) u58 58),Z3776⟩,⟨⟨(R u7 Z719 7),(R Z6336 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1837,(R u126 Z2818 126),(R (R Z5002 u42 42) u106 106)⟩,⟨⟨Z1038,Z6614,Z1038,Z1038⟩,(R Z1976 u110 110),(R u126 (R u121 Z3157 121) 126),(R (R Z5225 u42 42) u106 106)⟩⟩,⟨⟨⟨Z267,(R (R Z5764 u42 42) u106 106),Z267,Z267⟩,⟨Z1376,(R Z7589 u28 28),Z1376,Z1376⟩,(R u46 (R Z2370 u42 42) 46),Z3525⟩,⟨⟨(R u76 Z592 76),Z6138,(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R Z1657 u80 80) u88 88),(R u99 Z2642 99),Z3835⟩,⟨⟨(R Z782 u8 8),Z6402,(R Z782 u8 8),(R Z782 u8 8)⟩,Z1858,(R (R Z2873 u120 120) u127 127),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R Z1073 u69 69),Z6694,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u99 (R u71 Z2022 71) 99),(R u126 Z3302 126),Z5420⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5972 u80 80),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1458,(R Z7761 u28 28),Z1458,Z1458⟩,(R u46 Z2456 46),Z3589⟩,⟨⟨Z631,Z6186,Z631,Z631⟩,(R Z1734 u42 42),(R u56 Z2677 56),Z3884⟩,⟨⟨(R u65 Z856 65),(R Z6456 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1895 u5 5),(R u121 Z2953 121),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R Z1126 u88 88),Z6874,(R Z1126 u88 88),(R Z1126 u88 88)⟩,Z2078,Z3341,(R (R Z5467 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5511 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z6886 u80 80),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,Z2083,Z3357⟩,⟨⟨(R u71 Z321 71),(R Z5992 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1484,Z7787,Z1484,Z1484⟩,Z2472,Z3611⟩,⟨⟨(R Z646 u69 69),Z6220,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1744,Z2694,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u26 Z884 26),Z6478,(R u26 Z884 26),(R u26 Z884 26)⟩,Z1905,(R u121 Z2958 121),(R (R Z5132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5610 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z7014,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,Z2285,Z3420⟩,⟨⟨(R u65 Z418 65),Z6032,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1554,(R u121 Z2538 121),Z3670⟩,⟨⟨Z695,Z6292,Z695,Z695⟩,(R (R u99 (R Z1816 u67 67) 99) u107 107),Z2764,Z4975⟩,⟨⟨(R Z943 u3 3),(R Z6566 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u46 Z1942 46),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5709 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7458 u80 80),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R Z2342 u110 110),Z3495⟩,⟨⟨Z531,Z6100,Z531,Z531⟩,(R Z1603 u127 127),Z2605,Z3799⟩,⟨⟨(R u71 Z742 71),Z6356,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u99 Z1846 99),(R u56 Z2828 56),Z5043⟩,⟨⟨(R Z1049 u5 5),Z6628,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u7 Z1992 7),(R u126 Z3201 126),(R (R Z5248 u42 42) u106 106)⟩⟩,⟨⟨⟨Z288,(R (R Z5775 u42 42) u106 106),Z288,Z288⟩,⟨Z1386,(R Z7595 u28 28),Z1386,Z1386⟩,(R u63 (R u43 Z2418 43) 63),Z3548⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6154,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,(R u99 (R u65 Z1689 65) 99),(R u99 Z2649 99),Z3860⟩,⟨⟨(R u1 Z817 1),Z6416,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1863,(R u56 Z2884 56),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u24 Z1079 24),Z6708,(R u24 Z1079 24),(R u24 Z1079 24)⟩,(R u56 Z2042 56),Z3318,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5532 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),(R Z6891 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2126 121),Z3375⟩,⟨⟨(R u71 Z332 71),Z6008,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1495,Z7808,Z1495,Z1495⟩,Z2497,Z3616⟩,⟨⟨(R Z651 u69 69),(R Z6236 u80 80),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1757,(R (R Z2714 u84 84) u120 120),Z4929⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6488,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z1920 u69 69),(R u121 Z2962 121),(R (R Z5140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5615 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7201 u80 80),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R Z2289 u106 106) u107 107),Z3428⟩,⟨⟨(R u65 Z427 65),Z6048,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u63 Z1566 63),(R u121 Z2547 121),Z3692⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z6304 u80 80),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,Z1830,Z2770,Z4986⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6584,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1960,Z3118,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5713 u42 42) u106 106),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z7522 u28 28),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,Z2347,Z3503⟩,⟨⟨(R u76 Z576 76),Z6118,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u24 Z1614 24),Z2611,Z3809⟩,⟨⟨(R u71 Z749 71),Z6382,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u99 Z1850 99),(R u63 (R u56 Z2833 56) 63),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z1056,Z6666,Z1056,Z1056⟩,(R u99 (R u71 Z2010 71) 99),(R u126 Z3208 126),(R (R Z5271 u42 42) u106 106)⟩⟩,⟨⟨⟨Z292,Z5958,Z292,Z292⟩,⟨Z1393,(R Z7650 u28 28),Z1393,Z1393⟩,(R (R Z2448 u107 107) u127 127),Z3566⟩,⟨⟨Z615,Z6164,Z615,Z615⟩,(R u99 (R u65 Z1698 65) 99),(R u99 Z2658 99),Z3866⟩,⟨⟨(R u65 Z843 65),Z6434,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1873,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R (R (R Z5105 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z1108,(R Z6808 u28 28),Z1108,Z1108⟩,Z2058,Z3324,(R (R Z5444 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5547 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),Z6896,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u43 Z2202 43),Z3384⟩,⟨⟨(R u71 Z367 71),Z6016,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1499,Z7844,Z1499,Z1499⟩,(R (R Z2506 u80 80) u110 110),Z3635⟩,⟨⟨(R u46 Z656 46),(R Z6256 u28 28),(R u46 Z656 46),(R u46 Z656 46)⟩,(R Z1762 u106 106),Z2732,Z4955⟩,⟨⟨(R Z915 u90 90),(R Z6538 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,Z1924,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5150 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5653 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1274 121),(R Z7322 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u46 Z2304 46),Z3445⟩,⟨⟨Z440,Z6068,Z440,Z440⟩,Z1574,Z2560,Z3727⟩,⟨⟨(R u7 Z713 7),(R Z6328 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1834,(R u126 Z2807 126),Z4995⟩,⟨⟨(R Z969 u67 67),Z6596,(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z1972 u110 110),Z3123,Z5209⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5761 u42 42) u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1372,Z7544,Z1372,Z1372⟩,(R u62 (R u46 Z2362 46) 62),Z3521⟩,⟨⟨(R u76 Z586 76),(R Z6130 u28 28),(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z1654 u88 88),(R (R Z2634 u35 35) u59 59),Z3829⟩,⟨⟨Z774,Z6394,Z774,Z774⟩,(R u99 Z1854 99),Z2863,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z1067,Z6682,Z1067,Z1067⟩,(R u71 Z2018 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5288⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5966,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u76 Z1439 76),(R Z7746 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2452 u107 107) u127 127),Z3574⟩,⟨⟨(R Z625 u5 5),(R Z6176 u80 80),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u65 Z1704 65),(R u56 Z2667 56),Z3881⟩,⟨⟨(R u65 Z851 65),Z6444,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1888,(R u121 Z2950 121),(R (R Z5111 u20 20) u84 84)⟩,⟨⟨(R Z1123 u88 88),Z6858,(R Z1123 u88 88),(R Z1123 u88 88)⟩,Z2071,Z3333,Z5456⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5588 u42 42) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1172 71),Z6900,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u43 Z2248 43),Z3390⟩,⟨⟨(R u1 Z392 1),Z6024,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 Z1541 126),(R u57 Z2515 57),Z3656⟩,⟨⟨(R u46 Z665 46),Z6276,(R u46 Z665 46),(R u46 Z665 46)⟩,(R u99 Z1797 99),(R (R Z2743 u54 54) u61 61),Z4968⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6554 u28 28),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u46 Z1929 46),(R (R Z3069 u107 107) u127 127),(R (R (R (R Z5155 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5666 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1280 121),(R (R Z7444 u28 28) u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2332,Z3471⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6086,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1590,(R Z2584 u58 58),Z3778⟩,⟨⟨(R u7 Z720 7),(R Z6340 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1838,(R Z2821 u120 120),(R (R Z5013 u42 42) u106 106)⟩,⟨⟨Z1041,Z6620,Z1041,Z1041⟩,Z1977,(R u126 Z3195 126),Z5227⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5766 u42 42) u106 106),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1377,(R Z7591 u28 28),Z1377,Z1377⟩,Z2401,Z3534⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6146,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R (R Z1658 u80 80) u88 88),Z2644,Z3837⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z6404,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,Z1859,(R Z2874 u120 120),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R Z1074 u69 69),Z6696,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u71 Z2023 71),(R u126 Z3303 126),(R (R Z5421 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5974,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,(R Z7763 u28 28),Z1461,Z1461⟩,Z2459,Z3591⟩,⟨⟨Z632,Z6188,Z632,Z632⟩,Z1735,(R u56 Z2678 56),Z3886⟩,⟨⟨Z859,Z6458,Z859,Z859⟩,(R Z1897 u5 5),(R u121 Z2954 121),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z1127,Z6876,Z1127,Z1127⟩,(R Z2079 u120 120),Z3351,(R (R Z5468 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5513,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 (R u7 Z1137 7) 24),Z6887,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,(R u57 (R u43 Z2095 43) 57),Z3359⟩,⟨⟨(R u71 Z322 71),Z5994,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1485,Z7788,Z1485,Z1485⟩,Z2485,Z3613⟩,⟨⟨(R Z647 u69 69),Z6224,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1750,Z2695,Z4922⟩,⟨⟨(R Z887 u20 20),Z6482,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1911,(R u121 Z2959 121),(R (R Z5134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5611 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z7097 u28 28),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,(R u76 Z2286 76),Z3422⟩,⟨⟨(R u65 Z421 65),Z6036,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1555,(R u121 Z2541 121),Z3689⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z6296 u80 80),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,(R (R u99 (R Z1817 u67 67) 99) u107 107),Z2766,Z4979⟩,⟨⟨Z954,(R Z6568 u28 28),Z954,Z954⟩,Z1951,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5174 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5710 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R Z7466 u80 80),Z1341,Z1341⟩,(R Z2344 u110 110),Z3498⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6108,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R Z1604 u127 127),Z2607,Z3803⟩,⟨⟨(R u71 Z745 71),(R Z6362 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u99 Z1847 99),(R u56 Z2829 56),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z1051,Z6658,Z1051,Z1051⟩,(R u7 Z1993 7),(R u126 Z3203 126),(R (R Z5258 u42 42) u106 106)⟩⟩,⟨⟨⟨Z289,(R (R Z5777 u42 42) u106 106),Z289,Z289⟩,⟨Z1389,(R Z7596 u28 28),Z1389,Z1389⟩,(R u63 (R u43 Z2420 43) 63),Z3550⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6156,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,(R u65 Z1692 65),(R u99 Z2651 99),Z3861⟩,⟨⟨(R u1 Z823 1),Z6428,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1864,(R u56 (R u24 Z2885 24) 56),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z1082,Z6710,Z1082,Z1082⟩,(R u56 Z2047 56),Z3320,(R (R Z5433 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5534,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1145 7),Z6892,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2128 121),Z3376⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6010,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1496,Z7810,Z1496,Z1496⟩,(R (R Z2502 u80 80) u110 110),Z3619⟩,⟨⟨Z652,Z6240,Z652,Z652⟩,(R Z1759 u106 106),(R (R Z2717 u84 84) u120 120),Z4933⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6492,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z1921 u69 69),(R u121 Z2963 121),(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5625,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7217 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2295,Z3430⟩,⟨⟨(R u65 Z428 65),Z6052,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u63 Z1569 63),(R u121 Z2548 121),Z3696⟩,⟨⟨Z705,(R (R Z6310 u28 28) u80 80),Z705,Z705⟩,Z1831,Z2771,Z4987⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6588,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1963,Z3119,(R (R Z5183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z5715 u42 42) u106 106),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1368,(R Z7525 u28 28),Z1368,Z1368⟩,(R u62 (R u46 Z2351 46) 62),Z3505⟩,⟨⟨(R u76 Z580 76),Z6120,(R u76 Z580 76),(R u76 Z580 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2612,Z3823⟩,⟨⟨(R u71 Z751 71),Z6384,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u99 Z1851 99),(R u63 (R u56 Z2834 56) 63),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z1058,Z6672,Z1058,Z1058⟩,(R u71 Z2012 71),(R u126 (R Z3210 u110 110) 126),(R (R Z5272 u42 42) u106 106)⟩⟩,⟨⟨⟨Z293,Z5960,Z293,Z293⟩,⟨(R u76 Z1426 76),(R Z7737 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2449 u107 107),Z3568⟩,⟨⟨(R Z620 u5 5),Z6166,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u99 (R u65 Z1700 65) 99),(R u99 Z2659 99),Z3868⟩,⟨⟨(R u65 Z845 65),Z6436,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1874,(R u57 Z2946 57),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨Z1110,(R Z6839 u28 28),Z1110,Z1110⟩,Z2061,Z3325,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5559,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),Z6897,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u43 (R Z2213 u35 35) 43) u59 59),Z3385⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z6018,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,(R u126 Z1530 126),Z2507,Z3639⟩,⟨⟨Z657,Z6260,Z657,Z657⟩,(R Z1763 u106 106),Z2735,Z4958⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6548 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1925,(R u121 Z3046 121),(R (R (R (R Z5151 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),(R Z7358 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2306,Z3446⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6080,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,Z1580,Z2576,Z3742⟩,⟨⟨(R u7 Z714 7),(R Z6332 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1835,(R u126 Z2815 126),Z4997⟩,⟨⟨Z1023,Z6600,Z1023,Z1023⟩,(R Z1974 u110 110),(R u126 (R u121 Z3155 121) 126),(R (R Z5212 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5762 u42 42) u106 106),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1373,(R Z7568 u28 28),Z1373,Z1373⟩,(R u62 (R u46 Z2364 46) 62),Z3522⟩,⟨⟨(R u76 Z587 76),(R Z6132 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,(R Z1655 u80 80),(R Z2635 u59 59),Z3830⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z6398,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,Z1856,Z2864,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R Z1070 u69 69),Z6686,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2019 71),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5293⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5968,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7757 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2453 u107 107) u127 127),Z3575⟩,⟨⟨Z628,Z6180,Z628,Z628⟩,Z1712,Z2668,Z3882⟩,⟨⟨(R u65 Z853 65),Z6446,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1893 u5 5),(R u121 Z2951 121),(R (R (R (R Z5117 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R Z1124 u88 88),Z6859,(R Z1124 u88 88),(R Z1124 u88 88)⟩,Z2074,Z3335,(R (R Z5465 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5598 u42 42) u106 106),Z35,Z35⟩,⟨(R u71 Z1174 71),(R Z6961 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u43 Z2250 43),Z3412⟩,⟨⟨(R u1 Z398 1),Z6026,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 Z1542 126),(R u57 Z2516 57),Z3661⟩,⟨⟨(R u46 Z670 46),Z6284,(R u46 Z670 46),(R u46 Z670 46)⟩,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R Z2744 u54 54) u61 61),(R (R Z4969 u42 42) u106 106)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6560 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z1931,Z3071,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5668 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z7451 u28 28) u80 80),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2334,Z3472⟩,⟨⟨Z493,Z6092,Z493,Z493⟩,Z1591,(R (R Z2586 u54 54) u58 58),Z3780⟩,⟨⟨(R u7 Z722 7),(R Z6342 u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1842 u35 35),Z2825,(R (R Z5014 u42 42) u106 106)⟩,⟨⟨(R Z1044 u5 5),Z6622,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u7 Z1981 7),(R u126 Z3197 126),(R (R Z5237 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5768 u42 42) u106 106),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1379,(R Z7592 u28 28),Z1379,Z1379⟩,(R u43 Z2402 43),Z3545⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6148,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z1659,(R u99 Z2645 99),Z3854⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z6410 u28 28),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,Z1860,(R (R Z2875 u120 120) u127 127),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R Z1075 u69 69),Z6698,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2030,(R u126 Z3306 126),Z5423⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5976,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7764 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2461,Z3596⟩,⟨⟨Z635,(R Z6196 u28 28),Z635,Z635⟩,(R Z1738 u42 42),Z2680,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z864,Z6460,Z864,Z864⟩,Z1899,(R u121 Z2955 121),(R (R Z5123 u20 20) u84 84)⟩,⟨⟨(R Z1128 u88 88),Z6879,(R Z1128 u88 88),(R Z1128 u88 88)⟩,(R Z2080 u120 120),Z3352,(R (R Z5469 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u7 Z1139 7) 24),Z6888,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,(R u57 (R u43 Z2097 43) 57),Z3372⟩,⟨⟨(R u71 Z330 71),Z5996,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1487,Z7791,Z1487,Z1487⟩,Z2486,Z3614⟩,⟨⟨(R Z649 u69 69),Z6226,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1751,Z2700,Z4924⟩,⟨⟨Z897,Z6484,Z897,Z897⟩,Z1914,(R u121 Z2960 121),(R (R Z5136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5612 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R (R Z1203 u8 8) u20 20) 24),Z7158,(R u24 (R (R Z1203 u8 8) u20 20) 24),(R u24 (R (R Z1203 u8 8) u20 20) 24)⟩,(R u76 Z2287 76),Z3425⟩,⟨⟨(R u65 Z422 65),Z6040,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u63 Z1557 63),(R u121 Z2542 121),Z3690⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z6298 u80 80),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,Z1818,Z2767,(R (R Z4981 u42 42) u106 106)⟩,⟨⟨Z958,Z6572,Z958,Z958⟩,Z1954,Z3115,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5711 u42 42) u106 106),Z141,Z141⟩,⟨Z1358,(R Z7491 u28 28),Z1358,Z1358⟩,(R Z2345 u110 110),Z3500⟩,⟨⟨(R u76 Z574 76),(R Z6112 u80 80),(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1605 u127 127),Z2608,Z3805⟩,⟨⟨(R u71 Z746 71),Z6370,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u99 Z1848 99),(R u63 (R u56 Z2830 56) 63),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z1053,Z6660,Z1053,Z1053⟩,(R u7 Z1997 7),(R u126 Z3204 126),(R (R Z5269 u42 42) u106 106)⟩⟩,⟨⟨⟨Z290,(R (R Z5784 u42 42) u106 106),Z290,Z290⟩,⟨Z1390,Z7628,Z1390,Z1390⟩,Z2429,Z3563⟩,⟨⟨Z599,Z6160,Z599,Z599⟩,(R u65 Z1694 65),(R u99 Z2655 99),Z3862⟩,⟨⟨(R u1 Z828 1),Z6430,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1870,(R u56 (R u24 Z2888 24) 56),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R u24 Z1088 24),Z6712,(R u24 Z1088 24),(R u24 Z1088 24)⟩,(R Z2052 u8 8),Z3321,Z5435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5543 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),Z6893,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2131 u106 106) u107 107),Z3380⟩,⟨⟨(R u71 Z361 71),Z6012,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1497,Z7813,Z1497,Z1497⟩,(R (R Z2503 u80 80) u110 110),Z3620⟩,⟨⟨Z653,Z6244,Z653,Z653⟩,(R Z1760 u106 106),(R (R Z2718 u84 84) u120 120),Z4952⟩,⟨⟨(R Z913 u84 84),(R Z6534 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z1922 u69 69),(R u121 Z2964 121),(R (R Z5144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5628,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z7263,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R u46 Z2297 46),Z3441⟩,⟨⟨(R u65 Z430 65),Z6056,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u63 Z1571 63),(R u121 Z2550 121),Z3716⟩,⟨⟨(R u7 Z707 7),(R (R Z6312 u28 28) u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1832,(R u126 Z2803 126),Z4991⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6592,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1966,Z3120,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z5743,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1369,(R Z7527 u28 28),Z1369,Z1369⟩,(R u62 (R u46 Z2356 46) 62),Z3517⟩,⟨⟨(R u76 Z581 76),Z6122,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1639,Z2613,Z3826⟩,⟨⟨(R Z754 u80 80),Z6386,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u99 Z1852 99),(R u63 Z2836 63),(R (R (R (R Z5063 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z1060,Z6674,Z1060,Z1060⟩,(R u71 Z2013 71),(R u63 Z3231 63),(R (R Z5273 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5962,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1427,(R Z7739 u28 28),Z1427,Z1427⟩,(R (R Z2450 u107 107) u127 127),Z3570⟩,⟨⟨(R Z621 u5 5),Z6168,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u99 (R u65 Z1701 65) 99),Z2661,Z3875⟩,⟨⟨(R u65 Z847 65),Z6440,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1879,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z5109 u20 20) u84 84)⟩,⟨⟨Z1119,(R Z6844 u28 28),Z1119,Z1119⟩,Z2067,Z3326,Z5450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5562,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),Z6898,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2242,Z3386⟩,⟨⟨Z387,Z6020,Z387,Z387⟩,(R u126 Z1535 126),(R u57 Z2509 57),Z3641⟩,⟨⟨(R u46 Z659 46),Z6264,(R u46 Z659 46),(R u46 Z659 46)⟩,(R Z1764 u106 106),(R (R Z2740 u54 54) u61 61),Z4960⟩,⟨⟨Z917,(R Z6550 u28 28),Z917,Z917⟩,(R u46 Z1926 46),(R u121 Z3048 121),(R (R (R (R Z5152 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5659,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),(R Z7360 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2308,Z3469⟩,⟨⟨(R u76 Z467 76),Z6082,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1581,(R (R Z2581 u54 54) u58 58),Z3756⟩,⟨⟨(R u7 Z716 7),(R Z6334 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1836,(R u126 Z2816 126),Z4998⟩,⟨⟨Z1032,Z6610,Z1032,Z1032⟩,(R Z1975 u110 110),(R u126 (R u121 Z3156 121) 126),Z5222⟩⟩,⟨⟨⟨Z247,(R (R Z5763 u42 42) u106 106),Z247,Z247⟩,⟨Z1375,(R Z7588 u28 28),Z1375,Z1375⟩,(R u62 (R u46 Z2368 46) 62),Z3524⟩,⟨⟨(R u76 Z588 76),Z6136,(R u76 Z588 76),(R u76 Z588 76)⟩,(R (R Z1656 u80 80) u88 88),Z2640,Z3833⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z6400,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,Z1857,(R (R Z2872 u120 120) u127 127),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R Z1072 u69 69),Z6688,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u99 (R u71 Z2021 71) 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5308⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5970 u80 80),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1447,(R Z7759 u28 28),Z1447,Z1447⟩,Z2454,Z3579⟩,⟨⟨Z629,Z6184,Z629,Z629⟩,Z1724,(R u56 Z2671 56),Z3883⟩,⟨⟨(R u65 Z854 65),Z6448,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1894 u5 5),(R u121 Z2952 121),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R Z1125 u88 88),Z6861,(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R Z2077 u120 120),Z3339,(R (R Z5466 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5601,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),(R Z6997 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2259,Z3413⟩,⟨⟨(R u1 Z402 1),Z6028,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u126 Z1546 126),(R u57 Z2518 57),Z3663⟩,⟨⟨Z683,Z6286,Z683,Z683⟩,(R u99 (R Z1814 u67 67) 99),Z2755,Z4971⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z6562 u28 28),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u46 Z1935 46),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5670 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7456 u80 80),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2336,Z3475⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6094,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R Z1601 u127 127),Z2599,Z3783⟩,⟨⟨(R u7 Z723 7),(R Z6348 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1844,(R u56 Z2826 56),(R (R Z5015 u42 42) u106 106)⟩,⟨⟨(R Z1046 u5 5),Z6624,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u7 Z1986 7),(R u126 Z3199 126),Z5239⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5770 u42 42) u106 106),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1381,(R Z7593 u28 28),Z1381,Z1381⟩,(R u63 (R u43 Z2407 43) 63),Z3546⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6150,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R u1 Z1666 1),Z2646,Z3858⟩,⟨⟨Z811,(R Z6412 u28 28),Z811,Z811⟩,Z1861,(R (R Z2876 u120 120) u127 127),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨Z1076,Z6700,Z1076,Z1076⟩,Z2035,(R (R Z3315 u120 120) u127 127),Z5425⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),Z5980,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7766 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2463,Z3609⟩,⟨⟨Z641,Z6200,Z641,Z641⟩,Z1739,(R u56 Z2683 56),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u26 Z873 26),Z6472,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1902,(R u121 Z2956 121),(R (R (R (R Z5128 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z1129,Z6884,Z1129,Z1129⟩,(R Z2081 u120 120),Z3353,(R (R Z5471 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26441 ok26441)
