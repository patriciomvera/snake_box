import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33987 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646433067019) (lf 101165808025632) (lf 90117)) (node (lf 11544125602) (lf 954857686116761644) (lf 11544125602) (lf 11544125602)) (node (lf 6375989323) (lf 1103500665089097736) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 5903624711100845686792) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 80999653353768227677749252) (lf 622616) (lf 7674755353052736733222) (lf 80999653353768227677749252)) (node (lf 12416508055) (lf 9371927876426256826426) (lf 12416508055) (lf 12416508055)) (node (lf 66526426865737) (lf 138001058545686) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 8191237149027105013768) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233367) (lf 9150449837458353291292) (lf 7453376422963449479230) (lf 48930482233367)) (node (lf 106115557171361) (lf 1026930672914841672) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971973) (lf 16443179172) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 891813890684928012) (lf 3522875) (lf 3522875))) (node (node (lf 1826971) (lf 981894675969933352) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 8486529211176512684116) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 134703731900490) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457383) (lf 6494001593950499291158) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 17046683655) (lf 8781623044573571514400) (lf 1597587)) (node (lf 97318390243469) (lf 1026915280154820652) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1103473177566429196) (lf 6107619411) (lf 6107619411)) (node (lf 893021) (lf 828744803935240200) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 1026940568519524376) (lf 972870984980430890) (lf 2214731789)) (node (lf 34638576115755) (lf 8486403099391829803072) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 137999716401178) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 5534689831825006821388) (lf 3195163) (lf 3195163))) (node (node (lf 10537361555) (lf 8486457122796149047324) (lf 972885278631592004) (lf 10537361555)) (node (lf 14161584323) (lf 9371972920119112007752) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 138004682539118) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 6493929535256949604372) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 116555346772008) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 125351439925334) (lf 57729796874249) (lf 57729796874249)) (node (lf 15839396016) (lf 1103500668712976446) (lf 15839396016) (lf 15839396016)) (node (lf 3375481) (lf 7674728322658879438870) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 327704) (lf 111063023779914) (lf 13221601413)) (node (lf 7449468971) (lf 9371810782835944980538) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731860) (lf 134699570495500) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826438225983) (lf 7010483398720960593928) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 139646433312792) (lf 8781587024572645507120) (lf 12013707411)) (node (lf 12685107373) (lf 105560230510656) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 134701181567008) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 8781316788803793485836) (lf 3260711) (lf 3260711))) (node (node (lf 51129505521677) (lf 8486529180390187106332) (lf 8191291228506517274698) (lf 51129505521677)) (node (lf 46734143692805) (lf 14630469708) (lf 46734143692805) (lf 46734143692805)) (node (lf 1108016365720617126) (lf 134701315325990) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178833) (lf 7453205263087864905748) (lf 3178833) (lf 3178833))) (node (node (lf 125355869642914) (lf 7379535393577343860780) (lf 125355869642914) (lf 125355869642914)) (node (lf 936859236700815496) (lf 126459138850916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007219) (lf 1130514570432561222) (lf 2007219) (lf 2007219)) (node (lf 3359103) (lf 738678310154010650) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605864921497911300) (lf 102261695397912) (lf 122056797388894) (lf 79791760605864921497911300)) (node (lf 417827) (lf 116560715481146) (lf 417827) (lf 417827)) (node (lf 9003002018649834291348) (lf 1103486372243030036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 7305658325498614562824) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 774704904928591900) (lf 108864000032838) (lf 954848892909928580)) (node (lf 1581247) (lf 981894675969966152) (lf 1581247) (lf 1581247)) (node (lf 69825364418639) (lf 1130514567882424352) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178801) (lf 828750301761896460) (lf 3178801) (lf 3178801))) (node (node (lf 103914654638221) (lf 1144008871808172072) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026937276696404100) (lf 139646433312844) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 58830516477995) (lf 138001058758704) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440987) (lf 891794097059708948) (lf 3440987) (lf 3440987))) (node (node (lf 57727112241161) (lf 8486403088396713525292) (lf 57727112241161) (lf 57727112241161)) (node (lf 14631395522) (lf 1130484879457419272) (lf 14631395522) (lf 14631395522)) (node (lf 8523817079) (lf 1130534361910591562) (lf 8523817079) (lf 8523817079)) (node (lf 102260353220619) (lf 7453376403172240179226) (lf 102260353220619) (lf 102260353220619))))) (node (node (node (node (lf 155655) (lf 116555346771979) (lf 7674728328156437577760) (lf 155655)) (node (lf 1417261) (lf 11543429164) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 137997836943368) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 6493920521460625080328) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 94568470126724) (lf 136347495530520) (lf 7305703380186586021930) (lf 94568470126724)) (node (lf 12819259543) (lf 136351925076026) (lf 12819259543) (lf 12819259543)) (node (lf 12691760790363645214744) (lf 1130512368188047382) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195157) (lf 8191246156226359771144) (lf 3195157) (lf 3195157))) (node (node (lf 48929945329673) (lf 8043681221830785957916) (lf 7674755366246876266558) (lf 48929945329673)) (node (lf 869299194305118368) (lf 8486484168583169130568) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1603340847750594628) (lf 134703329083460) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3277119) (lf 101164465848332) (lf 3277119) (lf 3277119))) (node (node (lf 999903581619568790) (lf 1144024264971190312) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 44535120453641) (lf 9371981933915436531796) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538449985582) (lf 118759604838488) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441003) (lf 7305676347593705472022) (lf 3441003) (lf 3441003)))) (node (node (node (lf 872488965) (lf 139646433312779) (lf 972868789983707174) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1116987273641803820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 1130500272888872972) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 7969669054559328321544) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 1144034160575987736) (lf 101166881767472) (lf 3288473609)) (node (lf 11585104751532957909018) (lf 105558888251456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 1130500273828397082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 6124985642184786214924) (lf 3375389) (lf 3375389))) (node (node (lf 120407060603027) (lf 10469687324) (lf 8191264204709729747014) (lf 120407060603027)) (node (lf 15235342531) (lf 1144024264971468872) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 134702523793446) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342663) (lf 675621314945531924) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 14630469672) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485861384) (lf 125358956118106) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 974899) (lf 134702925938750) (lf 974899) (lf 974899)) (node (lf 3473785) (lf 8191246163922941165590) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7231862348606289805445) (lf 837764092583575576) (lf 891817190830424126) (lf 7231862348606289805445)) (node (lf 1450033) (lf 8043681238323460374586) (lf 1450033) (lf 1450033)) (node (lf 121510599237843) (lf 1103464382010146836) (lf 121510599237843) (lf 121510599237843)) (node (lf 140204310388959) (lf 7969714090555602108424) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161207443) (lf 85767678656540) (lf 909831590682116158) (lf 14161207443)) (node (lf 12684992669) (lf 9371927879724791709760) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 1130496975696117792) (lf 6241869901) (lf 6241869901)) (node (lf 3457321) (lf 7453160222693544607756) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397525) (lf 1035913683316555804) (lf 8781623067663315697738) (lf 88521223397525)) (node (lf 97926681079912863791333380) (lf 1117012562409111628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 1130500274902138922) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342673) (lf 972867689398337556) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 8486340038001930223660) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 15435907174) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 1130525565549002822) (lf 2023603) (lf 2023603)) (node (lf 3473791) (lf 7453205266386399789082) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13422895236) (lf 981890277923356696) (lf 7969786164642314584102) (lf 13422895236)) (node (lf 1466515) (lf 9371900854828492554298) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 1103496267847827476) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 891813890416492552) (lf 3227913) (lf 3227913))) (node (node (lf 116558702747780) (lf 837755298369716252) (lf 999910180299456586) (lf 116558702747780)) (node (lf 17114325179) (lf 109958276939848) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 1103503965234642976) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 792723703766319116) (lf 3309873) (lf 3309873))) (node (node (lf 6936696433977169445004) (lf 1026922976333217832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 116555346788436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 1130512369932877872) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3277151) (lf 8781623037976501747732) (lf 3277151) (lf 3277151))) (node (node (lf 1333122667527872520) (lf 954857684640301100) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 59928551710789) (lf 137999716253704) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523800663) (lf 1130525566756962392) (lf 8523800663) (lf 8523800663)) (node (lf 1026922976333217803) (lf 747687708834709536) (lf 1026922976333217803) (lf 1026922976333217803))))) (node (node (node (node (lf 286739) (lf 14630469643) (lf 891800694129475616) (lf 286739)) (node (lf 1351139265060642858) (lf 8486484153190006341676) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 12396576851988690042896) (lf 1130485979237498892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040507) (lf 7674512142180183867400) (lf 1040507) (lf 1040507))) (node (node (lf 94568470126724) (lf 1035944469373550616) (lf 999900283755282474) (lf 94568470126724)) (node (lf 1107989974287270054) (lf 9150620990736868098106) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16644776148) (lf 1103500666028621846) (lf 16644776148) (lf 16644776148)) (node (lf 3211543) (lf 7969903241739952013320) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 10469605404) (lf 7453376426261984362564) (lf 1269787)) (node (lf 1597507) (lf 125357748158536) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 134703731736650) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440961) (lf 7453376395475658784780) (lf 3440961) (lf 3440961))) (node (node (lf 35736342700049) (lf 622632) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933703852101) (lf 1035947767908483158) (lf 48933703852101) (lf 48933703852101)) (node (lf 17047609574) (lf 16845832296) (lf 17047609574) (lf 17047609574)) (node (lf 3285391) (lf 7305703369191469744150) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 1026906483658555416) (lf 999892586771234858) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 864793388137316410) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 981901281160872082) (lf 1130507969470382092) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1941725) (lf 7231817306008113594376) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 16643981336) (lf 7674737344151785357360) (lf 5436219409)) (node (lf 105015911276715) (lf 1116998268757835840) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 1130511268944838682) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522845) (lf 7010429357724455305228) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 119857237147676) (lf 8191291226307494019142) (lf 120409073868947)) (node (lf 1613893) (lf 1035944469373550668) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 1130511269750145062) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 7305604288900155785236) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 15435874344) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 139652607492186) (lf 119311039013063) (lf 119311039013063)) (node (lf 811091) (lf 1103496271069052996) (lf 811091) (lf 811091)) (node (lf 3219847) (lf 8191264178321450680342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 11543085080) (lf 1071965573972082758) (lf 581639)) (node (lf 11215841098488869093392) (lf 9150485882748046737466) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237829) (lf 1130491477332590612) (lf 121510599237829) (lf 121510599237829)) (node (lf 1148555359906676926) (lf 765702105733611528) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1220629) (lf 85769020833820) (lf 936856486981271620) (lf 1220629)) (node (lf 69823216705583) (lf 136352327729216) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241755165) (lf 101165808181280) (lf 6241755165) (lf 6241755165)) (node (lf 3260715) (lf 6125012663782550487052) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 1144000075715657756) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 16643981388) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738633) (lf 1130512369530224682) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473749) (lf 999900282278887444) (lf 3473749) (lf 3473749))) (node (node (lf 88859811084653856798556166) (lf 8486367059599694495788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 17046683754) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 1130534361642156102) (lf 1859795) (lf 1859795)) (node (lf 1026906483658555403) (lf 7453250302382673575962) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 106507) (lf 109956263641112) (lf 909828290939273254) (lf 106507)) (node (lf 20669939732) (lf 102261695627322) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038389123694614) (lf 1130488178931875862) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178765) (lf 101164197412872) (lf 3178765) (lf 3178765))) (node (node (lf 10256777027746147745798) (lf 837755299711893532) (lf 114361558171728) (lf 10256777027746147745798)) (node (lf 35738356162593) (lf 8043735289215570313288) (lf 35738356162593) (lf 35738356162593)) (node (lf 106993846205060452603936802) (lf 1103512761327796256) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3473717) (lf 999889286625738764) (lf 3473717) (lf 3473717))) (node (node (lf 8117414155484147122316) (lf 900825483422728232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13423403202) (lf 8486484175180238897236) (lf 13423403202) (lf 13423403202)) (node (lf 7315742765) (lf 1103503966308384816) (lf 7315742765) (lf 7315742765)) (node (lf 3375461) (lf 7674566193072293806102) (lf 3375461) (lf 3375461))) (node (node (lf 58827831894059) (lf 1026915279751970860) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114947140) (lf 134702523547656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040055) (lf 1130534363252768862) (lf 2040055) (lf 2040055)) (node (lf 12885426183) (lf 828753601639006240) (lf 12885426183) (lf 12885426183))))) (node (node (node (node (lf 1204357) (lf 15301640203) (lf 909815092638990368) (lf 1204357)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1130491476795719692) (lf 1728595) (lf 1728595)) (node (lf 2089211) (lf 738672811387830280) (lf 2089211) (lf 2089211))) (node (node (lf 385035) (lf 7114244120) (lf 8781541985277836836906) (lf 385035)) (node (lf 1107989973884518550) (lf 9372062984415078187066) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 137998776467478) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 936823496263729160) (lf 3326231) (lf 3326231))) (node (node (lf 10404224881745549475850) (lf 1116978477548535836) (lf 909834883848290372) (lf 10404224881745549475850)) (node (lf 5570650179) (lf 139651399532616) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 138003608797278) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 8191264172823892541452) (lf 3227973) (lf 3227973))) (node (node (lf 1297071879269580816) (lf 139646433067048) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 48933166948361) (lf 15435874390) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906513073) (lf 1130512370872401982) (lf 15906513073) (lf 15906513073)) (node (lf 3359091) (lf 792716004769005590) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074084997) (lf 109955994943512) (lf 972874287541846064) (lf 11074084997)) (node (lf 4228259887) (lf 8412580091001303466042) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076821) (lf 1130514566540247052) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089087) (lf 6125039683181291503624) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 1144039658134208536) (lf 7969903263730184568880) (lf 1812127763)) (node (lf 9224227824150619963546) (lf 8412670166292385923136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 1103500666297057306) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 7674512144379207122956) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 126454307012636) (lf 8781623065464292442182) (lf 18143888236557)) (node (lf 46734412161093) (lf 704588) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 1130514568285077542) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440973) (lf 6493974571253223391252) (lf 3440973) (lf 3440973))) (node (node (lf 8338730055520019054755) (lf 1035953265466703912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 1035947768177016922) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 134703328591940) (lf 2023669) (lf 2023669)) (node (lf 3441021) (lf 936831192845123606) (lf 3441021) (lf 3441021)))) (node (node (node (lf 40134926016521) (lf 900822184887795736) (lf 972891879727890512) (lf 40134926016521)) (node (lf 12953460909) (lf 12482871354) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 1130496974890811412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 972867688593031176) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 774704902915325980) (lf 909835988728627270) (lf 83418980732527781374738436)) (node (lf 1432213954964701230) (lf 1035933474525855808) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 121510666338460) (lf 1103489671583268896) (lf 121510666338460) (lf 121510666338460)) (node (lf 3391789) (lf 7453178237092054122508) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 954857684640038952) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696404162) (lf 1117018059967332428) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282196222757367775272) (lf 1130525563669954602) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424599) (lf 7453367392674450538516) (lf 3424599) (lf 3424599))) (node (node (lf 15503515811) (lf 900814488574951468) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 1117019159479009382) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 1130525565817438282) (lf 2040053) (lf 2040053)) (node (lf 1026915279751708683) (lf 999900282681540634) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1155085) (lf 1035937872303685656) (lf 101166210678822) (lf 1155085)) (node (lf 12416606375) (lf 8412697184591615311930) (lf 12416606375) (lf 12416606375)) (node (lf 48934106603545) (lf 1130496975025029142) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326221) (lf 7305793433487435923464) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768341) (lf 8043645193033766928412) (lf 1071978769453793374) (lf 18143619768341)) (node (lf 106115691389105) (lf 954873079279550536) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 134701584252970) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 7305676342096147333132) (lf 3391803) (lf 3391803))) (node (node (lf 1564833) (lf 105560230330408) (lf 1564833) (lf 1564833)) (node (lf 15436669122) (lf 126458065109076) (lf 15436669122) (lf 15436669122)) (node (lf 1941733) (lf 1130534360165761072) (lf 1941733) (lf 1941733)) (node (lf 3506533) (lf 891802896239738902) (lf 3506533) (lf 3506533))) (node (node (lf 90068884532267570048622602) (lf 1144008871808434220) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 1130511267736879112) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929)) (node (lf 116553870311435) (lf 891813892027105312) (lf 116553870311435) (lf 116553870311435)))))) (node (node (node (node (node (lf 155653) (lf 14227767303) (lf 855771897110446112) (lf 155653)) (node (lf 12483657899) (lf 9150539918246993887276) (lf 12483657899) (lf 12483657899)) (node (lf 7449731147) (lf 1130522262853320712) (lf 7449731147) (lf 7449731147)) (node (lf 206716307046488) (lf 738671711876186120) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 81000833945388945089052676) (lf 125351037075480) (lf 7969903258232626429990) (lf 81000833945388945089052676)) (node (lf 16577405095) (lf 125356808634426) (lf 16577405095) (lf 16577405095)) (node (lf 48933972287513) (lf 1130507970141470742) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293455) (lf 882780300735184904) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346057) (lf 9371810766343270563868) (lf 7674737351848366751806) (lf 48929945346057)) (node (lf 106115557105825) (lf 109958277021768) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134568226422340206660) (lf 16845832356) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3162431) (lf 936849886958714892) (lf 3162431) (lf 3162431))) (node (node (lf 1564823) (lf 13422362664) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 1026937270387376212) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 138002266783818) (lf 61030076833871) (lf 61030076833871)) (node (lf 3309929) (lf 828753600967917590) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597603) (lf 17046683659) (lf 999887085186564128) (lf 1597603)) (node (lf 130304007577741) (lf 9150611975841031946284) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 1130494775330652172) (lf 6107586627) (lf 6107586627)) (node (lf 208915397443676) (lf 7010438362724686807048) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 3288473613) (lf 1035947767908483096) (lf 891813893100847152) (lf 3288473613)) (node (lf 34638576050203) (lf 900825485704495168) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1130494776270176282) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 5682263784414951669772) (lf 3244315) (lf 3244315))) (node (node (lf 12550643867) (lf 954848890023739420) (lf 999906876395864132) (lf 12550643867)) (node (lf 15235326147) (lf 1035937872572366920) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1103475378334548006) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 828744804740546580) (lf 3227975) (lf 3227975))) (node (node (lf 3422904355) (lf 704552) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745161) (lf 1144039658134208598) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007735) (lf 1130522266477199422) (lf 1007735) (lf 1007735)) (node (lf 3408249) (lf 7453376400973216923670) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 125351036780568) (lf 114361558663248) (lf 11074183301)) (node (lf 4228243495) (lf 900822185156345914) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 137998105378828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902529118) (lf 7231844327605877866504) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 900805692213231644) (lf 972874283515314224) (lf 14161191059)) (node (lf 12685107357) (lf 119859653066816) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 137999716450336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309863) (lf 6272568601973985820684) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875818004) (lf 1026906484061798428) (lf 936859780147445834) (lf 10478164982626875818004)) (node (lf 55531042086981) (lf 1026940568519524428) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 137999850209318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 7674566191972782178324) (lf 3211601) (lf 3211601))) (node (node (lf 1026915284114751620) (lf 837764093791649836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 15301689444) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056439) (lf 1103496271203270726) (lf 2056439) (lf 2056439)) (node (lf 3383707) (lf 6125039693076896153626) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869319544422404) (lf 1116994970222805016) (lf 828755801064947750) (lf 79791760605869319544422404)) (node (lf 417811) (lf 8412670162993851039802) (lf 417811) (lf 417811)) (node (lf 52232775721031) (lf 1130507970007253012) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 747672311913824264) (lf 3383707) (lf 3383707))) (node (node (lf 116558702747794) (lf 9150359765465805717532) (lf 1071965575314260038) (lf 116558702747794)) (node (lf 17114341567) (lf 13422395464) (lf 17114341567) (lf 17114341567)) (node (lf 1576329145188302926) (lf 1130517866417356832) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3211569) (lf 7305631306099873546252) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682637) (lf 102259682132008) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 1144050653250650188) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 1103486374122078256) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473755) (lf 8781541973183208931348) (lf 3473755) (lf 3473755))) (node (node (lf 57727649128457) (lf 900814490588217388) (lf 57727649128457) (lf 57727649128457)) (node (lf 14631395522) (lf 1130485978969063432) (lf 14631395522) (lf 14631395522)) (node (lf 8121147495) (lf 1130525566220091472) (lf 8121147495) (lf 8121147495)) (node (lf 981886979388424203) (lf 7969930273233320935450) (lf 981886979388424203) (lf 981886979388424203))))) (node (node (node (node (lf 155659) (lf 1144030862041055243) (lf 882793494874718240) (lf 155659)) (node (lf 26941055131661) (lf 94565114232876) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1130534357481406472) (lf 1712209) (lf 1712209)) (node (lf 1121531563521802424) (lf 828743704423596040) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10470137988) (lf 139646433067032) (lf 891813892698193962) (lf 10470137988)) (node (lf 12013854871) (lf 139650460008506) (lf 12013854871) (lf 12013854871)) (node (lf 136903762026697) (lf 1130514567211335702) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227925) (lf 891787499989942280) (lf 3227925) (lf 3227925))) (node (node (lf 48930482233353) (lf 109961632350236) (lf 7969903271426765963326) (lf 48930482233353)) (node (lf 869299194305052832) (lf 981894677043822664) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1603340847951945796) (lf 138001863966788) (lf 1603340847951945796) (lf 1603340847951945796)) (node (lf 3309887) (lf 7305766414088694906892) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 116553870311464) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 1144030862041235540) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584176538181550126) (lf 138003206307928) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3457387) (lf 7453250300183650320406) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409359877) (lf 774704900767711256) (lf 91270471811110) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 1144008871808679980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 134702523580428) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 675614717875765256) (lf 2007277) (lf 2007277))) (node (node (lf 5435957257) (lf 15301640216) (lf 7305766433879904206896) (lf 5435957257)) (node (lf 11585104751532957843482) (lf 12885524544) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 138001058578458) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391773) (lf 6272559594774731063308) (lf 3391773) (lf 3391773))) (node (node (lf 120409073885339) (lf 1035913683047989276) (lf 909835983359918150) (lf 120409073885339)) (node (lf 14161633475) (lf 116554004594764) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 138001058676774) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424585) (lf 738675011216424980) (lf 3424585) (lf 3424585))) (node (node (lf 12013838499) (lf 1117012562409111592) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 126458467762266) (lf 114912455614661) (lf 114912455614661)) (node (lf 1007715) (lf 138001460822078) (lf 1007715) (lf 1007715)) (node (lf 3506553) (lf 8781541974282720559126) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 94563100622872) (lf 909835987386449990) (lf 73735)) (node (lf 35737416622121) (lf 109963645616186) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307530437) (lf 1130485979774369812) (lf 119311307530437) (lf 119311307530437)) (node (lf 1148555360443678942) (lf 8191075019440519381000) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013756563) (lf 10469310492) (lf 972881985465417790) (lf 12013756563)) (node (lf 1564735) (lf 125357211287616) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 1103478676466827296) (lf 6241869853) (lf 6241869853)) (node (lf 3522857) (lf 7674521151578461880332) (lf 3522857) (lf 3522857))) (node (node (lf 88521223397517) (lf 9150620974244193681436) (lf 972891875701358672) (lf 88521223397517)) (node (lf 117111478853827) (lf 15301640268) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755017) (lf 138001058709546) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375445) (lf 828753600833699860) (lf 3375445) (lf 3375445))) (node (node (lf 56627600613411) (lf 837764095804915756) (lf 56627600613411) (lf 56627600613411)) (node (lf 50033081294923) (lf 136354877866086) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056419) (lf 134703462809670) (lf 2056419) (lf 2056419)) (node (lf 3539327) (lf 7969714100451206758426) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13422895236) (lf 12885426200) (lf 855785095410728998) (lf 13422895236)) (node (lf 12550824099) (lf 981886979388653626) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 972858891627593748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 936849886690279432) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 8043618171436002656284) (lf 111063023288394) (lf 1237015)) (node (lf 17114325179) (lf 1117002666804346952) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 1130525562998865952) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 101166076755980) (lf 3375413) (lf 3375413))) (node (node (lf 8117288054694580748428) (lf 1035930175722176552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768226848774) (lf 1117009263874195540) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 1103492971191943216) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 828750302432985110) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 94563771973676) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1130494775062216712) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 134704670769240) (lf 7986798679) (lf 7986798679)) (node (lf 102261695397899) (lf 792723705108496416) (lf 102261695397899) (lf 102261695397899))))) (node (node (node (node (lf 548883) (lf 1026940568519524363) (lf 8781541979780278698016) (lf 548883)) (node (lf 1351139264859291660) (lf 981879283881033772) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1513254010252525584) (lf 1103466580496564236) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1007723) (lf 7969660047360073564168) (lf 1007723) (lf 1007723))) (node (node (lf 139275) (lf 116555346771992) (lf 7305766430581369323562) (lf 139275)) (node (lf 1107989974287270038) (lf 9371981919621785370682) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136354006204616) (lf 1130522263792844822) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227927) (lf 909801898499457032) (lf 3227927) (lf 3227927))) (node (node (lf 32437539397651) (lf 1026906483658948636) (lf 7674737355146901635140) (lf 32437539397651)) (node (lf 4765294659) (lf 126457259802696) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 138002266619978) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522881) (lf 7969885229540465754124) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976674545680) (lf 125351037075496) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 57729796874309) (lf 119853881704534) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960209) (lf 138004682702958) (lf 16040960209) (lf 16040960209)) (node (lf 3309935) (lf 7453277321781414592534) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630683653) (lf 1035913683047514136) (lf 101166882258992) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 864793388808405050) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 1103489670241091596) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 7674539163777948139528) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 17046683672) (lf 7969885249331675054128) (lf 1204243)) (node (lf 105015911276699) (lf 1144019866924712000) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 1130512368456482842) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178785) (lf 7231790286609372577804) (lf 3178785) (lf 3178785))) (node (node (lf 981886983818403986) (lf 8412697168098940895260) (lf 936857581124190278) (lf 981886983818403986)) (node (lf 42336097181763) (lf 116555346772044) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726941351) (lf 1103490771497566246) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 7969687075554907602964) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 868392) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 8486529214475047567450) (lf 114912455614601) (lf 114912455614601)) (node (lf 811059) (lf 1103500669115629636) (lf 811059) (lf 811059)) (node (lf 3375485) (lf 909809595080851478) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 1026915279751708696) (lf 936859784173977674) (lf 1122313)) (node (lf 11215908654132681342992) (lf 9371846811632964010042) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510599237781) (lf 90169886597140) (lf 121510599237781) (lf 121510599237781)) (node (lf 3187075) (lf 792723703497883656) (lf 3187075) (lf 3187075))) (node (node (lf 1946361877) (lf 1116978477548240924) (lf 972885284000301124) (lf 1946361877)) (node (lf 1432179870104240174) (lf 139650862661696) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 14832853205) (lf 138001058627616) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 6272586616372495335436) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186389) (lf 9372062967922403770396) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111478853765) (lf 17046683724) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500738601) (lf 1130514568553513002) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490133) (lf 101165002719252) (lf 3490133) (lf 3490133))) (node (node (lf 10847144904496058220550) (lf 864785693569187884) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99739700883462732043010058) (lf 139654620758136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 1103496271471706186) (lf 1859763) (lf 1859763)) (node (lf 85769020735499) (lf 7305703371390492999706) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 221195) (lf 954873077803057176) (lf 936849888703545382) (lf 221195)) (node (lf 20669939732) (lf 1116994970223034426) (lf 20669939732) (lf 20669939732)) (node (lf 1777753) (lf 1130491477466808342) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 7231979435594699227144) (lf 3195149) (lf 3195149))) (node (node (lf 1252047977019793414) (lf 9150422815860589019164) (lf 999917876880851032) (lf 1252047977019793414)) (node (lf 175926223028272) (lf 116561655005256) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 1130534359092019232) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 828753600296828940) (lf 3506485) (lf 3506485))) (node (node (lf 8117414157133615890572) (lf 105558888153128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 126457260597442) (lf 981901274113589332) (lf 126457260597442) (lf 126457260597442)) (node (lf 7315693645) (lf 1130525564072607792) (lf 7315693645) (lf 7315693645)) (node (lf 3391845) (lf 7969714098252183502870) (lf 3391845) (lf 3391845))) (node (node (lf 58827831861283) (lf 1035922479140929580) (lf 58827831861283) (lf 58827831861283)) (node (lf 100344827939109294114947084) (lf 138001058430984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114783975) (lf 134706147213416) (lf 17114783975) (lf 17114783975)) (node (lf 12885426187) (lf 8191102054232423186464) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 7969930276531855818784) (lf 1335429)) (node (lf 95119232770189) (lf 11543593004) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 134701181403148) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 6124994647185017716744) (lf 2056411) (lf 2056411))) (node (node (lf 647215) (lf 136347495612440) (lf 7969903260431649685546) (lf 647215)) (node (lf 16711688377) (lf 900825483691229248) (lf 16711688377) (lf 16711688377)) (node (lf 52233044189259) (lf 1130534358420930582) (lf 52233044189259) (lf 52233044189259)) (node (lf 3408153) (lf 972852293282758664) (lf 3408153) (lf 3408153))) (node (node (lf 10404368996933625331722) (lf 1144000075715411996) (lf 7969930296323065118788) (lf 10404368996933625331722)) (node (lf 6644392003) (lf 8486529204579442917448) (lf 6644392003) (lf 6644392003)) (node (lf 65428391796839) (lf 16443015272) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260741) (lf 909804097522712588) (lf 3260741) (lf 3260741))) (node (node (lf 12953329821) (lf 14227767336) (lf 12953329821) (lf 12953329821)) (node (lf 57729259970569) (lf 868438) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973843152) (lf 1103492972131467326) (lf 15973843152) (lf 15973843152)) (node (lf 3473779) (lf 972878684648833046) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221568645) (lf 5100601368) (lf 999895885306118192) (lf 13221568645)) (node (lf 7449485359) (lf 8486367067296275890234) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1103496267310956556) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975227999) (lf 6272613635771236352008) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5570224147) (lf 126450951569432) (lf 8781560002974881234992) (lf 5570224147)) (node (lf 9224218816401005428890) (lf 9371900858127027437632) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 1130525562596212762) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293473) (lf 7969660049559096819724) (lf 3293473) (lf 3293473))) (node (node (lf 51129505521691) (lf 10469851164) (lf 999907975907491910) (lf 51129505521691)) (node (lf 55530505183301) (lf 7114244172) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 1130517866820010022) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457357) (lf 828750302298767380) (lf 3457357) (lf 3457357))) (node (node (lf 125905692565667) (lf 1144039658134208552) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502109321) (lf 9371981937213971415130) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056437) (lf 1103512763743715396) (lf 2056437) (lf 2056437)) (node (lf 3473789) (lf 8781587010278994346006) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40134926082057) (lf 102259682131992) (lf 999913477492162640) (lf 40134926082057)) (node (lf 12886352044) (lf 1026922976333365306) (lf 12886352044) (lf 12886352044)) (node (lf 9003002018649834406036) (lf 1103478675661520916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 999889286357303304) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 7822194192156302082076) (lf 936857586492899398) (lf 117108525670547)) (node (lf 12953575611) (lf 1144019866924957760) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 1130511269347491872) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 7969687071156861091852) (lf 3440941) (lf 3440941))) (node (node (lf 88521223348365) (lf 11543085096) (lf 88521223348365) (lf 88521223348365)) (node (lf 954873085387358340) (lf 1144039658134208588) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757233557544) (lf 134701583761450) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3178841) (lf 7674728321559367811092) (lf 3178841) (lf 3178841))) (node (node (lf 15436406946) (lf 7822320301741961707564) (lf 15436406946) (lf 15436406946)) (node (lf 14631395522) (lf 1144040757645885542) (lf 14631395522) (lf 14631395522)) (node (lf 2007269) (lf 134703731245130) (lf 2007269) (lf 2007269)) (node (lf 94565113888779) (lf 7453340374375221149722) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 42333143965709) (lf 1117002666804314136) (lf 1071957877524906022) (lf 42333143965709)) (node (lf 12416606359) (lf 8486484160886587736122) (lf 12416606359) (lf 12416606359)) (node (lf 66526426882121) (lf 1103478675795738646) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 7453367386077380771848) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 105563585773596) (lf 7305793463174249873470) (lf 13745439023113)) (node (lf 106115691389089) (lf 9150539933640156676168) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 138000119136298) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 7453250294686092181516) (lf 3440955) (lf 3440955))) (node (node (lf 1826977) (lf 1144019866924613672) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 14227947604) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 138001461477438) (lf 1941677) (lf 1941677)) (node (lf 3539301) (lf 909817294749253654) (lf 3539301) (lf 3539301))) (node (node (lf 90068884532267569981440010) (lf 116559775957036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 1130512367248523272) (lf 6376005711) (lf 6376005711)) (node (lf 66528440295513) (lf 7453115184498247565320) (lf 66528440295513) (lf 66528440295513)) (node (lf 119852807847947) (lf 909828290536620064) (lf 119852807847947) (lf 119852807847947)))))) (node (node (node (node (node (lf 286725) (lf 14227767307) (lf 7305793446681575456800) (lf 286725)) (node (lf 102266125508770) (lf 9371900847131911159852) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 1130525561388253192) (lf 6375989319) (lf 6375989319)) (node (lf 136905708437720) (lf 6124985639985762959368) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 81000834017446539126980612) (lf 126450682920984) (lf 7969930279830390702118) (lf 81000834017446539126980612)) (node (lf 16577405079) (lf 126456320278586) (lf 16577405079) (lf 16577405079)) (node (lf 66526426865689) (lf 1103489670912180246) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 7674737322161552801800) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 900805692481929244) (lf 891817186803892286) (lf 18143619751945)) (node (lf 106115288670369) (lf 119860189937736) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603340847951945826) (lf 134702926430270) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3211583) (lf 972878683977744396) (lf 3211583) (lf 3211583))) (node (node (lf 1826967) (lf 1026930672914726952) (lf 1826967) (lf 1826967)) (node (lf 48933703852103) (lf 9150611997831264501844) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324271) (lf 138002669437008) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359083) (lf 7674593214670058078230) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106663500726404) (lf 125351439925259) (lf 792724804888559654) (lf 106663500726404)) (node (lf 103915460010125) (lf 9371972904725949218860) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 1103475376589717516) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 7305586267904576503816) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 119853881704472) (lf 909828291610361904) (lf 5435957261)) (node (lf 32439015923739) (lf 9371846814931498893376) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 1130496975293464602) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277083) (lf 5903624713299868942348) (lf 3277083) (lf 3277083))) (node (node (lf 14698127515) (lf 9150539909450900865052) (lf 7674755370644922777670) (lf 14698127515)) (node (lf 13624729795) (lf 9150620998433449492552) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1130496976098770982) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 7674521155976508391444) (lf 3260743) (lf 3260743))) (node (node (lf 6644129827) (lf 136347495612456) (lf 6644129827) (lf 6644129827)) (node (lf 99135754527523827993837576) (lf 136347495776342) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 974947) (lf 1103503967247908926) (lf 974947) (lf 974947)) (node (lf 3424633) (lf 7674737329858134196246) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 126450682626072) (lf 12349374568) (lf 13221666949)) (node (lf 7449468967) (lf 7822320309438543102010) (lf 7449468967) (lf 7449468967)) (node (lf 12544200348022960848916) (lf 1103512759985618956) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14093884496544902529086) (lf 7305631303900850290696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 85767007567900) (lf 8781623053369664536624) (lf 10403111059)) (node (lf 12953559213) (lf 8412697187890150195264) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1130494776672829472) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 7231799293808627335180) (lf 3326247) (lf 3326247))) (node (node (lf 10478164982626875817996) (lf 9150611967044938924060) (lf 8781587038866296668234) (lf 10478164982626875817996)) (node (lf 55531042021381) (lf 1035947767908483148) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 1103512761730449446) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 7969714097152671875092) (lf 3244369) (lf 3244369))) (node (node (lf 125355399856260) (lf 8043618180232095678508) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211819656) (lf 136354743648356) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023651) (lf 1130517868967493702) (lf 2023651) (lf 2023651)) (node (lf 3408255) (lf 828750302701420570) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79791760605869320014209030) (lf 1144016568389681176) (lf 828759099599880230) (lf 79791760605869320014209030)) (node (lf 1532083) (lf 954865382698156090) (lf 1532083) (lf 1532083)) (node (lf 52232775720983) (lf 1103489670777962516) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 8781397851398063046664) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 7379535384781250838556) (lf 936859785516154954) (lf 116558232961156)) (node (lf 17114341567) (lf 1026930672914759752) (lf 17114341567) (lf 17114341567)) (node (lf 17114587355) (lf 1103500666699710496) (lf 17114587355) (lf 17114587355)) (node (lf 3244337) (lf 7453205258689818394636) (lf 3244337) (lf 3244337))) (node (node (lf 103914386137229) (lf 102260353220648) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 14227783764) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 1130507971886301232) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490139) (lf 7674755343157132083220) (lf 3490139) (lf 3490139))) (node (node (lf 1333122667527872550) (lf 9150485875051465343020) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 44535388921925) (lf 1130488177992351752) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 138002668781648) (lf 8121147479) (lf 8121147479)) (node (lf 12482723847) (lf 936833391868379162) (lf 12482723847) (lf 12482723847))))) (node (node (node (node (lf 286731) (lf 704523) (lf 7453376406470775062560) (lf 286731)) (node (lf 59926672416811) (lf 119858310889516) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388905489) (lf 1103463281961631756) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905573990584) (lf 7010429355525432049672) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 11543879812) (lf 14227767320) (lf 936849888971980842) (lf 11543879812)) (node (lf 12819161239) (lf 1026922976736215098) (lf 12819161239) (lf 12819161239)) (node (lf 136354006204616) (lf 1103496267982045206) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277077) (lf 8781541966586139164680) (lf 3277077) (lf 3277077))) (node (node (lf 10330573015638421454856) (lf 8412616103305648078876) (lf 7969930293024530235454) (lf 10330573015638421454856)) (node (lf 869299194036617376) (lf 9150566955237920948296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 125909316706469) (lf 134703463301190) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 7453340366678639755276) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 5771984936) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964745) (lf 14630469718) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361574202983892762670) (lf 138003608961118) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3506539) (lf 7674611229068567592982) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630585349) (lf 85767007469592) (lf 101166479605802) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 9372062976718496792620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 138001058463756) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 5903651732698609958920) (lf 2007261) (lf 2007261))) (node (node (lf 3288604689) (lf 15435874328) (lf 7674728336952530599984) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 1035933474257207360) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350227) (lf 1130507970409906202) (lf 122610379350227) (lf 122610379350227)) (node (lf 3440925) (lf 6493920523659648335884) (lf 3440925) (lf 3440925))) (node (node (lf 12550627475) (lf 85769021210652) (lf 8781560015069509140550) (lf 12550627475)) (node (lf 15235375299) (lf 14227767372) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1130507971215212582) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457353) (lf 6125012668180596998164) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 1144034160575987752) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 14630600794) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007699) (lf 1130534361105285182) (lf 1007699) (lf 1007699)) (node (lf 3539321) (lf 7674755344256643710998) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 954857684640038936) (lf 972886382169751622) (lf 188423)) (node (lf 35737416605737) (lf 8412616119798322495546) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 1130488178797658132) (lf 119311307530389) (lf 119311307530389)) (node (lf 1148555360443678910) (lf 720650714149552136) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14161240211) (lf 1026906483658653724) (lf 999903583229689918) (lf 14161240211)) (node (lf 35738356244527) (lf 126456722931776) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820749) (lf 1130500274231050272) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 7969669056758351577100) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638235) (lf 9371981903129110954012) (lf 8781623070961850581072) (lf 103914654638235)) (node (lf 125907571876035) (lf 15435874380) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500754985) (lf 1130507971483648042) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391829) (lf 855785094202769428) (lf 3391829) (lf 3391829))) (node (node (lf 56628003282983) (lf 8043645201829859950636) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979623499) (lf 139653412798566) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 138001997692998) (lf 2056403) (lf 2056403)) (node (lf 196619) (lf 720660609754202138) (lf 196619) (lf 196619)))) (node (node (node (lf 13422895236) (lf 1026926274868150296) (lf 882806693175001126) (lf 13422895236)) (node (lf 12550824083) (lf 12482953274) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1130525562193559572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 972878683709308936) (lf 3293449) (lf 3293449))) (node (node (lf 47830433718291) (lf 102265050841116) (lf 1071967774337515594) (lf 47830433718291)) (node (lf 2089151) (lf 1144024264971223112) (lf 2089151) (lf 2089151)) (node (lf 7181475939) (lf 134700912672800) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 909817294078165004) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615939732) (lf 102261695397928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768159698950) (lf 119860995244116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742821) (lf 1130514568956166192) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 7231844335302459260950) (lf 3514795) (lf 3514795))) (node (node (lf 58827026571307) (lf 981879282807177260) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928820162629) (lf 1130496974085505032) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114800375) (lf 134705073422430) (lf 17114800375) (lf 17114800375)) (node (lf 1144016568389681163) (lf 90170691747872) (lf 1144016568389681163) (lf 1144016568389681163))))) (node (node (node (node (lf 548899) (lf 119853881704455) (lf 7674755349754201849888) (lf 548899)) (node (lf 1351139265060642828) (lf 9150566939844758159404) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1513254010252492816) (lf 1130488178260787212) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007707) (lf 666607518621007880) (lf 1007707) (lf 1007707))) (node (node (lf 385041) (lf 704536) (lf 7453376411968333201450) (lf 385041)) (node (lf 1107986675349635222) (lf 1116994970223198266) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16644776136) (lf 1130525562327777302) (lf 16644776136) (lf 16644776136)) (node (lf 3277079) (lf 7969930263337716285448) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 1035913683047907356) (lf 891820485338775620) (lf 50031738724379)) (node (lf 5033730115) (lf 13422641224) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 134704671260760) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 8781541968785162420236) (lf 3547567) (lf 3547567))) (node (node (lf 1297054836503805968) (lf 126450682921000) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 44535120437257) (lf 1144034160575987798) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960177) (lf 1103489673596534846) (lf 16040960177) (lf 16040960177)) (node (lf 3342703) (lf 7674638250666331865110) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9463472261) (lf 85769020735512) (lf 891809494249029680) (lf 9463472261)) (node (lf 3288719403) (lf 8043645209526441345082) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1130512367516958732) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 693629116385280008) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 1035953265466703896) (lf 8781541988576371720240) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 954868679890862144) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 1130514567479771162) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 7305577262904345001996) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 9150566931048665137180) (lf 8781587036667273412678) (lf 1286173)) (node (lf 46734143692867) (lf 1117009263874179148) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143297191) (lf 1130512369261789222) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 738678309751357460) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 16643981352) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125705) (lf 1026940568922259546) (lf 119310502125705) (lf 119310502125705)) (node (lf 679987) (lf 1103503967650562116) (lf 679987) (lf 679987)) (node (lf 3391869) (lf 8781559988681230073878) (lf 3391869) (lf 3391869)))) (node (node (node (lf 22541666230281) (lf 94565113888792) (lf 972888581193007178) (lf 22541666230281)) (node (lf 11215908654132681310224) (lf 954865381221695546) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307415701) (lf 137999716352020) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 101166076723208) (lf 3195139) (lf 3195139))) (node (node (lf 5704458261) (lf 6862963500321660567580) (lf 999906881764573252) (lf 5704458261)) (node (lf 11732696719620923932718) (lf 1026926275271098432) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 14832853149) (lf 1103486373048336416) (lf 14832853149) (lf 14832853149)) (node (lf 3326251) (lf 828747003226963980) (lf 3326251) (lf 3326251))) (node (node (lf 121506572230805) (lf 837764092583575592) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907571875973) (lf 1035953265466703948) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139051561) (lf 1130517867088445482) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539285) (lf 1071957876316946452) (lf 3539285) (lf 3539285))) (node (node (lf 10847144907794660253702) (lf 9150449846254446313516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291179273090748661770) (lf 1117018059967381604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 1130517869235929162) (lf 1728691) (lf 1728691)) (node (lf 327691) (lf 7453277323980437848090) (lf 327691) (lf 327691)))) (node (node (node (lf 352267) (lf 13422362648) (lf 972878685722574886) (lf 352267)) (node (lf 2523156) (lf 1144016568389910586) (lf 2523156) (lf 2523156)) (node (lf 48934106603593) (lf 137999716368406) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 7305766411889671651336) (lf 3244301) (lf 3244301))) (node (node (lf 1252047976952643590) (lf 7379562406379015110684) (lf 118759604682840) (lf 1252047976952643590)) (node (lf 175926223028256) (lf 8412670170690432434248) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 134701315817510) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 7453232280287582666764) (lf 3522869) (lf 3522869))) (node (node (lf 1319067) (lf 12885426216) (lf 1319067) (lf 1319067)) (node (lf 126457260597442) (lf 9371927890719907987540) (lf 126457260597442) (lf 126457260597442)) (node (lf 7315693613) (lf 134701986414640) (lf 7315693613) (lf 7315693613)) (node (lf 3424613) (lf 720658410730946582) (lf 3424613) (lf 3424613))) (node (node (lf 90067113590792198824411146) (lf 94565114150956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 1130507969201946632) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2089207) (lf 138004682096744) (lf 2089207) (lf 2089207)) (node (lf 1144019866924613643) (lf 747685506053357600) (lf 1144019866924613643) (lf 1144019866924613643))))) (node (node (node (node (lf 1597573) (lf 868363) (lf 936836690403262496) (lf 1597573)) (node (lf 130303739125901) (lf 136350985551916) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 90169349726220) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 6272568599774962565128) (lf 2056379) (lf 2056379))) (node (node (lf 9961593105863934033926) (lf 139646433148952) (lf 909820590197129258) (lf 9961593105863934033926)) (node (lf 16644571321) (lf 109964048269376) (lf 16644571321) (lf 16644571321)) (node (lf 51133398212635) (lf 1130491477735243802) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490073) (lf 999873891047030792) (lf 3490073) (lf 3490073))) (node (node (lf 10404369013426366930954) (lf 116558702215196) (lf 8191291225207982391364) (lf 10404369013426366930954)) (node (lf 13356277955) (lf 1026930673317609544) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 16845668456) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342661) (lf 8781559983183671934988) (lf 3342661) (lf 3342661))) (node (node (lf 12886220956) (lf 1026937269984591912) (lf 12886220956) (lf 12886220956)) (node (lf 57730333810761) (lf 16643981398) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973843120) (lf 1130514569895690302) (lf 15973843120) (lf 15973843120)) (node (lf 3539315) (lf 999900282413105174) (lf 3539315) (lf 3539315)))) (node (node (node (lf 10000375941) (lf 116553870016536) (lf 96768029950000) (lf 10000375941)) (node (lf 3154468903) (lf 864793390150582330) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 1103503963892465676) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826975227967) (lf 6493974564656153624584) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10134659219) (lf 1144040757645852696) (lf 7969930285327948841008) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 12885606464) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 137999044902938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 8191020978444014092300) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 136349911810076) (lf 8781650087062056714310) (lf 15944730714125)) (node (lf 42336097181701) (lf 136347495612492) (lf 42336097181701) (lf 42336097181701)) (node (lf 1071983720075411622) (lf 1103500667102363686) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490125) (lf 7231844334202947633172) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565637) (lf 136347495776296) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013001) (lf 1117012562409242714) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007267) (lf 1130534361507938372) (lf 2007267) (lf 2007267)) (node (lf 3506557) (lf 972859989864153110) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79790579942186610048679940) (lf 12482723864) (lf 118758262505560) (lf 79790579942186610048679940)) (node (lf 1466419) (lf 102261695545402) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 134702523645972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 90169081135112) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 8043555121041219354652) (lf 972886383511928902) (lf 117108525670533)) (node (lf 12953575611) (lf 954873077803089992) (lf 12953575611) (lf 12953575611)) (node (lf 52232909938767) (lf 1130512368859136032) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457325) (lf 738678309214486540) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638229) (lf 1026915279751708712) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026930679425286276) (lf 126450951569484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930564976683) (lf 138000118644778) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359067) (lf 882786897804951572) (lf 3359067) (lf 3359067))) (node (node (lf 26940786663433) (lf 109962706092076) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663170) (lf 1144050653250650218) (lf 1663170) (lf 1663170)) (node (lf 2007253) (lf 138002266128458) (lf 2007253) (lf 2007253)) (node (lf 102259682131979) (lf 7674728324857902694426) (lf 102259682131979) (lf 102259682131979)))) (node (node (node (lf 42333143932933) (lf 116553870311448) (lf 7453376409769309945894) (lf 42333143932933)) (node (lf 12819308711) (lf 981886980462428218) (lf 12819308711) (lf 12819308711)) (node (lf 48934106505241) (lf 1130500273559961622) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211535) (lf 7674728314962298044424) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 8486367050803601473564) (lf 7674728344649111994430) (lf 48929945346069)) (node (lf 106115691323553) (lf 981894675970048072) (lf 106115691323553) (lf 106115691323553)) (node (lf 1035953273856082082) (lf 134701986906160) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473723) (lf 8191120057635816423436) (lf 3473723) (lf 3473723))) (node (node (lf 1269911) (lf 109956263641128) (lf 1269911) (lf 1269911)) (node (lf 44535120453701) (lf 136353669906516) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 134703329247300) (lf 15906676909) (lf 15906676909)) (node (lf 3408231) (lf 936838892513525782) (lf 3408231) (lf 3408231))) (node (node (lf 102815948431523) (lf 8412670155297269645356) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 1130514566271811592) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264484952) (lf 7674476113383164837896) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 622603) (lf 972878685319921696) (lf 622603) (lf 622603)))))) (node (node (node (node (node (lf 548869) (lf 1026937269984591883) (lf 7453367399271520305184) (lf 548869)) (node (lf 12483649698) (lf 981879282807259180) (lf 12483649698) (lf 12483649698)) (node (lf 7449731143) (lf 134699302060040) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437688) (lf 6272559592575707807752) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 95118293049477) (lf 7114162200) (lf 936839988938145830) (lf 95118293049477)) (node (lf 12819259559) (lf 12483117114) (lf 12819259559) (lf 12819259559)) (node (lf 66526426767385) (lf 1130511268676403222) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178773) (lf 7969885227341442498568) (lf 3178773) (lf 3178773))) (node (node (lf 48930482233365) (lf 7822320292945868685340) (lf 8781541996272953114686) (lf 48930482233365)) (node (lf 869299194305118384) (lf 8412697192288196706376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1603338648727339076) (lf 138001461313598) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 999900281742016524) (lf 3244351) (lf 3244351))) (node (node (lf 1827007) (lf 1035937872303685672) (lf 1827007) (lf 1827007)) (node (lf 57729796874311) (lf 9371972926716181774420) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 134704671424600) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391851) (lf 7969741119849947774998) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1089541) (lf 1144039658134208523) (lf 101166211170342) (lf 1089541)) (node (lf 130303739076749) (lf 1035922479409578028) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1130496974353940492) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 7674521149379438624776) (lf 2056413) (lf 2056413))) (node (node (lf 2214731785) (lf 1117012562409111576) (lf 972878686393663536) (lf 2214731785)) (node (lf 11585104751532957909034) (lf 954868679756578880) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 1103478676064174106) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293467) (lf 738671712144621580) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 9371900838335818137628) (lf 7969903275824812474438) (lf 102814874558611)) (node (lf 14161600707) (lf 1117002666804592712) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1130500274633703462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 7969669061156398088212) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 139646433148968) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877768) (lf 139646433312854) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 974931) (lf 1130525565012131902) (lf 974931) (lf 974931)) (node (lf 3449251) (lf 7969885235038023893014) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 136347495235608) (lf 130854233079918) (lf 13221798021)) (node (lf 7449600047) (lf 900822185827434554) (lf 7449600047) (lf 7449600047)) (node (lf 12544200349672429617172) (lf 1130534357749841932) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14093884496544902398014) (lf 7674566185375712411656) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013723795) (lf 954848888546983964) (lf 882809992917844030) (lf 12013723795)) (node (lf 12953559197) (lf 981890278997311552) (lf 12953559197) (lf 12953559197)) (node (lf 6241869909) (lf 1103475377931894816) (lf 6241869909) (lf 6241869909)) (node (lf 3408169) (lf 7305586270103599759372) (lf 3408169) (lf 3408169))) (node (node (lf 10478164980977407000588) (lf 9371972895929856196636) (lf 8191327257303536304202) (lf 10478164980977407000588)) (node (lf 97926090784102505085681668) (lf 119853881704524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 1130534359494672422) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260753) (lf 720657311219318804) (lf 3260753) (lf 3260753))) (node (node (lf 125355869642884) (lf 102266124582956) (lf 125355869642884) (lf 125355869642884)) (node (lf 972891882211803272) (lf 139653278580836) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023635) (lf 1103500669249847366) (lf 2023635) (lf 2023635)) (node (lf 3441023) (lf 7305631313796454940698) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122436) (lf 105558217064472) (lf 7674638259462424887334) (lf 1122436)) (node (lf 1466531) (lf 9150539925943575281722) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 1130514567077117972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 828759097586614280) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 837755297698627612) (lf 972888582535184458) (lf 954848892909928580)) (node (lf 1564859) (lf 1035937872303718472) (lf 1564859) (lf 1564859)) (node (lf 17047478490) (lf 1130522264463933472) (lf 17047478490) (lf 17047478490)) (node (lf 3260721) (lf 7969714092754625363980) (lf 3260721) (lf 3260721))) (node (node (lf 121506572181645) (lf 12482723880) (lf 121506572181645) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 1035944469373567060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288167125515646877738) (lf 1103489672657010736) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539291) (lf 7969903248337021779988) (lf 3539291) (lf 3539291))) (node (node (lf 1333122667058085896) (lf 9371846803936382615596) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 44535388921869) (lf 1130491476527284232) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 1103503968992739416) (lf 8523800679) (lf 8523800679)) (node (lf 12482723851) (lf 972862188887408666) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 548875) (lf 139646433148939) (lf 7674737335355692335136) (lf 548875)) (node (lf 1351106279510458380) (lf 8412697176895033917484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396576851988690042896) (lf 1130484879725854732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056315) (lf 7305577260705321746440) (lf 2056315) (lf 2056315))) (node (node (lf 11544002701) (lf 1026937269984591896) (lf 972878685991010346) (lf 11544002701)) (node (lf 855785096216887446) (lf 1035930175990972474) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564360392) (lf 1130517865746268182) (lf 14564360392) (lf 14564360392)) (node (lf 3162391) (lf 7674755336560062316552) (lf 3162391) (lf 3162391))) (node (node (lf 10330573015638421438472) (lf 9371846795140289593372) (lf 972881980096708670) (lf 10330573015638421438472)) (node (lf 869298094524989600) (lf 9371927884122838220872) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099008066820260036) (lf 138001998184518) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408193) (lf 7453367388276404027404) (lf 3408193) (lf 3408193))) (node (node (lf 35736342732817) (lf 119852807847976) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729259986953) (lf 1026940568519524438) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718439) (lf 16443179112) (lf 17114718439) (lf 17114718439)) (node (lf 3244399) (lf 7969759134248457289750) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409392645) (lf 10469212184) (lf 972870989006962730) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 7379562422871689527354) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 1103486371706159116) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 738675010411118600) (lf 2007229) (lf 2007229))) (node (node (lf 5436088337) (lf 868376) (lf 7453376415266868084784) (lf 5436088337)) (node (lf 103916399648923) (lf 105560230428736) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350171) (lf 1103489671180615706) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 828743704692031500) (lf 3490077) (lf 3490077))) (node (node (lf 14698373275) (lf 1116978477548617756) (lf 7969930297422576746566) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 1026937269984591948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 1103489671985922086) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490121) (lf 828747003763834900) (lf 3490121) (lf 3490121))) (node (node (lf 11476983971) (lf 15301640232) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 136354072559706) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007667) (lf 1130514570298343492) (lf 1007667) (lf 1007667)) (node (lf 3187075) (lf 7969903249436533407766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 981879282806915096) (lf 108862657855558) (lf 319495)) (node (lf 91880723694654925561987088) (lf 900822187169611834) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 720657312494387220) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555360443547838) (lf 747687707224096776) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7748434236364146507923) (lf 1035913683047612444) (lf 909834889216999492) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 12885770304) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 134702523744288) (lf 6241820701) (lf 6241820701)) (node (lf 3244331) (lf 738675010679554060) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682651) (lf 1116978477548781596) (lf 999913473465630800) (lf 121506840682651)) (node (lf 125908377182403) (lf 868428) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273269289) (lf 1130511270018580522) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424597) (lf 972878684514615316) (lf 3424597) (lf 3424597))) (node (node (lf 10846892702916925472774) (lf 8412580083304722071596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 58829979639883) (lf 16643981418) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 1103512763877933126) (lf 2056371) (lf 2056371)) (node (lf 10469212171) (lf 828753601236353050) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1638537) (lf 105560230330392) (lf 891813892429758502) (lf 1638537)) (node (lf 2523186) (lf 1026922976333447226) (lf 2523186) (lf 2523186)) (node (lf 103367511405016791359471638) (lf 1130534358286712852) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326217) (lf 999900281473581064) (lf 3326217) (lf 3326217))) (node (node (lf 1252013892092182534) (lf 8412553052910864777244) (lf 972891881070067792) (lf 1252013892092182534)) (node (lf 1581121) (lf 954873077937373256) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 137999447556128) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 972867688861466636) (lf 3424565) (lf 3424565))) (node (node (lf 8117414157133615939724) (lf 1116994970222805032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007083520195) (lf 8412697198885266473044) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315742797) (lf 1103500667773452336) (lf 7315742797) (lf 7315742797)) (node (lf 3228003) (lf 7453205264187376533526) (lf 3228003) (lf 3228003))) (node (node (lf 58827831877675) (lf 11543347244) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1130500272620437512) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 138003608305758) (lf 16712130791) (lf 16712130791)) (node (lf 105558888153099) (lf 6494001599448057430048) (lf 105558888153099) (lf 105558888153099))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144034160575987723) (lf 7969903254934091546656) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 125355869110316) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712328) (lf 1103469879031496716) (lf 1712328) (lf 1712328)) (node (lf 1007675) (lf 5682272789415183171592) (lf 1007675) (lf 1007675))) (node (node (lf 647185) (lf 125351037157400) (lf 7969885246033140170794) (lf 647185)) (node (lf 1107989974287171734) (lf 1144016568390074426) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136354006204616) (lf 134700241584150) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293463) (lf 8191291192222633558024) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 85769021128732) (lf 7674755369545411149892) (lf 50031738707987)) (node (lf 5033746499) (lf 136352864600136) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820014244) (lf 134705073913950) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195205) (lf 7969903243938975268876) (lf 3195205) (lf 3195205))) (node (node (lf 1297071879269613584) (lf 136347495530536) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 57730333745221) (lf 15301640278) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040730801) (lf 1130511271360757822) (lf 16040730801) (lf 16040730801)) (node (lf 3482023) (lf 7969786155846221561878) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 102258474024984) (lf 909823892758544432) (lf 10000343173)) (node (lf 3288719399) (lf 105565599039546) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076869) (lf 1103492968776024076) (lf 51133264076869) (lf 51133264076869)) (node (lf 1126034063100707004) (lf 738678308946051080) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1812111379) (lf 125351439925272) (lf 7674755358550294872112) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 116561118134336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 1130517866014703642) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 7453151215494289850380) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 125354795368476) (lf 972886378143219782) (lf 18143888236565)) (node (lf 55531042021443) (lf 1144030862041055308) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 1103492970520854566) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 6125039689778361270292) (lf 3391821) (lf 3391821))) (node (node (lf 15235113123) (lf 17046683688) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013061) (lf 9150612001129799385178) (lf 119311039013061) (lf 119311039013061)) (node (lf 13651140118577370775602) (lf 1130525565414785092) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3416479) (lf 7969930271034297679894) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852274697) (lf 1116987273641295896) (lf 999910178957279306) (lf 40133852274697)) (node (lf 11215908654132547092496) (lf 981886979388571706) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510330671253) (lf 1130494775867523092) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 855774098281185288) (lf 3252619) (lf 3252619))) (node (node (lf 5704491029) (lf 7379472334386467536924) (lf 1071964475802632260) (lf 5704491029)) (node (lf 1432213955031851054) (lf 9371972915721065496640) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 14832803997) (lf 1130507970812559392) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 7305604284502109274124) (lf 3375405) (lf 3375405))) (node (node (lf 103914386186381) (lf 94563100622888) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377182341) (lf 125351439925324) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500509225) (lf 1130522265135022122) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359063) (lf 855765300040679444) (lf 3359063) (lf 3359063))) (node (node (lf 10847144907794593103878) (lf 9371810775139363586092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 1144039658134257764) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 1130522267282505802) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 11543085067) (lf 972878684917268506) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 614411) (lf 1026930672914726936) (lf 999900283486847014) (lf 614411)) (node (lf 12819308723) (lf 119859250413626) (lf 12819308723) (lf 12819308723)) (node (lf 66526426882133) (lf 1130494776001740822) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 855758702970912776) (lf 3260685) (lf 3260685))) (node (node (lf 1237139) (lf 864776896133988380) (lf 1071975470918910040) (lf 1237139)) (node (lf 175926222913568) (lf 8486457146985404858440) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 137999850700838) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 7010528436916257636364) (lf 3359035) (lf 3359035))) (node (node (lf 1319063) (lf 1026926274868150312) (lf 1319063) (lf 1319063)) (node (lf 15436677319) (lf 125358553464916) (lf 15436677319) (lf 15436677319)) (node (lf 7315497005) (lf 138000521297968) (lf 7315497005) (lf 7315497005)) (node (lf 3457381) (lf 747687708163620886) (lf 3457381) (lf 3457381))) (node (node (lf 90068884478223274941366282) (lf 1116987273641558060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1103489669972656136) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 5460866824533992112136) (lf 2023655) (lf 2023655)) (node (lf 954873077803057159) (lf 792721502327144480) (lf 954873077803057159) (lf 954873077803057159))))) (node (node (node (node (lf 1335443) (lf 16643981323) (lf 972865487422292000) (lf 1335443)) (node (lf 103915728511141) (lf 139649520484396) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933395) (lf 137999716286476) (lf 5704933395) (lf 5704933395)) (node (lf 1007725) (lf 6493929528659879837704) (lf 1007725) (lf 1007725))) (node (node (lf 1140957193) (lf 14630469656) (lf 7969930282029413957674) (lf 1140957193)) (node (lf 1531963) (lf 8412616123096857378880) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 134701181517850) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 1071931485487693832) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426299748362) (lf 8412670146501176623132) (lf 936856481612562500) (lf 10404369013426299748362)) (node (lf 13624713411) (lf 9150611991234194735176) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 134706147655790) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 738672812193136660) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 1035944469373550632) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 17046683734) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973613744) (lf 1130517868430622782) (lf 15973613744) (lf 15973613744)) (node (lf 3252619) (lf 7453367393773962166294) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 119852807553048) (lf 108864000524358) (lf 11074117765)) (node (lf 4228243499) (lf 9150449853951027707962) (lf 4228243499) (lf 4228243499)) (node (lf 12544200349672429731908) (lf 1130525561656688652) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69826975096895) (lf 828750301493461000) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10403094675) (lf 136347495776280) (lf 936845486496284720) (lf 10403094675)) (node (lf 12953559227) (lf 1026926274868330560) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029609626) (lf 1130534358689366042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227943) (lf 666609717644263436) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 139648446742556) (lf 7969930299621600002122) (lf 18143888187405)) (node (lf 55531042054213) (lf 139646433149004) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 1130525563401519142) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539277) (lf 7305631310497920057364) (lf 3539277) (lf 3539277))) (node (node (lf 94569074278532) (lf 7084387488397454164012) (lf 94569074278532) (lf 94569074278532)) (node (lf 972891882211819716) (lf 1144034160576118874) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007251) (lf 1103492972668338246) (lf 2007251) (lf 2007251)) (node (lf 3539325) (lf 8781623039076013375510) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760533807327459983364) (lf 1026922976333217816) (lf 1071975469576732760) (lf 79791760533807327459983364)) (node (lf 483379) (lf 1116994970222952506) (lf 483379) (lf 483379)) (node (lf 9003002017000365523092) (lf 138001058529300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 828753600028393480) (lf 3449251) (lf 3449251))) (node (node (lf 85771907383428) (lf 8486276978811053899804) (lf 999907981276201030) (lf 85771907383428)) (node (lf 140200686117051) (lf 109956934762568) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364451415) (lf 1103492970118201376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 6125039685380314759180) (lf 3522861) (lf 3522861))) (node (node (lf 121506840682645) (lf 1116987273641295912) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 136347495776332) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 7453376399873705295892) (lf 3391835) (lf 3391835))) (node (node (lf 57727649128487) (lf 8412616112101741101100) (lf 57727649128487) (lf 57727649128487)) (node (lf 1786059) (lf 1130480481410842632) (lf 1786059) (lf 1786059)) (node (lf 2023543) (lf 1103512764146368586) (lf 2023543) (lf 2023543)) (node (lf 954865381221548043) (lf 882790196339834906) (lf 954865381221548043) (lf 954865381221548043)))) (node (node (node (lf 42334217805837) (lf 5771984920) (lf 7674737338654227218470) (lf 42334217805837)) (node (lf 12819308695) (lf 9150566947541339553850) (lf 12819308695) (lf 12819308695)) (node (lf 66526426882073) (lf 134702523662358) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 7969876220142187741192) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 864776897476165660) (lf 882809987549134910) (lf 18143619768329)) (node (lf 106115557171377) (lf 13422477384) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 138000521789488) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7453277316283856453644) (lf 3506491) (lf 3506491))) (node (node (lf 1564827) (lf 954873077803057192) (lf 1564827) (lf 1564827)) (node (lf 48933166964805) (lf 139652204838996) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 138001998348358) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 972867689532555286) (lf 3424615) (lf 3424615))) (node (node (lf 102266125508770) (lf 8486457131592242069548) (lf 102266125508770) (lf 102266125508770)) (node (lf 5302214727) (lf 1130517864806744072) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 5682263782215928414216) (lf 206716307161192) (lf 206716307161192)) (node (lf 125351037075467) (lf 999900283084193824) (lf 125351037075467) (lf 125351037075467)))))))
set_option maxRecDepth 524288 in
private def p33987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6e0f18d42a50f10142009286a50b097c942529183ee02746c986cc983f4a4460f52998c36354c8d08d50a52f068429181d6a52b1e7c35f529383ba2fa2948c20b19f54a3e35b928d8f3e19a2945c61b17fa46845fd5289809a03ba943cd39234234d2927c04d013a493c07a528584de463c15446f78f861bda941c0ad01522f9a940c26f24ff474c2ff527d8c4a167293dc465172549e609a811a80d300dc03452779a72148c6e052758f6219ca8ffd1ff04a1478e30d8ca3196a148c8d08cb2a2d716dc311916b0f31191e8f186468cc7198c3e086eea4e700fc04452718f621b32937c3b300d1493692686bea4db013c92e526b813a020c934c67b0f5e19c232ec6290c4e00d401b81708cb71ca404e865d0d09194e35e86c30ca6196c3328727247d499e33f809c8caf027433d867f0ca6195c3328723247f48fc0305265813a0da433f92638f3e1c8a930c6c30ed61c9a92fc19f040d49760d081d0a4b7186c1ef5259862e11a41b652498c36100c2038d6d234235a2912c55f062e12841ec4c5fa342372262acc55244a482c13e8c5f1a9548b634980ee9ac310240bd8d5898bf281c13e80751ac205e4146818702fe3204669922d249203e4033803718bd495e65991a11969495602e800301dd358613e8d60a42f00dc0334c5584fa31545038187030605fc0bc9216a4a7493c04e5251a48e0272925c79f0d25485e90c8d61242e492a916c23b1902334c655804d017202b4077922d249f1a4c926c79f0cfd492e91e8c8124932fcc026823b0152334c655922d01fe02e4923c681232603ba922cbf303c63642921c09d0d06094c920c65b0dd148fe0038368a47b01cc03a8ca4a477069c91cc03f037d48de3d7868e98ab18a431292190456281c0c3818302fe05e49158075048233fc63a8ca1198634640568409246e48cc07c80ff18aa2fa401e8066a46f04d409b8089007a315291ac035011948ce026921aa46301748fec09d23fa1992917c3df19c148b66408d8d009a102404e522b84fa352a913c7910d49342e6858be90706343a90cc61d242b06bc10351e185de064a503ca071a41311e04e867f0cae1afc0e74a07988e281c10d8221007e357c6bc8075046a061c0c181791be2326c67991ef009a02b404e867f0cae1afc8f08d472402077490a5207a40e1af2637c7af0d79311e6238a0702f233cc05086290c4a489c118818302fe326c65f8139243203fc07c8c6ea43302e402680ef24321a3a637cc6f1816010c03352298f621a82913ca07244a085c69052258c52189430e822f244708cc910c1a9040d1c7e3d7871ea43f1a846c9c7b10cf9281e5038d92a43b47f43594a0782f2281c6bc82f904b5281e9058d5f140e34841058c47007e33cc90b8c0b243a04d4044521d809602b411a8075030e060c6f88c9b23de03fc90dc09d0cf6486632986b30329485e01f8066a42b019c60552138d2a48463c886c0a41f03bc02e920d8d1e481e3d78664a3f71ec43444a07a40e186c0c3818302fe05e46f88c9b23f637848d08dd108d2281a905c61d0405482632d86c2a40f186c0c3817f1be232fc901c4a12405481601a80668f0f1edc3c3520387be37820e3c6c3013a196c34141c18382006c0e352018342073a8ffc09d0dc247f63d7867aa3f732fc67991f30c52189c30d84a111ba47e60b791f782da47d601e808ca3e704d409b813918de311c8f8c03d011147be30d8405080247b66e891a11bc147ae01d806aa3d3178432291570bf9479e00e8023037d45de01d9176a3cb19148f1c7c10cc61ece3d98622a2b317848ac51e184fa364a8efc6190b2147762c7864ca31f463c37b41b3836206cc2eb46058bb2122c30251db88821d4c30086618cc21eaa8ecc1150285475e2f086eea37b46f437b51d584e2474e3d191d18f6e1bb28e7c24905e5473632987410821472e2f885d90536181a8e4c5eb06ca11aa304c5f10bb20a6c30451c7a31a0092377c6110c8d197e37782f50cbe1c428e2c7c1231f1f0c375475d84e2188c8c786ee8e9f1e9c3a746a98eba1f0c35451c38c3217b4326469d8cc21a7237fc7650eda1bfa8e0c74b237f1f0c3ae51bd8f861e828ddc5d90c091d5e3e18756a373187415b82b904d60802356c6ad236f1e9c37744fd803e008427e51b5836e08028d9c2c70c6d46c62ed850f0c6211628d7c475235b106c21f51ab803200841ad51a9835606a48cc51a7a33246960d48200a3470b7c15b51a1864a0f8a8cfc98b166a154c5974e87a33e3a541c38e86a33f465c74c838b1d09467606f801f0389466e35e87af0dc10aee30e82c10575466630e82ba8e0708e412982d50dc21ebc3815197873a0e1474551958e4a464e3c88694a323188c3ba918f8f4e1ee28c6c1ab035a175a8c5c3bd00d1182e2f7860aa3130fdc2095187877601a28c2c0bd01c118362ec860ca307186430e8a96a3031c7c8bfc7af0e8145f65fe84a118090f6e18f83daa2f70eac8bcc31d06e545de1dc8068a2eb0ecc1b851738c460bcc3da87b70e1d45c62648615079a15bc8b7c4a522db188c3ae916b8f861eca8b4c5ff0a0a459e3d187738f6e1dca8b2c615099215dc8b1c21122c3188c36e87970f75457e2ea85c702fa45760bf8292a2b7185426483cd095545662ff864522af1e848aac7c30f81454e214842b0049454630085a904dd) (ReplayFast.packedGroup 6 0x274341876b0f2619ec3d7874118ea069c0ed8519264e326c29a8c990b2e3224647838f08294c9e320858aa64b05fc0be85cf0b86072414c525f814e4a0c66652558c3a48040e7925f1991483e02592550ed61b0c0e78011000a483a991d25f1ab14956025866d0d2e4952990c40923dd493692681d4a63f0f7c6ec531d99c2468466e531b8d721a54025861b0c3a03fc07780b3026604d40ca53199a3a4b3c6ae53178f221c2298accc9259e330a985c04b0c36187407f80ef032602cc985531383c236aa90ec09d243a0662988c09d0cf61ebc3708254a61f0bbc104825aa61b186c200840519164684644530b826a04ca984c401260f496c6ce51e18c5218941188cc323c2096a982c23d034201d430c86810d8202740eb85190b0616448f78df0a60702e403a82a30232313492586a29b27005c04e8d930ca91b4e3b586d299ff187467f92211a914c069808cbea59f06a496753018546357a97fc3e31ad94bde03992f68e331e7c38c52fd835208ba97dc68506d61ca63868728a5f3187410c8202a5ef0b4c08c870b0ed61a9a97ad2c925e7474c9555269a4d20272978c03f04364bbe0d481bea5d319f404e521f8546027490f8118a2ff027420a917f0cf54b96053817519894b8e05b80b5194605f463b52db9a920a8c6b252cf8c3a085c10246ed81f61bb2966d28f03254b0613e830a914304544504ce78096027c67352b9814e027c6668cc311763062673c08100be324e9468674989b02e40774c4b854607d2414c24d05ed1e7631486270c36187400c8043007e04cc35dc17502e502ee35d80ba8edf0b3c17946bb82ea16322ddc6290c4a1874278c207046102ee2c6817d1366186c2e785c30c3218742dd82ef189a0a6c0bf81810532486405d805509e220a43b7810501fe312c95d8c79017e08fc09982d7026a1c2c3b586bb032d1dbe0258cd719d6332411f82d70e161dac341809d0802496c67044f182fa014c6738c930c5205fc18581810c321dbc6398cd719d603ec3208c5109e233ca3b7c17d00a6339c649862902fe0c2c0c08619020a03fc62592bb192a190464d84f18b22165c29a8491092a11541e040bb8b1a06042dd8c4d05360bbc0be861b0c32230445288bf257202ec9608c948177029c30c88c10bc21874430825f0b1a26cc30d860f259a02cc0098011017602d409992b7026a1bd40c987150d6e1eb43ce879f259216dc3b785530a9a13c2966c0a7009603bc961c68f0f5e1acc0cc52b98c36229430c88c1258233aa37cc7b70df14ab602580a7032603bc92586b6a2bb1e443684c4d8b1a05f42e785c322b91bb60828c728b7716344d992e500a605f431485bb0b9e172c2e1862519ce324c37692ad020a03fc62592b9189a31f2956c17d00a6339c64986290b76173c2e585c30c4a333463980fb18a205fc626d2a5017e0a6490c825b0462069c02181c501ca115428746ed83c633bc07f8c988b1b1bb462692cf0b1a32a496689b2982b4b2412f91d48b1b1bb4626921717ca1634956858d0dda31342e785c3182a0a646508043034e09640df4c158b1a1bb462680bd0c52189c2e785c3182a0a441828ca10086037c96d816e8b1b26cc2c692e9182b0a04655458d936630549718055195a012c63892af01fe327412d82090b192e9e3a4870d0cf1163663886190c3a05ec90c8cbb194a48f411f858d196611a45608a71059e2e9a2c6c61b234232d4200809d0cfa19fc34187b10f3e1dac36687330d261e4c0fb819f002a00440ed83d901ea146429a84df0b1a32fa60ad2c30096186c30c8179193a30540538183030e31c465d80ff00be19943d7868f0e6203cc07784690016004c65991a1196a10041ec84df11814b0e4d9805b25c6061c9618cbaa5c732b430c861d25c54bb618e8370982b00a460a92eb994249ce110825a9177088493946ed8dda32ac14e92eb11762f92975c6ed13664b9407d8c7105024ba665192e783c232f2972c60f0c321874460886110de0b3c94252e391822184167886e9177034431385bb0b9a22ec41a845b08be122c8f548bb8cba019a376c6ed17ca328497180668ddb32ac14d89b30c32187497288c110c222fc37687b70f464b242a681e303c222ec6548ca11946076412c92e3037d1bb612f86ed04dd4b9607d810518e2327414083051946077465452e381a218a431385bb0b9a011c01f845f02e220d641a80d301aa248a41ac89301ae20d2970c38319614b7e30d861909cd4b7601f92db8442023296cc5ff25af188c3d187b70f691b263cb86c8a5ab31f40f18c98a5a7006401a817302654b463c8868099cf339c639810b17c5339e081810117cd324e6498ce701fe300a967d21717c94b360f18cbca597107424284c723b519863308752a59317842ff52c782ea0c2a962c46517351d7e3db875ea587186c30c88c1114a4b0626f8898a57f15fc2ce47a58f4e1e9295ec68301394aee656817d19054ae60bf8c708e9b1edc3a652b784be09c295ac3e31b394ace1038d4ca563186430e89cb14560b3c4e952af8b9e170c14c52ad85f232aa955c25f04dd4aa61db85a0a54b186c30e92a4a54f186c30e8029005630c463192a5817e054409947c18f861f048eb46898d121ec433352a3994a157c65a52a18072019a8bed17d17c94a7e11a82371a494a760268bed1aba354407f838f00c9)) (q (ReplayFast.packedGroup 6 0x1a0c353809d02364a0c09a92b8a423186c30e91a107c633740118469040e03d46648695047a4844900525f9b4e05e46754c6381d6173c2e18c5185960a62616c1e11bdd28ce65d817b19391b060e980eb0b9e170c6628179053119de26f8a3283a719dc63181d303da328c07f80a700964b0c62645838cd21e7c35b819883a707b42c186c1195232ac17c81d28d83160c07f80a7009601cc05c8c4d255a1a5409a81390f22074c34086c118a20be461688bb1a05494e12c830aa45b0a8c16951e1a51a1b92698c61d033e06849594c63831603ac0f692df0311308e09b813918c61a3c61846ed8c36139a347c03d011519de17780ff014e03ac0f6804b0dda074c6518073189a1a3c34a87af0f2219c433286810cee027467b80a7009634c402e80270052308c45d80891a4e086c94f4d3183da328c03982ef014e092c69388bb04b6308c1048c57805234c233bc5cf0b864a1c33b41d381fe029c0f6858303a632a465092cf194a08f4973920e83a7160c07f80a7009601cc62686950f221a0436081d318a1160e07f80a703ba08dc90741d3809603fc62686950f221b0434787af0cca029c30c858323c2483c02e8245000a315c0e9920b8a3216428f0c1e1263134c609c808098af357c9678d208b07012c07f8c4d0d2a1e4436886c10d0201cc0538619034208f404e81d70a32096c2c8820903ee07d498285830546061c6d64c518c3233fc0d0823d013a075c92485190f3b16446bc46ed85de062c0f686290c4e05bc3768c5100e618a4313818b03da05bc02580ff18a2313434787af0cca1a543c886c118ae0774349879f0d4602e409a879d023604642508d3119fe35cc0f5818725b534c697c92731a3233ec0c393031a0d315e07f80a700961864907805d046e08f4122800519fe074c97c85190b22357a628c0ff014e07b4628920f046e08f465492f9194931460f681dd18ad1e7607f81ed0096186c30c879d0f221a5462680f3196a46842738cb308d232ea3cec18b01fe029c335879d18a1315e9758ca88f3b1b043148627031607b40b7861b07be00146898c5703ba1e7262bc0ff014e012c30c920f03a6090c12285191b3a16445034c518c52189c0f6816f009601740ee925b1a261e769398d6c8ddb07b409a80ff01d6012c30d8ca300e602e462686930f3e1a8c08d86ed07be34e2376c5cf0b86128433bcd3f030e0a620f6c61b0c3a05fc0c08175264a4b540f692e51a5a34fc662933b1a62349490582070412007c011813307c604d469c80770dda0bc4693931b25f21e44611867701011bb607f933b25ca064c95686b925c61e4462b8677254a020461141eda5aa186c30c9219268619cc99c81ec8ce701d403b929908d220320f6d34324324b540ba817f009607b46a68cc9014e03fc376809d0cfe19cc3cf800324591bb690c86190c3a091c6af85910a6a35442348b9f05a229b2339d2d502ea486466480ff014e05fc6a6804b0c36187433d867f0f5e1e7c33886b30d2603bc98580b305de0bc40998d49026a096c9a28209010107b696a817502fe05f4025861b0c3a19cc0f686ed01fe335c9998c51047e00a405f809d026619ec09a87af0ce20204104879d198507b633992d502fe012c0f68003254e03bc11f925283db19cc9a192d502fe012c30d861d03da04cc00f802101660f8c07786950f221a04392809d047e09040ed8d9d1b5a146429a92591b3119ce0ba8053014e4a0c8f08ccc83db05d402981ed24be05fc0f69347026a05d4025809d0cf64d143d786730d66082c0ca8ccca68f08fc11a8d6483db04d49a192d5022202ec0bf804b0c3218740f691e1268a027411f824103e236b42c885351b3211a45365345a5aa05d4025867b0cfe1ebc3cf86b30d2603bc05a8195266730649528c50a3c3044405d8175014e02ac671925b266633820f6c1352432044405d8175009601e404f8673041207b404e867b0f5e1acc8f0879d834e1e740df4673813e4d0c96a817f0096020467386750ce60dec3cf87b10d2619f4079809d08d208fc1208d991b5a14d41bb5343a4324b540ba818102fe012c30d861d1b4e33ac6ac80a701fe01d411f9343013a19ec33f87af0f3e19c43598693261603bc17782f10166000c05a8d73026631b412d8135254a08240408c3ea68706049a0925b1bb14d0630c83ff080637246f8933f8a6a164299ec55f1bb134c6992933b250e4b540ba8cc501fe05fc69692e5022202ec0258075047e027433d867f0f5e1e7c33287231a6234e42af8d471a86017402f81e30742349c2cb8d3aa67700a40158c23254a315a69ac04b005a0e6c02f4d31a64a4a1c96a804b0c3646841f18d3506220c7c2348367070634c2943c61b250d4ce62008409080a47bc2c88535266f0f7c6e05335848e357a999c55f0b2e33ca998d2190c4a167429a8d511ad233746cc823f01524cbe17882549a17012c029861b1a2646841f18d0f06220c7c2348d0b06cd4cb60f18d1ca6570e0c1b452d582fa060464a930d02fe320c9928c77243231e411f817518e6029c0258075013a1a0c3b587930cfe1e7c391867b0f5e199408880bb0c364b5491f8c9b0abe322c1f18023264e4ca628c81daa47f012c30c85910a6a14646448c99071e48fa96ac17d25aa05f40c08c95261a05fc641932518ee486463c823f02ea31cc053804b00ea) (ReplayFast.packedGroup 6 0x164429a87f5031607b491e804b046a0f3c0c386e904a60bc46598cb507fe490a1e7c13b0c32164429a81ed243248f402581d31b9237641ff91fe84a708d409d86292432496c30c85910a6a1fd40c581ed247a012c30d861d06161ba417882a32486094c51a8a3d0dca1b8c1e7879f0f6237746e086690d9a078c1c781f5000a0182374c13b0c32164429a804b1b4e36ac6cc818503c60e3c641825101fe1ba4032876b0cd932ee1788ca3854626fa3fac13b0c36186499c86250b3a136c0c581ed0276486491e804b03a61fd40c48c2d013a19ec3d786e1265e0a046bd4c2da68e08e46a647f5827609f409d84db0306062c0e992190fea08d46a547f583da04ec90c923d0096027433d867f0f5e1e7c33287230d2648fc07f8c4d19551b0690c8d5d046a027433d87af0dc24cbc6d5827d1b21074e09d81ed00a64914140827d031104ee0f6804b254e49540c181770fea074c6518cc51a5a34fc9438073014e027433d87af0dc204ec693929b265d04ee92a817703a6331405381ed194601cc3fa804b254e34fc943809d0cf61ebc3a0813b0b2e350c69d86bd874210520e9c7f50c3204ec2c8851924aa05dc95381ed009618740e986bd197633ac03980a7185a32f46718d7305e209540cf81a10d81338e30c85910c36172c2e185970a7e378c8d083f71bb130b635e92a7185932f604e867f0f3e1afc30e81c724ba4c8a360c2071ab11af63fa86190276164428c925502ee07b4025861b0c3a32f435e8c9d014e1b0467182070046067c1f181c700ee32d2671d23d194a06840e346c18c36100420292568d7b32f43fa86190276164428c925502ee012c30d80730d7a1b0467181c70802101498e4ce3815202ac666859719c51b0630e819f03421b0235ec073197a074c3fa86190276164428c804b0c36172c2e1861d014e14fc1b191a10d7a067c0d082072532100467fd24d01391af60e381d107f6100435e8dd50f5e165c370932f1ad932f60e9813b03da07740f08cbd1aee18642c8861b0b96170c30e853f1a3a46849678ddd1aba33de2508c57854629da0e9c7f50c3204ec2c8851924aa05dc0c192a703a6012c95d8cd71a62369c03980a726124c4c0e347f5a4aa05dc0c181d303da18a43138c57048608dc11e92bb19ae35346b292f91b5605bc61881e10fe9315e92a81831a5a08fc11c8d251a4e4b3c67b47f58272232a09dd255030604ec3fa8245048e34b23facd47048636b209dd2b324aa05dc0c192a70c3a04ec6a38cf31b5a37c43fa8d5f040e06a469047f583da32fc039804b23de027433e87b10d9a1a8430d82a3034207d410491f32406047209dd2b324aa060c95381ed0c3604ec69f8da719761fd46ac82a318ae100c2038c5f98be376262bc7f51ab206840f68cbb00e6012c30d809d0cfa19fc3d8879f0d9a1c8c0fd855f1bb246841f18dc906220c7c2918c47a65636da3fac61d040e06a468c413ba56649540bb8183009618a430d86190812315c185813b0fea01cc04e867f0f3e1c8c96a8c47198a34b469c8d270c824b9a623d2eb188e077467f52eb8c52060c0bb830b0c36186430e819f1a62081c67f86411992354c973c2f109422b22623c409009601cc62351e380460de2631c4a11ad91fd63149255030605dc185840903da18646518cad193a32a432081dd05e21fd4631413ba4aa060c0bb8c57081207b403a813b194632b464e8ca903ba0bc46314c5788124acc0f6804b0c36315c05d92e7247a3294951809d0abe46841f1867f23c632cc188831f0f3e32c4391932aa5cf07b49678ca098af49540bb813b262a1024959804b00e6027433f879f0e4604ec96a86810f221da433d87af0ce249540c1861d25ce190427184a11aa6080c97c820918ae30e2973c0730c3a353410192f90412315c61852e58c82128427152e38c3618646a68d530c8212845dd52d58096186c30e83c907c6008c188831f040e353c69292d5253104ee20492b3009601cc04e86810f221c2433e87b10e661b34350925502ee060c30d83df02754b56291932a827701cc204861b0c1e186430e92ad25aa34b46988d9d0942157c53e81f7177e0f5c1ec82a50c7604ea96ac64125870a8c16c52ad8c3618749568cd6a573157c53e52b3a4aa05dc0c192a703da186c30e80a70152027c64e8cd719d633cc6668c1925f2496c66492ad99c20a8c2af84a114f949560e9861d24aa31e410381a918e9071e0e381d0a4ab074c9538c95261a31dc92a81ed18e201cc0258619047a4acc64d85910a324ab40e886c30ed61a0c04e8c8f815202ac63e8597191d4ace0e98c77047a4a9c64a930d24aa07b463880730096186c30786190c3a496c64584a10abe2efc53e863b0c820a94641817918e6029c04e867d0f621a84366873303ee0f5c1ec813b8aee004c18c831b22d604ec08d52ad83c23262953c185030e4aba92ac61d033e06841038c78a337186c20184072639318e122804b01524c4212ac2370c32164428c81d123360952360c2071991074e0e981ed18c648443608cad02f23272908c17b030e335a360cc630d82074c90881e11b5605e4677521181d6074c631925f0b9e170c14c80b90d82074c025861b02f2484467084a124aa08dc11e8245199a332467992f91832165c67183e7131d495602580b924223384250840100e6014c92a86c30ed6))) (q (q (ReplayFast.packedGroup 6 0x19fc3cf872307be0da418b8ddc8b1b074c30c85910a3207b409d92190096186c1c786c10f3a16341b5836908d20c4418b83e3191605dc670458da47a1c8c392879f0f2219fc34a809d047e3324652817718f202e42c6479d809604ec90c81ed247a18642c8851903a60e3c519817b0f3a3562519c6c1009604ec90c81ed247a18642c8851903a60e3c664879d847e027434287290f391b06025813b243207b491e86190b2214640e9838f0c361b043ce87230f3e19fc04e823f09ce35623cec04b0c3618641b4831709ce311a360c18b009604ec90c81ed247a18642c8851903a60e3c36082cb034a165c26d8189082a0a046c246c18c361d143a4879f0e1a1c8c3428369013a0c4418b823f07c6354a0e9c13b03da074c656827d1955074e0d286190b2e164428c86c11b5637940bc8183030e0e246778c9903a637ba360c1a50c32164428c81ed0276486491e804b0c360e3c36086e30f3a335c0bb8c83017211a41b587210f621a841ef8d7b1b3a0c14250927903391e7609d827d02f2334a371d21124bd1b0630c861b09ce04ec3608da704fa3632360c38f034a18642cb85910a32012c37181830d82074e05c81d28dc7186c6cf84150e8a1e7c391836906220c5c95a46c1831604ec0f68189093b09f4640420da51a1d120e9c04b01fe08320d2c13b03da012c30c81d3195206946b281790306061c62a8ccd18fa35cc2c883d101fe02e428c8d771ad20e3c202820d88d203c48ca836a834b04ec0e9861b034a49246bc83d11ad20ffc1ef8d6c834b04ec90c81d31a9208fc0f68ca9054648f4025861b0c1e186430e809d0cfa1ec435086cd0e6608346b491a11ada0db41e88d790abe2a5c53e81fb03f20f5431e849d0946068e0d281a30caf15dc8b543d18c324cfa1b6c23f0546004c00a811f07a207ea106c1ed0276486491e81d31a9208fc025809d0cfe1e7c391861b1aee0e3c106836906220c5c97f420d8c32146428e879c83a707b409d9219247a012c30d8619041a164428c85350d8208e40e9817702f61b8c04e867f0f3e1c8c51986571bde326492c84691bba0db418883e28caf078c1c78656946707b409d9219247a08e4025809d0cfa1ec43508cb31b92354464482a30172047c372c4a124b63702371c61b0dc6372420093368dc7186c20283ff263d074e36082390c32083409d85910a6a14640e981ed243248f430d8cef19ba078c1c7865707fe48ba32bc04b0cad1b06106813b0c32164429a851903a607b490c923d009648443608cc919ae33bc66e8ceb046a060c1c7840518e6027423492fa8d83074c908820d027618642c885350a3207b490c923d009605dc0bc8c83185a36ac6cc8da7071e11a4202865b06d508360e981ed0276486491e804b0c36183c30c8c55185a1b04106813b2432315461681d303da48f402586290c3218743718a33013a1b9433f8c9d19920c2c3cf82a3148228f4391855f197928ce2018c108dcb05ec0e9813b18aa4864616820d0dc607b491e804b013a1a043c887090dca1904519922d1ab11b960f6813b243248f462a8c2d0096027434087910e12083416b46e383da04ec90c923d009633cc980817b1be247bc04e86810f221c24169420d8276486462a8c2d03a607b491e804b0c361b8c1068cbf19e64c040bb817b193637c405c91ef013a19f433f87b10f3e1a84391811f094237848d083e31ba20c4418f846906ce0e0c6de420d809607b409d81d318aa486461686e3247a186c10686e50abe304404e867f0f3e1c8c65e8c75193a28cc65a817723420f8c6388cb306220c7c23492e106cd32f6608804b0c3619042c08c4702f633848d083e319ba0c4418f83690706336a623c04b0c3637648d083e31b920c4418f8c469823186c8cd8409182131d615181ed0276486491e804b1887027434087910e120b62372d23d199232946b0817702f6027463c8d590cfe1a0405c879f0f221a4c3b492e52532163623480f4841b48f430d86190b1a08346648d6102ee05ec63c8d590172493c3208469177e128494c420d8c360a8c8c1863d0c82083437286cd0f6219f404e919b1823101c0bd8c5e8feb46846ec46e58c3a07e4126896c841b186c30e8a7d0c1e100c24e84a3013a19f43d886cd03f607e40d281a304191b8e90c923d0c36183c30c86c1a422335c6568dad1a9a369c0bb93091906027405c867d0f621a843668733079e157c25083d90632046c1eb8bbf002a047c18d84d10c7607dc152820d841a45aa1e7d3090c3636748d08d9908d2493a0e9c62503a61672129cda7030a320a0e9c7f5031607b409d9219247a012c30c85910a6a094c10483cf046a082c37286c1030e37bc0e986e324b619946ec87af26821ba633d809c8dcb04ec374818505023632360c253079e082c104813b0d82078c996923b18851b0612983cf0416082409d86190b2214d40f69219247a012c37286e31b9a1b041ff925b1bb91b961e78235027618642c8818b03da486491e804b0cca19a43d7879f0cf61b9404e9331265e0ffc98346e981fe304491d8c748dc7012c032805d071e009c0468c34879f04ec30c85910a6a1fd490c80531ab235740c3818503c630b46a68c79265e478494e4253827618642c885350fea07b490c923d0096496c1298d591aba35446a9818703c60ffc61691fe84a704ec90c925b0c32) (ReplayFast.packedGroup 6 0x2e41518c8285ab320c645836d07b1094e96f813b24320b5412981130dc6281c120922a85ab094c09d81a502261af40d181ed243248f4025809d05aa09f40c18a0709460f3c669861b234207b409d9219247a012c04e867d0f621ccc33d87af0cca068c64080ff0c7a0f646c1463d80960c44003837106f6017a251c1131afd0f3e09d92191a950b5634087910ed219f43d887330d9a1a8491e861b079e047408d801305aa0a8c6cc8dad23420f646ce42d58d021e443b482d4893b0ec420b43cf826a0b541e7849d1846335a24ec61b0c321874151849d150229f48d0864126790f3e6798dad23e60a8c104811f002207d216acd4d1ab2357c32084e284a704ec0d281130d7a07b490c923d0096094c1e7874903061c3437181f98d0a02720d1c113034a07b409d9219247a012c30d82d502ee05e40bd81d30dc6045c35e82a3013a19f434087b10f221a8436687330e121b943fa91a105a621940d180b90231068e15181a30f3a37620d1c4cb0546183c30c861d0abe128c1b68a9703f207ec1ea863d0345219664a84a119150b4e6f884a105a51fd690c8117054637446e4879d8c820b62372c13b02260b540bd861b07a2372425093368dc71b8c11f82411b320f446d646e3a43235346a883d114651b065198c9c85ab4b7c16a449d826a337409c8c351176343a16ac113034a07b409d9219247a012c08b86bd05aa06241e78a070482027433f879f0d26127464a8c8719d5127624e813b2432044c08b81ed05aa06241e78a070482069435e923d0c36128437191a119c21b0464546e3822607b409d9219247a337464486c181fe48ca24ec1ed0276486491e81a502261af4025811705aa06241e78a070482027433e87b10d9a186c09a81150d8212746e446c1822a04d40f6813b243248f40d281130d7a012c08b82d503120f3c5038241013a19fc3cf87230cfa1ec4366861b09421b948d08ce1191604dc09c8c67187222ec8f8820918f90f3e09d81ed031209f408983d11afd0b5609d81a502261af490c811703da48f4025861b0306074c151823f013a0f3c33d867d0f5e1ec43a086a10d9a094c08c801103ea07ec10482d51b9237c48d0933c85ab07b409d9219247a012c04e86810f221c2408981a509420b4c3208c5505a91af630d86bd264237249a087f48d7b0f442cb8dc907f637121e7c1350276486408981170306074c11f82a303da48f4025861b013a19ec33e86810f5e1ec43c887410d9a1c2412983cf1b9237c424ecceb234204dc09c8dd918da30fc2af91f1041207e21e7c1d3047e0a8c30d84a105a6190416a83cf19ba468495643cf8c3218740c6886485a7186c8f642538226069409d83d10b2e373435e8dc483a7186c6cc8da7234212846ce4117a53212846ac411383da04ec90c923d0096074c3608113197e329463982410139044e16981d30276486430d861d022e044c24e8a7d04a6061c6a68dad079e1a562af8d9c84a7186c08b81130c3a127453e86191502094c0e9836303da172c2e18189140e160429c8a7a893b4b7c08b82530d82074c0f6813b243248f40258189140e127404e82410d2a161605c8c78893b1e7408bc25305a6074c09d92190c36062c0bc86e31a9a36b41e78c8308d236742af84a11725044e089825305a61b040e981ed0276486491e804b022e127404e8cad0c3618640c48585140d127612982d303da04ec90c923d0cfa1ec4350811b01721274641411784a60b4c36081d303da04ec90c923d0096045c64c809d0d2a32b60c38c9d9a9a09046d64695827648640f6804b0c3606245038241199231e46ac8469094231c46a9869507c61e44188831f0e4a0d9c1c18d4e9933186c30c84e70f3b19fc3cf869304a604ec0f6804b031209f4669879d190f03fc626479d84a61b0409d861b192a128464583e30f3a0c7c643425385a61b040e981ed0276486491e804b01d6060c1298d4d1b5a090404e867d0f621ccc1e792251b390f3e0f6813b243248f4360804b05a6074c6d68d4d0482027430d83e30f3a0c7c6cb411385a6074c0f6813b243248f430d8115022632640c5817702f21b8c6418d4d1b5a11a41208b930abe0f3a64ccc99030e074c64c8a07030604ec90c861b0c3232742c2c24118f235642348b930b0a2e5264ecc99030604ec13e86c103da486491e804b013a19fc3cf869319a6320463884691b19326609a82d3034a335c09c8c311176341a63ec1ed0276486491e81f91a4234642af8d0a98eb11542474c738d82074c09d81ed0c3602ec1f1879d063e32c2638c04b01fe03c2169c1ed0276486491e86c10096074c519809d0d021e443b4925b01760b4c6af8d5325be4b946ac42d383a6496c05d81ed0276486491e86c1009628cc04e867d0f621b341518c7103ea08241694c7183a604ec1b1819f0b96170c29c81da85a7074c92d80bb054607b409d9219247a1b040258a33013a1a043c88709034a096c17782d298ab0bbc12d4c47992a31b461f80b9027a0462608c61b0c3218745408a75094211a464540bb827648640f680bb254632fa1ecc55f07b128ce11f93348f3b19fc3cf87230622008c025838326520da2360c1d3080e101496f8df083a7069430d859703a60ffc1fc858d87be37520e9c1a50c32165c2c88519027607b490c923d0096186c0e9858d1aba379411f8389013a)) (q (ReplayFast.packedGroup 6 0x28d62e785c30d7a27160c282988feb1684937853e8cef186c30e8a350c32290433b8dd88d9f0a8c1788a3d146a0f3451846c38d02027235ec629022e0c2c35e81eda40a18a431386250c3a08bc0b786c305461b3c3fa84a119d607b461f47f58c36187451a89c505e2082c60c46cf8c3618746668c291ae604e425088ea8d87186c6a48c271992356409c82f1094223e235ec0bb0c3618745f68bef17ce45f41518b92822f045c2c6c0bb17ca4a846504117822e150e05d8bf52542341a09dd2051861045e2e785c30532061408b813b0a8602ec30d8619181645f460286411761150e2e585c300ce007429d8378822f04ec03985cf0b86165c08b8d391bba013c12182991baa0d8c0bb8185190e1fd404e867b0f5e1d0420a837b07264bb46d741178b9e170c14c861d022e4b3c103801b00ce07d605d8be8822f31540c285970c32164428c813b06c60c6c90281f5022e29d469f431b817645f462b8bec83eb013c0398117054606840eb86c30d7e1dac3cf86a70d9e1c1c0fa930f2459045e30d8d55184e045c35e413b82760c6c6ce85850a86157c6a692cf1a0d150e2e18d2d027616146cc852301762fd42e585430c52189c30e8c11151e128408a8da7129205ec90b816c8637170c2e7858d053204ec6f092770b86172c2a186290c4e186c30c8177030a3764320831b17760a8c08a8d53129a4be40b7458d8b86173c14c813b0c3a0614549858d1916317c6ac4c8b8dca081a644c42122e12a4e2e185cb0a8602ec30d861917d6302c5fd917d15263012372c01b00cd18fe934808483a70d8c0e986e4893f00d403542a18c7e0a8424f46e58c362eb22c6c2a30c321874372855f152e19042c646e58b86172c2a18dd11be212843724c578c36187462b46e58c3618741518a810dca29ea643cdd5015e338253ac2a3094229d2641cd9f015e335a63ec0bb17ce02bc5ff4c5f9abe172c2e18d510a86317c9714c5598aa08fc11e8d2c98ab31546a641f583ea00440d0811f1a72128469f468d8f221a32636c04b18da0272639c3ff07a23662636c04b248d318e1788192893f127c24d916a985b4d1c6168d4898bf357c2918d2498ab090c6924c358e3e1992611c09d239a19ea169c04b00ee196c1694c119a5a161430d85cb0b86150c6cc852317712e4e1788a34961f49246bc4a938c82148c5dd4a818c36186430e82a30c822a021ecc31707b129d630d861d14ed0b4630d86190c3a29dc5d88bad03e20b446a64a338e4221963d887328feb186c1fd83f718bd1e76025809d0cf61ebc3328061000a071a372cd470a4237d2371c3f908291b363a084148d7b0f9c5a046a1813a19ec33f87af0f3e1994391805f000e0d9a34ad181082904ee2e585c30c3204ea342c395081d18ee039863a8caf08e41218d268c7702e4927458d9a7e37c42e585c30c3a37242a18523151d16165038dac87af00a404243cf813a1a0c3b587930b150c6e6f085cb0b86186430e854324ee2a4a16ac6190c3a2a2a169c3f700960c5c1c483688227044c04e42538c4a16820f6c20b1975069630e82070046068e30d83e2827714fc2c841138cfe4a3403040bb83da044c05480ab027632a465b925b0b2e02ea09dc113015602a409d861b0c3a068c0bc817b034a496c12982d305aa0c6c6d38dd91be20a8c95c431b84a6187430d8a7705aa04ec08980a901560694169825324b6068c0bc81770c360a8c6418dad1b3a157c18d927b1b450c6e0d18179022602ac0d282d50546367c24e8d9885ab04ec08980a9015606941698253034605ec0bc81772432186c30c8d4d1aa231e46ac8d5f1aaa19045ca84651aae0ec45878371063a353c1cd8d5c85a70f446b485971b89094e08980ab034a496c0d1817b02f205dc054813b2432186430e81d3022e0c6c151825305a60b546ec8641079e375c2328a74879f069408980ab24b60b546ea849d1b810b560d281a302f604ec08980a90156094c1699219022e05e40e982a302ee0c6c30e84a10abe372416a8de90206218216ac113015605ec24e8de284a70f4416a8dc4834b068c0bd817902ee04ec90c861b0c3a069412983cf07ae0a8c53e8a6b0b1a157c92d85848b1b37c42348c9a87af186c6d38c831b5a11a492d869517250f3e30d86191a9a31e46ac8d5f08d219045ca4253834a068c0bd817702f2044c054813b2432094c1e782a324b6161425083d71ae516166f08dd90c8230421ebc113013e068c0bd84a1187e346445d819b24e50f3e6d384a1260d0c6e92d886484a73564250925b1aa506960d1817b02ee05e408980ab015204ec90c861b0c3a323c0d282530636165c96d83191ae50c6e30d861d1b3e378c151831988d229aa129c1130152068c0bd825305ab165c6b9925b18c5094e0d1811302f602ac30d8de3094216320d2cd490b2e35520d1c113014e027c60c813b0152333466181a7044248e2089c13b03da186c08981a3196646841e880ba8347044c0d281ed0276486491e804b0346094c0bb817902f61b8c35e809d0cfa1a043d887910d421b3439987690c7a0f4416a811b079e161216ac61b0c7a468430786190d0a128c16a80b9023e0a8c1528da71b3a157c1ec83d7177e005418c831b09a218ec32b81f68947326c2518dac8d0b353494c8d5925ca357a31ecc891aa23664251c0b90546047a1e7c11b023a) (q (ReplayFast.packedGroup 6 0x1db439e472f8eda1cba357c76d0d5d1cb63cb878a8e471e5c3c0471d8f2e1cea38bc7970e591c363cb87768cb31f0c32c470b8f861e12384c70d0f291c1e38687488ddb1c3438e46e58ed61e4a36ec76b0f051ae63c886b88cab1ec432a46d58f621c5a311c7bf0c451b463de86228d9f1ed431146c18f76188a35fc7b90c4516de3cd85b68cb31e642db40178cb2005a32ac655002d128e02580a9020a0774015813709451af605c92888d4f17bc30246a58c324772305c5d90c1514462ed85108ca31864328464d8c32193215bc61d056d192e30c864a8c9f1864327445b8bba116a25ec61b097912fe30d84be8983186c26044bb8c3612ea287c5db0a1d145e2ed85168a27176c28945158bb61452230c5dd08c111762ee845c88b3177422c445f8bba117a303c5d90c0d0af630e82bc8573187415c42b58c3a0ad2261c61b09851a7e05d928a8d2717bc8dd4683864a0dc2340c03b230d19fe05d8c048cfb02ec601467b81762ffa33bc0bb17f919a605d8bfa8cbb02ec5fc463d81762fba307c0bb17d9163605d8bea8b1302ec5f14561817630222a1c10b0329128e966805c87b3084c1e8c6f106331e5c36e416b858a08aa0b4c16b0c6a05a2127c239015a0bc412741fb80ea0a8c0fd811885b3013c62642d78cd21e7c35b819485ab137c26e8c4283f707ec8ae86a484ab090c027922d04aa4802168c635060d0a8612182a324020b6412ac6bf0f3e1c1a0f6c1830529045e3d7869e813b045c0ba811701760b5408b80bb05a2027412a9219185a18a4185811703da01dc0be80bb17de4a0c5f18be7009a0bc41508be101f20604602840124390a8605d8bed17de18a430d860f0c32189430e92a517be08bc10592b1139a06044eb89bf0aba15841508c0485a307b45fe40ef816a03e4077409d822e05d408b8319022e07b404e419180420d7a04ec2552432045c0be80bb0c322ff45f38be317da01dc026823f05a2302c201855f0302301432082d704b62b6c10485890f1e1e4c3ca879f0ed61c3434986830daa02740fb8191002203ba16bc55f080608fc05d817d17c601345f380770c320b5c460809d01f202845f092a517bd0b5e34087910e1208fc05d82ef05ae19040c08c0485a301dc90c861907a2165c90582d086db02ec5f9431981760b560f68bf484ab045c0be92ae83db019c01b86290c4e186c30e92d2827701340278c76822f16342a1813b04aa045c033865d0339045e09d825507b20a8c08b921903da30b491e86290c4a187417792a100ce08ac01b80350cba0b540bb922d0e161dac35383191ada319c61c8c1f027a235218cc17b0546311c2508a8109450b5612a8117027607b4314830700ce00d401b801b00de0dec90c92a105de0f641518c2d247a0f440ed82d50a320a040bd922d0e0e1c2c384879f0ed61e4439186a70da2311c689836d080212841b4863c84ab0f64151813b022e486405d825517e602ec1e88bfb0c361874140817b17c645f418c8c0487b3045c90c81ed01762fb46a98d490c5218949508067045600dc01a865d007631646138c1f1a9e04f41f588d883db04ec08b92190c5218940f683d9254219dc90282308cef173c2e1825b060a19da1ecd21904ab02ec605817b04a907b609d8117017607b433d8bfc83db045c09d81ed07b219ee90292190c52189433d8305254208c412d467b8b9e170c33bc17705251616011835e87b30a8c1ec80bb0b0a49cc5f4458581760c145f943d98176165c5ff861b0c3a2f7c1f38a5702f645f20f6c117243202ec5f681ed007233ea0f6c0bb2432019c5f6413b822e486491e813b03da367493e8d6519ae02b405d8bf5243230b430c83d118e636640288317013a19fc3cf872304a6164428c8dab06d20e048bb8d9683db18a409d830b022e48640f68d6d19c2354c17882a325be19da0f6c117027618a418583d925be18a4185921903d90f6690c80bb0c3618745f68bef0d9e2f9a09dc6190dda04ea16ac0511a1d0b4605d8bed18fa2ffc5fd8c09047e0fdc028831703a70e1c932413b822e486491e80bb0c360b545fa8d9d1a9a335c6d3840109420b442c286c10abe20540e98d9907b21ccc3d8867d013a028409d42d19b4e100405d8bf52432165c1e88d9f190636641688051062e027433e87b10e660f4c1f28d97063700ec03342d5822e486418d8d530546376430d861d05aa29dc26f8a6c8caf1b940ed431b822e486418d92a12432186c30e8cfb19ee346208bc58d022e150a271c03900d5095605d8bed22fa2a0460241178fea095408b86570c52173c2e1830b09c634e46b68ce1009e0bc4056867b138a3762271c4e3030a4aba271c629022e0c2c12a86bd0ed2349c6668b0f1af235cc02784e28cf733846f080730c36186430e93210c8202745648a410cf604543d786b3032d1da63148117061609543b492050176186c30c8c0b17ce45f460282f10c822b223b4c6290c4a1874911820289c7195c039861b0c3212843208ac911520644271809d25a21da212ac2550feb173c2e18a3c84ab045c3128a350c3a081c0d4819f0036172c2e186190b2229d43fa80bb17d62f9c9419293009e0bc412a4a75804602ec2e585c30c4a2fbc2d091750a7d28d608b85cf0b8628d469c8a3d1aa606840278d6d19c20bc4056825503be377251ac5cf0b8628d451ec1770531) (ReplayFast.packedGroup 6 0x18c48fc519789e6143a67fc5110a1e011c67f5187869a0d540124191803206428c1c575049a0852048c0410121460672f906d070641ba8bec0d104e53b2e35f91b704dd0b6616c80608d4b17cc3524de38ade378a762d17d1d960f94762517d87ce0fac7d051678bda181a8aec5ef0c0d45660728170a28f15fc165864c9e5f3cec79781391d5d450613891258dea1eb43005007838a08c2773c70d0de13b9679a81391d4d344e68986229beb47449554df189da14126f7c3cd094937a620e84409bcb106c23c84409bc713b40f78de1879a159a6eec4411bb309c43aac6f50ea9375e62182309bab1b0438685029b9b1cb42b24c95992a15926e4c6170d9d371612f875c992700a402f8c9307ad370633084409b7b32cc35f4db799e610fa6d7c13d1dcd196e32d83669b5b06bc0ed4dab9a6a369e90692889b4726744c5833b12fd367e8e88274836b06d40db85d69b3b069c0ed4d99811a0b240454d97860a096a6c2c07708021ba26bdc1e320f135e612192669aef040c0794d73843202326b6c5e70c8935a610b8d65835207fa6b0cf09005e3d4a6afc2f50e1e1c448e887a522a11f063e087a09abb459c2ff4d5789da14226aac3e707ca3aca616cc2d06cd354e75d81031d41354601483e70105353e25083d29a9b010c0724119817204624dfc033137d352e1ed8eb68d130e6421d868900bd352605a80b91d451a2634480d89a8f15ec0464d43808e009269fc4f91a7717dc2eb4d39880e14741b44d318aca0b2c0f582b49a5b46dc3884d2785b6099415a4d2589d61412690c463088103a62f8860681c703a400c80e29a3b109c22c4d19864a0dca689c6b1028d343e39b87889a1715e42d04d078af218da1b0c5d9059215ec31b435986b200741b04cff863e0d6a67dd1bb0b8a144267bc61119e71cec3684cef8e3a0fd2675c4d3084e116a673c56d18f9338e266834307e93386213845e99bb0b3c1554cdb8d821cb42b34cd78ba21444287804706420d6a36bc70b0dad334e6618ccd8df646dc95b4cc98b6a09c2662c47723b5330e0398075190532fe16582b6997b135465dc12b097932de1a891b099671d3c2204cb18bc21802656c0dd08bd32a627b84f50049328621384ba993b0b0431b4c5f898e317a64dc0d7028d326623b8c76992b1cb43604c8f8c46168c3004c8b8c2e1ecc12f86f70559321e96b85fc9907097c1564c7d80ee01d46334c77a5ae1802639c7a50c01319e276856698bf10742554c59809e1c9c931920924ce00340e84c5780ee100c3744c55803206fa626c31d075a0dc2625c0410115311e1b48c3500c11e0602684690f02465407a4c438bb6071261fc02d0152078c1cd8060986300b41c18369185b30d402f4c299dca0fbc8034085814a00c41f78084984f01040464c1f877a01ba60cc5950c6d30461d88c0306e1302e60583fb080a4492605d14107f244a2604c52b0a62175a602c4d70c6d300e13d828517ff0ca419385d697fb01d411f921e85b3481c0e841cf85b2484c0e7416382c6022a5fdc32306b52fe61d883768447088c0464bf5876a01aa5f9c3fb0dd12fbe00f80de97db0bfc31b4beb80520e541f78be980be2f9e649808297cb0e7c02f866f0e0e10525f1c13903292f8616b805e97bf166431b4bbb854604625c9c31306cd2c3e023835a95b71a2c33a4ac9a29210248a347b5a51a1a2c92587b500bd2a4e12f82a6951f0fbc0414a8180460712113c1650c6d089611382250c6d29d60b3808a9483008c1ae4a3d8dd207e4332872900c2001c1b34a358bb218da4ebc6330b41273623480f4937f10ec06c48d5863a0de2460c4d10f612056152916a8feb4a3403047c38a420c4c1b447bf806a022a116c7130c4508a6116863304511ef68c885088f7746fc25247b9807e022a3dbc6b903291ed606c847501e11ec631187af8e260bd20b0c16102c618da191c3230642175a3d3c05d241a1af23cfc6bf236e4aaa3cdc0ff0d791e6601e815b01150a5e01f808c851f0a3c2e482968f2f49841b4479588124c9a31fc0710c7d071e02781c68f27013c67f46478c22191a169c3ff05a5194e028865283f708fc0fd42a1809e0a823c8c07518951a1605586848f170fec20a478584724cba31dc2430c751e0e02892968f03100492c477f80e2339a3bbc61122b11dd6021919c87af01c41eb476d8c2e4a123b5c043037d1da630891e88ecb0e7c8cb47598c3a468a030c04b00c10176025805c80c7012c031405f8096017a032c04b00c915a630985688acf184c2b345658c2615922b1c6130ac512a630a84a8894b1854252411980e604620e7c04f039d0216038808483ef01d40fb411b80e6046a08fc073023d0da60288368810301c404043d580ee0f521b3c05106cd0dae028836a823b01cc08e41d7809e075a0e8c04f03a1075602781d481eb013407a40f1809a03c2079c04d01e50f4e03b83d2810701c404146438c22190a153c617054d12ae30a84aa894f185425342ad8c2e0ab2155c61705550aa630b82a88c8b184432247538f4e1dfa3a4c7a70eb11cae3d3872a8e6f1e9c3ba46cf8f6e1b3a398c7b70e6d1b663db86d88d571edc355468b8f3e1a2a374c7af0dd11c563d787308e271c5438947018e2a1c0237ac7150de91b7e38a86de8d971c5436546b18e2a1ac239ec76d0ec91cee3b687528e67))))) (q (q (q (ReplayFast.packedGroup 6 0x187464e51d3a3a6180a9c6c4df0949191e2f484df0c8d4cc601280df266131ce24388aa8df71bec2f08c72a7170454641538980420074072538788ee2e5a965c0d52595319e2b68c66a70b0a7468053838b6a09ba8c7d18f1525371630b8dc4a37b0b3c96491bd15251bfe37f8c5ea7031cec3bc532d8f66336c8df932ca6ff0cb418f850e836f06dc0d48510a6fb081c01183e2a69f4d3c3e3537b89022c529bcc477173547168e28644a6ef18049bac7a323a21d3499d53738b6a11023aac755088149ee93d8602a6e318449a54cb399b632cc35f536f88ee24b2659c5b119654a6e36786bf0f4646dc94d85fea6db137c5cd536b99e611129b4c5ef0a714d9e8db8274a6cb13bc66d4e879b3e1e8a3b2ce870ec9470620e8c5f238210fa9b1c4df17314d8602381c4856318742eb82b10c9d4d7e2a99168a6a7106c9a9535d803a07129adcc83231e4aaa3e0c7c10c014d661b28524a6af13bc2c08568a6ab03ac236535381ae33129a8c4bd0b7e186c64e4cc58bca33127aac6f504e13d460de85149e9b3d347aa86411ea14d3e3d292c8a69b46dc138534b8d9e1e8c96453498c264ce435f8cdb16ee24dc8db85b301ae09c29a3c0d501ae20ba66dc61319b54d16167876ca33b184436787a323394d0e06b844726831d5413a533f8bda193a99ec0bf01cd4ce6309856d26714cee6648440a67313b466d4d1381ae344a995c6110bc231da989d2d70c0548e62f28c7687ab100c1ea46a98a8a1aa26ebc62b1bad3fd605592389fdf3fbc7fa4d79809e35e22a1c0a70a854b0e11f92c2839f090c0e742d381560b4a7e5c56d1f953b6e2f28edaa5a7102c9895115871e4452547c0a5151d2fae0528bea8f2308fc3c8478b815e1e2a3c2c0ad0f091e0e12087828eff00a43bf4d5789aa4caa63ec4d318f90f4e1fb83d2996b00bc9694ca58ada355a077c04d01dd0f5e04f83d68eb30afc3ac41a580e601dc65a8075034a329299bc61b0c3a04cc01083e302fe027253ac03d14e94cd6997808ca6670f7c1ee842726630c7c22f4cbb87be0f74011832b19760812997c01b0401194e29186528daf20742bd856b00e201d42bc87d70dae2062996c5b109554cae09584bea65318cc3189327825612f42ea9198a64b008c1ee4c7d82564c3236bc2130dae31f2991c2650521379606a8de4a6430b8c39a531f8a9215d4692531d803e00640e246a18d4200040078c2ca63717dc14a93198ba614fa2a0c0ff0a8148762ea8294988f483402f4653988e194a0d0c1a124394c5602180e69f970d0c6ab4edb88ee106c2374daf9db636bc7e553138712444a89bc5f709e614e2743d1371d0d1d9689b8e990eca3a6a952caf501ae243289bd2a5226d4c461a1833f12f94c3621384bca3b3132c8ec530b8bae0c8c984c4fb00490f4e18a83e507a54c1e0d78200a60b15ec12d5303956e11dc568530188f211fc5be52ff8ae6140a354c5e309d61aa42ff52fb898e107421f52f98c86455c30052eb837e1452973c5dd0bb2123296ad2d525d14b963a6843e9db704fc09b8edaa5c7171c2ea8298a5c343e4874855f21214b7e23480f0a5b74b441ed5113a2260e541cd9132a5a704fc96952d580ea068432a52d38142020a968cceb06b54b3e34586a295b700bc0508adaa52f174422f5115870e4a5a889d11307424452966c579232d4aee122863e88271c1c20952b98296022a95ac6f504e94ace2f286008cc30ce4330843ea3ab47542ff52b182f20272957c38921dd4ab61cf90daa54f15d413a8ee70a154a961c6838f0712452a936c23d24d94a8e3e092c89bfb3a3c1f58dfca53b04ac13282b69bd3131c6f45125a24a4ada94dc5a904e144de94d839f074244da94dd12f074644ca94cc4b707b54a5e1c08e7ca51713b42b68504a11713cc2884fc798ae19922a0c243241d14f62a085c50a793b8e845820b21452b6e09f8ada9daf3b5c7e3813d1dc53b5e09f81371dad4a1e2ed8d06a50b17843214a3394660f4a93ec31707a549ee3d19279a3a209ba56dc08315b6036232fc65f256d311e00a8005188d49de02d854f06ca3a2a937c5790a1d49a61a486d50ccd499620d91c8a4c315f431b525f81aa111a92ec5f1237530c61898c30a3c33b9c1374251a3c2094292dc6d5068d496673681011c41484e07c8e209e773cec07f81051e453cee79d80fb1ed5389e0eb921301e9384671380f91c21495e17987130f95495607f81051e493fce31b84d706b5394e0ef8e529c7b38e40ef8e3c9fdf07840f18fee9c973fcc72581e12045493616f9249857e0c2a923c4d50c6d49163aa92b6a47f0774819523d8afa145a91dc4f30a7d375e3178dd6a47319ac392838906ce001c02f46538ca60742919c207040248be132922d85820ada915c31306fe0d9a3fac7f50e893fde00e802322a611727facff703ba3fd239ac5f50c990f561ea85870dca1cd2912c4a1023d488e19685d6a43f12dc8d0521d847a075a908c32d07b9482e360872d0ac5480e3968762a4031c2c3754d27857e349a8fcd1f91062035448f51f981a6035c44746a98f461dcc28141458d5205128f9c5ed237547c630e82bf0c6d47be2c785f30c9547b62f185fca3d315dc1f851dd86f20f0a8edc4ed0a0547362d385a91bb946c62fa82e30c9d468e2d485fea33b17842fe44358b6210d4284519b8c66) (ReplayFast.packedGroup 6 0x4d24993873f124624740c793cb0e7e4d2449184d1166e4c9c40284c50c3a249459a85d9146a0f74195832d097a0abc493c5f10bad249659784ed0c4217e42f0919f22d1248e99382b08e7f4d24993818f0e7e280c49388db12464f2c48f49238792248c2b886110d821cb499789210d7e1cdc9d484ed272614142bf8ab527922492501c18f0e7e280c5008b3300fe2e2c1e485770c22188c36886df0e6608549d383f29407063c9e5873f031e0f249d493d927aa0f244f886130d821cb49978a030da21ccc31186df27a24e4c2bf93dd00fe0fcc8a88214a7bb4ea459893c916694f465c28b810bb24f42501d3a9079227f450189ff272617bc2bf93dba42214e29ecc9f127aa17849ec891b8c261b4439986230dbe4f6c03f83f507e6102c9ee9393042a15fc48d53dd86621b3c3d18c770bfe11cc1cb83bf15e94f6e2fc8b2f233e4e5a9ecc9f10c261b3c3d189fd27af17842ff855312b14f5630989f10da21ccc31186df166e28145c3807f27264dbe1f982150afe4546205891b8492167a39fd349264e063c39f891b122e254447091512796250a8a8c6110aee25161a18945129e1b4435f873b0e6e14242d884eb087e25242398692928b184436886bf0e761cdc28485b126de10fa48dc18f27964d24993873f22a2184c9db86c10e5a0f2448d9353128e251499785d912824f461ee832b1a7d246e30993b70d821cb49d483c91232244c48d9393265e0f742bf8915065a4da28a8d3270c2645449a98936a2a3184c9db86bf0e6e188c37a891304ea45449e6c43b19494d4e2b793b8a64f135416193268e7f063c9e5818f0e7e0f249a98b5701ae4ea41e489f5279a01fc9d18bd70c221b44399873b07ea0fcc198833908162c741df8ba108e6106c22053a386864e8c1fa82730e3a16bc36053cd8c3a2d7c2ec8265244717c41ee8a218656488a4facb5713ea288451583430c221b4439d84450836282a9a9c5f916ae035c09a93cd27a201fc9ea86110da21ccc1fa834326a54f5606b8bd706864f4e9d18274a7a32d5c9e7cb610c224ad29e6cb5701ae27d45108a2b06861844368873b088e11dc505473f831e1cfc9e5ccc507b94ef6360872d265d1cfe0c793bc8d63035c1fa87390e7e1d3c35884451936106408884bca79348449b453bd93e24ef299ac0d704e927c62b689f0998b008c00e8cc4a65f13bc2c08562a3ff096c2ce5159a3fe4cbc99a9158a78f0b0c09584bd0b7e18da9d3c249274d4ece15f826526a30b6c15b4b5796ae15d42b989f496af28842bb8b5693e315c42b789f0a2b30b0c0959158a693063c981c3dd00460802975d161042547fe00f8200998b0cb418f92ea9577035c9bb4ab58aa6231a0c7d351031e200e1588802900b2ccc268892290072474259c4d116590ac626684cf1221063e160861d26a20ac40c78a35096646642e9826b07ba007418f808b0462143c0e2418fa6d633145bd9351198a24749a88cc505820ac49e38b7d0c26063c553856f0d9e1e8c55d85e10c024c0c55a42358afe09242ce418fa6a20f240c78613165a15bc36787a316fe266c964854d27662de20c7c613031e0974596856f1d95063e30982c104120ad41658b2d0ade188c3d986cf22e61c4c8aa87a305ea2dfc401880526922ddc8eb92c9031e08d49c984090aa647fa9e0c7790ef61bd49e04cc5a6d64d44662893b179e035c9e1d37926ed33169a88cc50c2624f449f89110bc215bc9cf8c76998b3314160935105624f1c56880d726ee4c0c55e5377a39a4dda662c6130562035c6628b510ade4ad695a8622998b035c66285e126ee11dc30982c104ca0aec15a8b3902220b2c2b78d13278645ca662c0d70c262d4c2b786230dea09c42da8cc5173d4f1e12c93c584561ee411753c380f2092411753c184e21cec9dfc5b508894ef6309862301ae4ad29ddc56f0ada2d2a5acc56f0ada2d629dcc6c106861c3465251518c461b3c37a87a322a14ede2b7856d12252e9639d8446896316049c942b1974a176c9db8c9d096212cc2ed83dd065a0ac42e482eb24594ede5d293b32756085c9088510a76b4dfc1ee53b389e6143c9d8c31f07b91d662e48758a75f15142ff53ab8b2216729d3c40b0b412e969b58ba4a74b0d0c35453a38de61bd439d86230b5a11129b5c2e9196717d43274ba583d60f245d293a716ed2e969a883c9174a32cc9b2c47324b933262b79364996707ac6599339199224b44a88917083618449d64cc9a672035c5a783430ae6111c3a8873b0e1a1b442d5850899672f0c0f589370c26035c5a5856f19652e960f5935107924ebc99c8cc9274a2f744a78b5f174a184406b83430ae6106c9b54cc9a6724eac06b8cc917ba2d7c30883430ae633ce67984469993473430087a323a233249d153ab929e24b44a889170bca18449d553afa6a20f249a981eb275e4e945e2535397aa2e849a98942a75f24dc5e2861301ae473463b856f16954eb61a185731b6d4eae2b98c769a7f18741328d3ea7530c941ee53a7a6722dea9d2c47717364ce45cb53a38e9a110421f80d72746250c1a18916a7471e1c3098c670d9e15bc48953a1877e00ec1e2535189aa04ac9a84b8f883a106c5c7539f88ee24a29cec26527370b9c15a53998bb632729cbc61309da15b49cad1910a094e4e30984ed0ada482a9c8c18d11554e3e7438600993b)) (q (ReplayFast.packedGroup 6 0x505c3308331280a2a9c55c8b7f165a27ec5798b6d16f650e499583cd0da20e743994ab9a8762dfa553c66104ca505c2ed861d154e335c579854b157234ee2798d3a954f505c161942106b601040228aa6a843505c13285db0c3a0c8c2fb942ca80b184ca02497f89662c645d8943709021c72330c26512fe505c9668661287a50fa647cc8f0dea5084137543f936e155c58c543d896650d49d3932a8cc312cca1e8a2b0cc2184c8d1c6230d9e1bd43d191a2a87b12cca1a9370a82b50542b7857113d950d6a1a856f0ae227baa1acb4f0aee286a4bfd417259a2dfc4bf942d287525fe4bf9434a8774dc4a1ccb2d0ade2deaa16cab9285a25fe2a5854d12fd50b65bf92c90f46474436c89fb0c420b0ca1682750596034415a8aa703d601e41094aa7898a2a9c4fd93cb02e64b240c587ad0e2620a44cd543796a60ce458c51a3a34609baa1acaf70aae267aa19c6150c262dcaa18c5d309ee4f5aa16d42d16fe2de42c08b7aa3d303948f4542f849a0bcaa16cb7f16f22bcc2a58776a8572ebc20e8b7ca383131c8e053a7a85a4e9ca15542d96ca2df423d8af2a8572c5c23a8b9ca853125422c51e985860adc0bc816c84d709ac15b47338e6647a2a13c2c304d6009409393d6890f509c23f848715fd509e43a847b11295096161826d82465002135c26b04da0092a0ec2f1202d1d663ac941ca84718543098bbc991f1eb464754218b5e16a463b541fa36a175aa0ec2df0c9d506e3d991bf22b528ae515856f0ae227e2515ca2b0aee2d82698c4ef0b0234c46b65419a83215bc2b889f6a83328a42bb8b5ea82f135c683c2c30bb6187468350e9a1d243541f58f06a82b284c2bb8b46a2fb10642da917ca82715e451a541182220adaa07c5c7089646ea92bd2570c89126e24d8804a81b0764a05c3710a7d46e60c391b8a8130b2c9b3540781a245028bed17d08bd4fee8c681bea71b10849c6536784ca0b0c9fd46dba6ce1b6aa02c6110c2a2efaa01c0d1031605b2a00c26505d20ada9ffc26505d20ad238ec6150e394ff62798512a7f7048c15b53279a4e0b6c99353f981a609d29fbc7490ec14c2e98585a30b5e45029fac2011a4d4fce96493f1a2d21e8c2d99278a7df16a48f053ed8ae61b4264ec57b19394fae2bc93b4a7d33b9c69253e79b3e1f120c7c18f07bd4f965d784c916a14f8e2fb84fb0bad4f8626f8b9ca7b32ebc265893ca7af08048cc53cf96a613245d853cb9556132456153c9969613245d453a58aa225c25cac5e117294dbe2b684ed26dd2e562f28b94a6f70ae40f58cdaa6df17849a9d35f13514d36269842708b233ac18f804506b9063e0c79349884e134c09784bca65315e49e551cf8bc2473a985cc770d7e16a49a651cf8bc62f328acd3c71949357649e84d116a1331655584d111f532fe26888ca99772d2c268893697b717dc9854b8796a6134449f4b85808e010c22f4b71a3ae044465f4b378af2331259ac24d22e52ae65b884c916612a9e5ba84c9166d249e2ec861d04ca249a502c56d1aba476a4fac5750d9d253e26384cd168525268c891da8e4f1b94393492581aa1102491c0d5271d19864918bbf17ba2d845ed8b29083a4dec33091ec9247131c5d647118e6e1c4248dc11103d64662402c5810bce190a38ec41d1b6d1ac62a989a88967131c2668b408963131c5d843f388ee2e7a159c0d526ed063e1ef936b05662dec0c7857b22b20acc48e86b10c26063c2bd82b30af218cc2b583c907e612c4491857b166a12cc9ee8aa68967184c4c5856b049a4f242598622896315e42bd83c9140a27a42689393096215fc9ec43f393fa2e141f993dd15710fce3098b2f09a21ecc385807f0d821c741f9840b239d1ac6159818f0c2615e42bd856b07921ac4402891b1247134403f86c127260c6438e936e92374ea41e48b370bc212cc48d48058ad615ec2bc86b10c2628144f484d10d9e1e8c9eb46b1a7520f245c38b2f13fa1784268891a8567063c2bc857b0c6218ac2b583c9124a47bc15989f5100a1ac44a18917129e4e944a446b192462d7c5ea86b1145127d63188cbb26510ace30e85ed267e0f74908832b097a0acc2eb494583d6319a492c18f0af215ec2b583c922b2201449289511286245c30884cd128924962bc857b0ad62492358c4cf0d6124962678bc301ae27d49e780d7099e24924fac0d7099e27d2402c613100a13349a99348a7bf37642235349831e15e42bd9159100a13342b59348900b063c2bd9159100a184c2b593df04ea1bd41588622a7bf03544164805831e15ac4024ba5974a1de29eec2651a4e0b6c2f8829b260e0a429dcc61327714f6e266861326a54566318915926514f662fb93a927b54f561b2854b08f618043d487230a494f4623991f2a6b313bc2c09358a7931c4c36f86f505ee4f2410a51cf8c461c4c37a826f0b66097466d856303d615fc15a859f0596473a9e4c13f04e912c64fe84b113fd4f1e7738274a78717dc14a53af8be2123c8dd53a788ee120457f520ba4161b429a4c1c123f24d229d1c61d278d10f630087a30ee64744652843d04e94d2613a86f50c46038c6295327a60e4c8a905c73b1bc9467e6ec8de4a2a317648f8418fa6d6063a55ac5ed0c95280e2bf920a924b01fc9d1492381ae133c9e146b1868601fc35848058c261cfe06b84cf25690abe2f193ae831f) (q (ReplayFast.packedGroup 6 0x511c9e4466389b6198a253c43704da0bcc8ac8b7685e72ae4239843704da2f0c3098a170ae20bcc5e284a70baa09743ae80d1270e2ddc26b845a894f10dc1368bc30c26285c2b882c318a2511c5d49425178e2e5c26f84a69a7722ac23f8b9698a32ae421b826d05e62e9e5e2938716ed2ae621b826d1786184c50b857105e62f1491c8b96896313bc2b2443784ca12c450d8575086e511c5d68d3b05862e6ca128bd109be129c2648b4e928b184c264941a92374fbc28244b18ada12c4276891b0bc24d7c21b944726de268c2f0856d09da4d7c21084df22e2264248dc437288e0b0ca12891a8da313e498444b185e610dca238baf173a1084a128ab8894f108436886470e7a0b2ca0884a6886f10dc50d857522e650945e885e127e6154c4d9443798a210dc276856d22e650945d385e1128a12c4263856d0c261afc8db87371f9512c62b684ed26a510de62884ed0ada45cc25885e126be266c2b6861318ee131c21b4945a6be266a258cc5122e650945bf84b112893146628919982564eca628d42522e631448cc8ba70ada13b48eb4ba78ada184c5bf8a1f09621afc8db8737174d46668b994250ada3144a019198886f10dc5b654038ada13b42f0935f133610dc99551998962323a628d42509da15b48b982c302560adc8cc82cb03d631441f991d78bc24d7c6afd40313350fce1f98b7e98a3135462885e123ad31465698b9f0bca357a236c75722aa108426f846d0dde03ac6285403890a21025b8c4df16e14f7623f88b2a79f154c4db49ad8aea26b25b8c7a30f421d7c8aa8b71094d1f062f087c0a3af18043d187a10f0e455463391d70792136c25f4d5f9abe500c9c753cda79e31da9dcd1e1194926b635f89998e6e46dc13a826f01a216cca25845e928b4e5c2a982c3135a25144cc517385e609b45e282f322e64ee49e5c4cd16a14ee61798bcf145245cc9dc8b50a6cf1b643874a298aea15b4514517385e62df28acc4cd16952e9e2ba8275279a323a38acba7081d19c60c391ee887b1c5433844398a8a154c4d84437887a10dc21c91589f97329421d8274940315d42b68a008f97121423b88948f8f505c37547bb86860cfc57146618f761dc2179d3dd04da0bcc5e18a170ae2184c5658b4b0cc22ea426489af049a50248b942f385e6286c3308575175a2d3c264942517a22e6c9b382cb0c8d0bce9ee82f2896312c45bf42f38cc215b4161942504ca17c49b382cb2796246c7e582f309922ce42f4842109be1bbc3e287c70f9647443a48713289a2202179c6610586509413285f126ce0b2c7e584b30ada4f2c5068605135251541268ca50e220bca7e5c91b0ada184c3d986c122aa1c2c3868d3128ae191c59c8fcb194a2d9419d860515fd515e5a08bab1f961a4c6528b6d0916515248dc56d0c262ec45cf93cf16a610843d983cd237e246a9e5d3cb28ad51661e6938ca89b0bd413a944d01f211b248dc4ab12364ce2a2bcad31586191c55e545596820cec5825453932213244d45451891e47caa23c427288d513e088816ca89b041c13a53738d7e1d743a79372a8970cc4284544989da1592330c661288f04ac16191b91979252630989488cc3109c3304df1a3c237c2a22c6150c262ed26e6c6c109da3732a21cd2d04e1480e51083e2a383480c2b14b578a8e34924a2c3cd06864bec8e0875102221cb44a2919893e327c45ab5441a5420f02a1fcbff06f150f61a192fb2702142aa1dc0d51bb133be6778762a86f05bca19c03d01c947a62878047037d11e68f48aff08f221d28abc60122ae1912a18c57f09b62ad2a13c70f1051505e8df84a6a3d311d42418894a35318543098b468cc304ac26a82c30cc1467e9838ecb84fa0ad2683c01f004610c2553c0d5233d09b6a12826c8cc3175421793d7003647a2136c2c30cc209b4a1a8d0717a2184c5534d07a86a198413682c30c222a9e30e857928262a9c262825d1d9519860958d3b022209b4a0b94350966188c35f86d10dea1d3c39e86611a0e17c48dd84732352227ca0ac0d504e946a620e915b088203544404d0796da2cb48ad842116c9198669d84b3286a1b4439e8b7b175a2f4420e91a884db19841364c998c22184c5ee466189aa341a136c26d0cc12ae65a88bd327c245c2136c26d282e12cca0a8d3b282e2db464c8b8c92ff1214159426d84da25fca128ab89933179464c542189b6193a55cc265282e12cc30a94350da21cf455c841d0586509c1e6915b022246640f58cdb0b665082a16c5792115508616193d700361d740689421154d509e5a9932b26db11dc59c4ab995722f428d4d36d094d2ae6a0b84b3286a4de4995497fa82e27a430a84b305862cb436887b30d7e1cf438591b712fe2dfca0093ff022207ac55c497fa82e2dec1e682c3265e2de42bc92cd21160d541a69427235204449c1915a896712cc4bf542386622cce2bc851693d327a42bb856f140127a6599857113d15086318942084db09b4330c2650cc1508604681708cc34f94a0c94230da21cf4a0b82c316a250ac5d78bcf22b604442bc8aa684db1984136532d883a456a8d3c01b00460d6a330cd270af206dc100426d858609b43304d3b8c2a184c5d64ab992fe50cc5968b6d16f650e41e6932c8cc315e4330497f965a13245b646618cc2505ca1e8a2b12fd2a9ea1891a70a211cce2ed8d3a8cc3) (ReplayFast.packedGroup 6 0xfdc20854e389e650b496691e7008e502c0ec81bea9c3174490884c0a993186ca6454dfa2a61162270c4e10d851f2639187c8a4a70b1492954dd89a24c4aa6dc57b23e152be23b94af1961536613580c50049451620083fb08124512a6bc4a11f9d53565ea8b5f8ae62d7a089c04b02254c960c79325040d47a601580b7026e029c08d91e900bd534e2328f72a457101491554d187fe0c5c1b354cf87564bb2a66c0b702352fa61cc83eb17d11a260158688a99710ec1a34f21820a03fc790530d89a64c32a64c4d5146950861659420a98f15cc3cf54c5814e03bc0158c468d5b1ab40a154c38256530616182b6a97f327413642a984be0aa20c9c0a703264a3c02f54bd8706447a8d9c4d7236552ee1a8926ea323464497f54b9899e111aa5bc0fb01f23932a5ac61704be1962a59d1d10c2e097c32c86cf098a45f26e0cdc10bf908960b18224a96315ec12c859ca95f1e8c3a691aca95b17dc17985d305314a5e2be92970a2952ae2bc94a986a2465aa53c53503b53fd61fc8ff4a93303e47b94c0b89b6302a8b9c56d22e551262b69448a50f186494351db8ada476a094c4d5025137462be9498952f184454b4d1d89a63472503c61b1ba2281c8d0809c8f6b03f43da4795848e1e52928c04d24a131c61ca802d00bd30b607f8ff50712464c6388013000630b2a52c4c90d7d50ee6f2825f2875528e8d580c28ce319c435254a181ae4adaa4fc04506b547668ec86ad256d527612f80d32281510ea219462a9373d3c73680fb1f35523669382db042e0c2aa39c5c70b92033aa32c4f5069e143a9ccd4730a2d1c76263871c9c3f041407c8e1ea3d348a433345338a66175a7f9caf3099a2b8a179c5f70a7d0b4e8f4857905e6422c0dd82d3259a0d5c1a784d71fe64e6422a9382a7330b2435dc6bb02e10bce8f48ff305924e64179948d03760b4c0de84d728c90bce17991e905920b4c2bc8ff309ae0d3ca4c8357004a036c0b880c5053a05fc0ed828ea93313dc0dd8510a7330b4c26b939885a747a42bc9497211606ec0de84f3259a0bcc7f985db19ae33fc036829d092e0d6c18e85191a7e081c9d38417211e439c78290ef21ba39b43b283e705a62ba40f88a42a92f15e4a47549587be02729ccd1e90af24e62a49c4f718a95246012812704d5523e20b85910b3552362bc82310a2a13dc10351c5859e4714955548b89922bb2a44c1ef0421484e12d94089e773cec71f92131c15521e0f792ab290b48042b2534f84be4d3a54bc6170c262a5aa41c6170f3d52060c084c0a8fb29dc2648a5894bb15dc2b88a5ca8ef15dc2b88aaea7970b3ca1750d7a7962df2863d0c721aa190486b546d96fe13345a9502f830e0ada777d0391dde082c817534f859e0aa2094c129269d0a9e0f782a6a3d347a4a08546b962615344c151e985e6096a62ac5790a210bce1638ff30af2176c17984d723e247a412c8c551c9147a62bc84d7033647a29f7cb3707c52a3e0188a8ea3d3176c16386370b9651f48f4851485e70b1c2bc85db28ee0bcc31b849709c651b28f4c2c702de05cca34876a90af15e4a3542f383360bca0d5c5d3035647a2179d477058e3fcc2bc82f310ae096462ac1bb10c7081c1174857a74e51dc00f8d4d28ee0bcc26a8ff302d204440be84e3082e0f7c24b8e1310ae31549f7485790c622fc42b908383de4d6a62ac5790b3615fc9a992f8803f007c62a42f3858e0bcc12c82db06153a468418e9103ba42e2179c4c505e551fe023850ea8fb05bc0b99469017e05fc022809d063e0092a3dca4b09022982a3cc3e109ea0c7c28a5477a8ee15e48458590a8ef15e4714c4170b35384e7148f451c2603fc793547580161ba27b9c0b501e1392612c82329c53392471481051ee5392607c80fb1c91302e2008c0aa8e70d6c27a8510a8e30964103822aa8df50d499541f78abe07daa36d3a70cf951ae12c9408a8d3008c0bf81a3834602729f7c9b716324fbc459805b1d21519e14a8183052150a626b9428a8cb454ca1454618b9a18daa26d3e1175d3fcea268ff30af2518401f81bf09ee143a5eecbdd1459518e16782f4a8ab5154a174837854620daa26cff30af2513428b54619fe62ccaa2ec4d528b9517e86590f30c8243daa2ec42f0252516e1ee84c0a8af049425e54559bea1c3aa26c2212811463e0f7918ea7cf4f9c322544b8bee505c2eb54478056017aa12c55f07a948fe72a923f204d2f765ee81ef1531506e1c383a11cd13fce7f98c26a82f099ca0b4ca39fae4dbc8478ca32195505e13480249fe73fcc11094118af2502620b85a0a2af17848ab5403a142443c1518fe6a5f3178497c4ff380823fca9f7cbd1152b2d4c1e68bb095232a542c08a909fe70b242bc85db0a22172c27a8ff2a15339c485481dd20f14e1e21084df23914e0e26b9153004a036c22d4a69a55629a29bcc5d505214dbe86590a705e23ff29afcb6509be2db29a9c89f2613137c44a46a180a21a82061c04501c9030606080c30bad399e984906503c2399a8c7d2ab059e463a9a7c42f09794c260ef81e31cbd48e69a79284a3af4de45bd51b9878a4e840335047853a0a3a820d02d208e157c820517389da158a236c5e908d945664f8932a9f9717dc29d4b8b8c22184c5c54c518dea4e0a55cc2c3024646e2253d4170f6510de432874284db09b421b82f3094e)))) (q (q (ReplayFast.packedGroup 6 0x176412c83dd04620fac2c2c29d1af908c62ec829d1b01039e01e80e6833f09640cf80a7013e33049398c16833f2fdc0cf8d330bba096410482210462261c66c8c330b0a1dfc09a813f262a31924c3c2171bae1e5e2ed85dd0f07011c1af463f84b208c20cfc19f0443096411082318bb24e120cfc259033e08c40168d330c5a18bc2ee863f1876306c1ca82170b0a375c02f866f0e0e1e2c61e8653186e0f8c24c84b7182605bc8f493151819194e1f294e48c7f34cc12c820917ee17649c2802d0bba161402f877f0cce04d409f9275262a021463445858bba04146a68c5c8463176414e8cce833f012c12c8585033e330466c9273042e00b46eb8cc70b2e33c41208c1719b2165c678820907ba337c20183eb0c7d067e2c28bf70b2e34cc2de85b904b215ec104819f0a3214ec29c86710ca60dbc1d882311a1236cc93981a71886042c61980430efe04fc6324231809600b41188219044233e468f8d1504824ea40858d111f8e017a118c5d90462069c621804307ba0a7462e8d871b0230ac082802d027e2fa2118c0530c5e17741048d150462306c08581af0efe009409a80e30091194e2ed85c10c5e0dc43418023003a071468f8d091a22194c10c8207183628ec17383eb1a2e34143208aec8ca7347c2ed85dd19f209049d48d11062a157c58e8af906860f520cfc04b0ca636740ed8dad0046067c67c85971a3e090403a820907ba34442af84032521194e2c28bf70b2e09643299273042e375c4ca8373130e36e46f98d411ab6372c18984070f06148c3cb49878bb617646038b25130e154c58d49958b2e2fdc2c28653042e09649398dd7009608241ee89951b7237cc6208ddb1a8200b41f58403257526562ec89951b7635146228ddf03c23d141f589b10a8a265a4cac995136207846978c211a4634dc120831507d650924cac04b180e147c1d88d3d1842348c69b810b1c3e09047e346538bb6177468d8d1f19ea342428f81e11372267c1a189948b0b2fdc2cb85db0b7a16e42ee8359075614e42c281db26c2346c68f8d0d19ea09140f086528b0b176c2ee801b0b09363e12281e10f3934ce2ec8259053a176c98e8d0098bb176414e8c5c97cb02ac5f24c07980e147c2908dce980f351428e8d3297ef363c6038bf706f6176c2ee83591b61363e1bd8416980f176412c829d180e0e6c6c74c0784b2301c5f8c5d9053a2fc26ebc023003a375a603c37b00dd2fde1bd8bf707260e540378c0697ef0dec2ed85dd06b20dec6dc83a100de2fda72ac01306cd2486822902703c23952419c83301aa248272ece67215138f67f78e3d1c9925d64ba88409c6f3fa40f08e3692eb25d40c688ca9c9f39747968e4eaa8715cc4ec55418ae61b3aa87c38906fa3a0a67fccff06b14efe06b93bf0eb925162b78944a63313cc2c785f3263214e2a21c41b08ee1102798c0d72a1d36be6d78f30a617034c98551c1879a15bc8e084a4a6334b342bc94cf0b35482e2e485d30a71444e12f94429f830e3c8894f2b831a034c79c4ee59dca3caa76ecedd1f8204f479a5025831a034c79a4f2d83c2078c8124e8d8a423a32780c56f24153b7e09e8ede9dc73b8c7804ed79dae3cb2982c5c92631394e982859a9c9f394c727553f81721e02519c31707fe0e041f58a3306d1395e302835e83a7014405281d29c5f395c71782a31ca154f62a98e87259154ee2bd8a349eab135c1639286940b184c2b784d10d9d16a68ed8a050ef616a47aa55398c42246e2a9891aaa6f29dc26588ecaa6b23ec2658ac2aa6713444764f518afa0d5c7a85531811608c2a97c93b09962eb2a96c1a7294d49e63b992790b66141aa95c573123554a62d9826e8eb71c7c3ad55278b0a071261acc3529a1549696b82aeaa4715d448d5521a4ea32d2a8fc66500b9547661a8062aa370eac6dc551989d63752638c0ab18e125262b68948aa2f121445655158aa62e5aa89d353116554462fb8298855b097c0f782ac8eb305ec0ba8758aa1f133c3ae503d8bba12d61648c0486570cac25a83e2a05f03040124a418036290256cc57d0a2128ee0c0902e93a3274456c81ef147540ae2ed81610afa309a72ece5d2056077481e550d8c6218cc0b753f38bc215d49f9550b8bba186c2698636a3872ad40c391c2aa1318c431a822ea9bf135ca6f550783460c7c04e55058bc22812330c4c7083a13b41a192ff079a1982a80c04508b13b562108dee8dcf54043738ed4aa07135c22f5501827e3b52768c13f026e3b42a7fc24303a94de62e39378a4d3067c1004653880e194a7e2c46729313d16016831507d649a479fc09f00c13cde19d92fe9e5b3cb475a4ee19dc23aa2799c371003a01aa798cebb1e6604e47a24f2d9e7e04e47984ee19e5a04e479b4ed59dc204dc76a46e7827a3f120cbc1970d721b9a92cd259021603fc7cd54fd83b60a0c0d954fb80520202a7cc0b901e153de05c811aa9eb0b1c0b754f389320f6a0c9c0ff03253ca607f8f289e430c5c1ff83689c3f00a402f4e099e42387c70454f1a4821e12a77c07500e63b4a376c6ed0cf153b601c81c5037e53ae2be850ea9d302bc0ca53f182ee05b262cc03701c900561928378801f31641b4800f002a071a393cad3127e063445945878e4e161a0b5c57b02d5246e9f885a512354fc69f885fea6ef035c2679376a9cf02a41288060a9cb) (ReplayFast.packedGroup 6 0x1560028eb9015e10540808584800b00141b5400f98ba37da002cebf00063aa40f0800f014e3a940bb817502f23a847518eb100aa06c40e7869723260014904866b05061464a7f4055801e02a475680550b2e3b02007c6e500063aa40f081c71d6a14841c7800f04863ac43c78369048b483403241c780063aa40f086e5048a3adc03b8795038e1e3c75882430f2614641bb478f82f2060c75280ff1d41071e1228eb700ee000c75481e10a823af437281c71d8208ec75d878f1a6a1e9e6268eb28f1f000c754804f0cca1e3c6c2423b80063aa40f085411d7a0e8c11d4795848a3adc03b80031d5207842a08ebd0dca0dec1d88ebb00ae08ee0328665251a48dc6bc8eb1030605fc7508465047509160018ea903c21b94341837b07620eac759802d048a3b04384878f846e3422384c05700063aa4027923100e63a8c0be8c20848b07841228c24836b06d410346e580063aa40f080970a823af4202840119e23ad22a0c0031d5206140c3817b1d423ac42a08ea48d87005475b46bd8c621682350c53517f10dae60d8df686d3060c0bf81871d42352496f8ebc8507017403180ab07360e3c75c8eb322f63ad20d8c17702ea3a8435e8ea2800f05e40c1817f1d4a340475040039866306c1b48ec11d42001c6fb80550362029c0018ebb050635dc8c9866b00ca0e8c75f43699d42343441b94a71d6a306c6fb80ff1d4a05d40bd8d491d7a273434c87291a1a076ca5385191d6a3afc202838f0d8506c675281791d6205ec75e81751d4606c40ed88370a323b0435e86970dca1e520d8cea502f23ac40ba8ea3000e06c40d787091d55000e6fb80ff00063b0468688368477352407840039bee03fc05386a106d6000400192511d4e08ec12083691d5a33d4755436b81fe001c053836b00ba002c6d3436b80aa012c00380a70f4e48c4751824702fe3ac2141cdf71d76015c2328ebd0f1e3afa003c00718663a82003cc1b1bee001c02a80ff00b63b047528ea702ea05ec0d38d9d1a923af4a5385191d6a27342348405023f1a64394836a800f3afc6fb8c0f181a1e3c0f18ebd1d4e3abc756828104fa09e41418ea11d62001c75281751b2e3a8c6a482170d7a3aac34882a32452489408f8eb70932480a41bc1db1d7e529c75a8519183637dc1c7878f1d7a10146198ea108d21b0c8ca80f28f1f06140c3817b1d42001c7524709857a20da02bcebb1aa6042c0bb8ea480ab3afc02b8ea502ee354c02a8eae80af042c7578ebb00ab1a8402b8ea900aa0a0475046a1880e0ff42018eb51d723adc2c5c3b10d05015e28f81e1048a015c75081771d4a029c612837b071e0e6c75a92ed1d65015e12280ff1d4a05ec0bc8ebd1d62075436287090f29015607f8ea502f23ac40bd8ebd0c82102475780eb1aa615fc026858b0156015c75c8ebf0ca21a84617878f24c61b0c02a898907623ad2361c46906d5162e0bc8eb1048e05ec75e8641081205d475180730d8607e498b87090b1614646d692c31d5530be0bc8eb1048e05ec75e86410812162c350cc0f181a146461794fc86d33afc003cdf7014e3ac46078c0d18da3b047538eaf034e3674a96828304f214642968eb50bae0e3c3508ebd03023a8c6a4879b1b561a648c98eb30e5219ac61d805f085e001c1b483ff1a9534063cd8ea298db37dc0538c6d1d46060475e84091a023ac40258c0f181a3a9c75781a70d42367414182791d6a14bc2eb80cd18763acc69a8dab28ea1992350c0a7071e11a420286a1185a091c11c8eb91d8234262cb8eac98db34046fb8d091d6a101c6364d0d834e3a9a684c0b91a0237dc63683fd08063ae475b83251bee36ac75983ab06e131b605c807318d93406120824704763aac7588ead1d4e33d61738d68838f012c122851f038e1ba4002951e99e34ea475b4ccf8156044a666c53506f1105620a87070d31331e0bb828e99473aec649c3b51e6531fe0268c7f24ce493c94a801103ad31fe005800d1c4d31a6903806098cb0fec8bf4c5d89c63a9a622c2390dd1310e03a823f24cd310690381d4987b0c948ba4c3b8646350a61bc5211d7d30ce1408eae985f17542e38c0f181a146428e943f1d690cae195818e98570ebc8f54c258a3e363c16cc001001a0b62610cea11aa6483a34ac69506d5306e9508ea6849f33341544197849e0bc40cb4c17a85e304e696826e97e3184c5f849f98aea15cc4fc4c07890a2dda373c6e71e5d236e7fe8e3f02063daa0a9c1530c6d213642680d301aa236a426c84d01ae20aa5fbc4d528ad2fc630a861714f92efe6aa8f5a932b26547b283eb1d7126561f783e51d6d261e7778ca28feb02ac3fa86528f2f0c4c69c463fa94e14d48f1419f833e09645f882590bb20a749508d008b0b119c079441587f20e1420a4231816a4942110c5d90bba12420cfcbf7044209644c38231044218fc10b8dd7033e34cc12c82090f2e26541f785d90b09265605585d90bba26546494231844218fc10b8dd70bb617743c18230932f027c649423197ee088431f82171bae067c1188c3b132e0f7461b49978b2e311410b8c250abe311431685b90b7e05d40bc817b182612f43268c2f187a19042508bbe84630964699819f0c7e265c104809f0462324a4cbc5d90bba265614e8d4d18ba03ec0bb8c7e8463088412c8231130f176414e8c2a8463088431f82171bae)) (q (ReplayFast.packedGroup 6 0x15ec81e4d3d83b6367427b85109a6f163c9904d339eaa0b4a454c57b04b222a47244d2f878e23541e24d2388324d543e14d1f86a61172388d31f0e2220a268bc0d1289d34362ed92608f4f0b143d34d0981ae52e2354c6a906620abc3d194b30f4134062828ee7256d33d62b6857513a533c603f84d122c20852651c5f505da0a42649c23304520b04103447988f22bcc446847d16c93226161812b27ad31fe9e38d24985b06cc14a4c299fe23e0c07f8e5e8ea71d4c3274b2187f21042376c031068e1bb40414a1f8d82188c38686f5143d2a562ba877323a2287ea948504930b4bcc65844b18b0212c2493c5370a7522a60e081c50af64bf2419c41b0bca3702410c3f918591d8e08389be8ec304148f4475b8ba609a4133918724dd1d4e0bd83088e9304cc0c084ba8e7339f41f38e7a8c773b147cf45ab8b5618ec4c9472b841640b2344cbff06e118ee6d185ab067226122d5d3111b45150e41980d701a62242281c4cf268508ee10b823a8913101423183670eb6122226ec399081b150c947800a87eb02dc34443f18802353a1bac6bf0b56140a19ec5730ade2f5a076c2c50c7501e65cf8b53164201e45e9848b163101e65e8893f09a61124262862708e617741bd807907e212545d8837b079a10841fa84dd179a0d9407684ab0222045454585f104ca4ecc4938727033a30cc806833397fe0dd2076c5eb06ca13bc41188210ade1d843b1872b0e921d4c396846f0ac6159c0768241136e016c2a783a5074e14a4199833d081a4b521fac4211daa1d843a491c917990fc623988a92a2622f42108ed527ee472203ccbd1127e114426984c50c6215bc8cb8a95178e0cec39c83f107ea102c03c807f143e30840ce83df0e4e30a239cc4ed0e721cdc79b8555136d2c865e884d3127e2c845a995131152322444e4b2196a615bc2628473261526264c48553164131b6393819d1ff9283e2bb8573141d31965a4857714293176a268bd2981f303c13a4c478af6466a61bc4e7030e1a92619c32d07c130be2b9856d168d30962b68dcc98474ecc69382db018a36b414c4c218af609642d04b9586864bfa5c8cb950bca178c3388b90918306344604c1b859205b2607cee70a0d3036069875c980b05f45f9d3072a212dc62bd85a09477008400e80de91b74c0446d848516c92736a8b8b7891b74c045ce47cb8f9622c241bc0a71b551fd6a4d87f51e46042471047f5820603f470547cb8f9622323e1c5c70baa0a4a3d3c259060d1e760be82928f2b496446d42ad84be15b415681ef042604f41394447a48a111a3c9c57700fe1344975420f841e0f44137478f8afa1452384c42116e11b9634580d88d2b0b0c34a46c38afe52c221fc477087d1a5e26b845b076e540a21fc41b0686133421f4695947632f231dc57b2a1516169e78bc68a830b0c30e85dd180914de2e985c5052114ce163830a882b00dc5fa4373811a0dae00e83dc86d302bc5f942d9834e30ea141c37b0d0508f601683950fe906ce0d981da847700e497741f7876e105a0e7c4b707c5015e06580cd00ad071e16c879c81eb081c916820080af14bc29b85d680ab03d48ca94d0809f14b4299400fa45a4c1c15e400b814e042c02f4005848207da001c36b0006001475c800f1d6a0e7c1ca87a71d75001e1da86828007001475c8003001e3ad41fb8cf08007001475c80571d4a002c6fb80031d62060c0bf81871d42352475e8007009e3aec23280f1038e1a62027c00b1bee003c6498eb4800f003c75a81011945000e0028eb900aa001c0058df7039e015c75280031d52013c121823b1d4206146328ebc8477000c754804f000a3ae402a81cf0486499c94a800f1d6a075c0088c9324a2040475d41cf800a3ae402a800f1d6a000c754807700e6026475b8ea3064a05f40c08ea11d7a31fc2328371076a3aea005c0571d4a001475c8055039e01cc000800b1d4605f475080ff188e4a220e7c0571d4a001475c8055000e000c7548ebf03c215043ce8ebd04863ac43c780650cde071e383878a80af001475c8055000e000c7548c1b02ea05e46fb8ea31d6201cc121879d03c23afa02ac0ab06d5001e28c800f1d6a001c6fb8057075e3acc02a800f1d6a00540028eb900063aa40278995081e1d04374823d046e3a9c7558ead0352085c1004057801e0ddc75a40078a32003c75a80051d72000c754804f000e015c1b98d19063a3adc03b8d551845001e0018ea904860734758878f048a001a02bc51900063aa40e38ebb00ae3afc0f0823b00021c220e3c00f1d6a000c75483ad1d7e3acc0f0802d0226015603b86c2801f001475c80031d52013c0078ea1030605f40c281771d623a8c75e8ea5048601cc05780551bee0e24632405580aa01ba0d8c37d172501560028eb9001e3a840be8ea300e6000c754804f02ee3a9405781831d62090c0c28ebd06f63192007c0051d720fe40018ea9009e015475d81b11d4a02bc00784691d7a061c0c08eb11d463524121807324ce494493180ff1bee01bc1bd83bb1d7e1f0c759400f838e001475c81b11d4a0fe4057800f06f61a52007c0051d7206c475283f9015e30b400741c7800630dc75441b1800a3ae41fc80031d52306c0ba817b02f237dc7518ebd1d6202ac234863a80ab001475c83f900063aa423380551d4a306c0ba81791bee3a8c75880ab0c75) (q (ReplayFast.packedGroup 6 0x152469244a59fe645bc5808ae5254a106c5018dbc854b169c2ec82a51a86169c5888ff322de10d4252841b275a25f43388a1f0a922c4a2d3d3a71fe62c445238adf0ae60d0c2d34a4788362b8c7f993a722de4eb2501c56f163926069a08de4928b063417b4815868621c2252cadf1606129457e4737891e1a4a330caff08362c542b686608e3b0d0c48242a5a8a20a92330c7bb22de4f446db464ba5662bfa152caf3054a2c4432593a70f7610d42d3d16f1b6e169c63b8b16886b15cc2b68ae8854b2c441528ff3274e1eec21a42a5854a2c4426a86190af60b2431b8359274e12343dd8db2886b27742ba916f0d7e36dc67987370869197e0c680d30cbd192e267890a8bf74aac773931e8b6f131c20e80d51bb2249228dcd37162510fe2ba9542854b0a945708a4315ba2b94574856d098e10fa08fd31f049a047c3bd443fa2de1e7a152c2a50a362bc457a8af9087e3c8c1e684c90c962ad228dc2a50a3616dc2fd8671161117ee2db8b0b068613344c08549129116de1a185732439146e583841d0a3647bc26d91711639146e583841d099a2c6c58e84ef0a363c8c55a451b879a15bc8b78a02854b0a9456e8ae1098e2b945758ae90ada489490c855312f910fe2108aee854b45bc1528b0715e22c342b984cd0d7e1d3c21f8afc854b1c7426488150ae60a9457d8a470ce22bda152c671083a45bc2db85fb164e2c9427683cd0ae6132466d9393128a0a9428d916a8c9715fc9c945fb8ae645bc2fd8d448b6f10741a18573099245bc58f83cd09da19848ed8a4d09b61dc4386857f0c9646fc38585df265a159c15285b6963f45bca8c8b22949b0f346874a47a2de549240ac4c90e3a45bc57a8b1f083a2c742b783cd128a45c426d91ef1636178c277881519911d460c3864a8e3b29345288a49148a0d0c2b98a470e3912961e684c9068610748f9847325f61d443a5872d237e45cca1884a4a44b179456f40b18162364a2fdc4ed079a10741a184cd1b6e25244a293390bf6205290cd16f2432321a90ed3d10e39486623b8adea233178c96c4fdfa24644642508fdea2df184c58a4a47948e11dc5224fcb8c2a45ba6fcc1d91f951ce639c8df89b83168c2d68dc09e0f03548924997a1d2265c7834ff5a3263fd255dc4851575483e171829899c3134c6704e379c6e3fb2906c2c3253948261fc8366a40f15f481e51e9859208aa8f1c56f25b1471e30a94a4a33713ac60751918ae613ac8c8513388aa030a156c7710ef61bdc36f86f5055938867108e99297a44ca710d2d31c423a2a8bfcdad264545ee26b8460996f17142e3848b196d45862ee80c1089e354a772c4f7034e1442687d1db1a1e45ca767cecf1dc93b76498892909be24fa767cedd027e04dc76750019e1204fc800411f8dbe387a079c467023e03ca76cc07100ee3b627d8cfff1e0e04e47ec4fa985820ad202ac46900a91f2e46d87ca9f473ec47d184011f513ec620283ff1f611c1696182a30e0a48a408e50a9854628fa817c61b0bae40b6217842d00493b1601c81c509e653b202bc36f00ae009275ac5d11d6918ee762863b1d920fbc7d6411f880e047a7f7c03f03893f1e30886171531322e2b98c8a848b040c12280f096ab2b9c598833f16a9094605481e304a230fa283c4eb0a0d252e16f88d3857e0ad2467c94b11a61514467494b8a92154c4a54f6b806e40ba7b2c17b0c9d3d6e0be816880bb00ac053810500b93be61c18ef89e8b121c58b4ef9972600b4a8e4eb980ea01c477c4ba58afa3ae46e89186972b13341a18ba5172928a62e485d30a75288e5148a230ae22f5279fd2ab1e7315249f44f37940e3cbe1ee8a3b26653cb62a384eb1e6d3c8e26d91708a0f15242834ed58a92369a760c2c912793afe8dd84731d6d3af614e8ffc9d7723b4472c0d310b9216647280d310b13ae675c850e953f3aec2a98557153d3aee9d289769d7332a40de85168f8f04543e392b69d6f49146f44ead81a63ab275ac0cf0da13ace30b93129c033d1c70081e31e713ac67a394b71ee93abe12f8da69d5b06348894eab890a2cb2754cb770ada2dea5b0c56d16c13a9e9bb88e68df71bec9a748f191e2035c5324243848608fc8314c2d853a30b2752cacf127606344574ea3826e518a724c5c90b823922750c5c91c93173c2ea81b49c7f174c2e4853b050e1932713c7490981032e065813288d7108426f846a80f3135c03c4c2384d2308a26ec02d09b938861c3950e9c3f15c4a444e0b89923b526fbc55325e9326e2678c9a9af707746bd45bd87fe49f2199c5bd066506c61fc81b09be7027c70f416b84b205aa6f8c0291e7d376e07e94d29baf118c9154d79826e5332650c57b1af1281e2698ca08d3f0ef4034460f80e253ba2e1c5cb0b8614e4312859b076614ec30c861b07be02740c184e70cfe0d8c34f8a072432183c2af83b10cfa4b142c44dcd8af651c23dac0b50f6936ee16194909b630b142784da78ada37c26d1c5e527a9344e2678d129b1f0b14a464d858ae237c26c0c573287935f62ba82129af30b147244d7784ce4f8a6adc4d52745355618e832708bd354e02191c697c702845f1443788020f941e984370d09353e10594fa8f2f0e043cb4d4b8b8e48721e7c641079d0cce2e285d30b960cca6a4c0dd01b61b426a2c545164526864d085531705350e26a94be9a83) (ReplayFast.packedGroup 6 0x17dc1b783b307620eac68e91a10b5648543628837085a1dd414980cb03111dd60be80f7004a2c1c3ba8f4d124e424473790cd25c23f6408482a310c1249ea8980d31db91dd6a0280d10eea00f44938965041225b4a8989971cdd25b623f9041173525964f892b4924f4104a97483795f245ea362c19d02ee2c0414943fd8bee249a129c2530b3d0f1697c824189be261453b41d3930a29b2024c08f03820122077c0ef09b604a42fb85f903a61f2c24882410ba60a2c13c82871f3605ec0c08fd700e602e41e290ef237209e47fe80af050e432c1458f9b06de18fca0b90f707fa091c928879501f200dc7a743c58d4a0f1429c857f0b2e4be49b7897a878b3ff47cd83b3075639b43ca883721a509062fc80ef0bee061c58f41d381de071e2fc8187030a411a0d0c96d12e6455c1678a6f0aa62592077d1ef134e17e43e586010f5a1c4c3d0875709220a7487981c721de0fec6c381290a32068407782651d420a2c143908f1f36432c03a823f009a090431f83c52742437490294171e0a0c440e94241a19643cc87783fb0b3e43dca2f8249079e25ec05782f681df362c6c385f701de18fc1df93a106460d7a077c5f71b16361c2c385d70832076487790f306f614e41b1836f04820a340bc8f9b1ffa1e2c3a2924b01de3d3c0608f6b01860f1a2c3c52f237106862fc8491053a071c3e590ef1b0e43cc094837b0bee146483a946704ca3a8484781a10d8a1c1c3c58ffd02f2331a2afc6330b3910b6a2f8c6c87d302e441b4241a3de269c2fb829328be03ac237896c838f47bc4d385f90f9618043d1874d09220a74879812906f617dc5238587038e076490a908f0482164c2cb863f21ba0fa414582871f36432c234896d12e60b3c53643e98bf21f2c248829d1b16361c87985d70832457c7eb83e9085a0f7425f8635098a1354115915918d90fa66c58d87240612cca8990e7124a12841ead35f16e909066c4851921ee14e412093a90756439c869855f062a26841ea84cd07d231da0e3c37b0bee146429d82f320ea165c1d993a9214e39b472e90e7015208dc20081c68b0f14642e984f907ba439c2008a4d242a14bc296908f21ba43dc120855f0b0e3c82526c5f728cd291e2fb8a4705ce16aa523c26528cd094e129804f137718ac2d049a78bc2269a2d5c2650b5525ce4b98553157d25ee4bd855315ad269e2f2896d9746154c4d344939976154456e4129892625b42bf858f131204a42ea89bb09b6139c97c84d3030211cc22c93b1098126ee094825d12da163c4c485e10afe124c4dd847325f22bd450384d322820344999412992da163c4c4857f0252136c24392f8937725b42c7857f092626245238af525f22c0c3548b1b149925b624985dd153e26ec2ea82651452482c14382790d061a94750896d09ce2c94a40496d9312281c57a90cd25c20b3c527855712d926ee24985f70bf212542ee85f9053a121c4dd8d8b16461a2429c4b2389ae17446a4845a825347bc24985dd0bf20a7424a8487164626ec6c58af509ae04a42138d1d163a2f6a592c6311c512c8e2fc829d092a121c8794b1f853a2c2e0c2829295eb2624242879d8aae15444d745ab8f3a003a115c22b1fde08ba249c5f9274e124c2d54ae589ae037422f80410d7618cc16491fe937706747fe89750aa6155c58849899312155c2a889ba8b570d642fc829d21a616ac2a9855710ee2b945858af4963b540422d448189022c4458dc55313052c364f886ce8903155c2a8848113392c2e266897e9613354c22f4b07a7ba2e7a581c55118e510d6455843515052c0626b85d5282e0d4c6564afd81b6354a57dc57719e11f1e26587c68edf4aac696876e95f303749c14af785d24832577c1d905e52bae2ee861b084e35dca818353069651740124ae38c22184c5eb4a8d8c262a32551c8f509a22a6a46bc8d709a22762484caef15d62422550c111022a4c345824485960a137c57f4435890a3c1a08fc435239610d42f6811f12e30ba421fd36b04ca06140c0800f05310a960be8298823f0a9421a843f0bba2c4408f85ed0c32163c3528e3f22ce09f4571411f823e28bc55089711546097c76a411f823e292a579cc3723dd047e4c189dd1626047c58a4ae38d1214f221fc619054a35045888671149610fc5718b13130621d42b984eb0a922bca21fcadd22de531c4824435962e10fc21a851ba36206049d94435962210d4588843f10f62bdc4858a4b13ba146c58a84eb0a8a0ab42824af7a6420b8c15285dd0c32135c1638c190b4d21ee17191b102f6494a255c5dd236510fe21f84ab10f5280e6a0826c8d5310d45018ae48c9713ac2f186a8895710fc43b84ab0ae621c2255c91b107110fe21f8a9d031a04d40ce8f45092a3af20a2c145095510fe21f8add054a18646a0826d0c962c5a4efc1ef2891192e7a28a4b1bea1e8c325443f921618641528d4115f210fc57b89de95f33d146478b1695ef15dc5724af381a63402578c7710e165122577c4cb09a22b82575c4c912092b7e0f78c6695bb242c2688ae29573097c6c24ab583022ad217ec2fd1ec91ce639c8dfd07ca0fbc6fd4ab582fe193a526d16f15ca2c045838b1d099245b47054a47a69a281a330c17d27e1015605a805485bf0b7c0cd92531571169e0cd8532894b179496c42a595e6169c9e88ff30b4e0a9433084a492fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c0dc4293899a26420e9cd370371054e09793b28093054c024841682a700dc61081d319c227c401b8d37009226242f0861102a645ec24382530483099416d824083a7012420b81d282a701240a941d38092121c01b8c2113e2012469b898903a61314995425398ee24242ab8551119a210ca4e896883a700dc69b89891842074c1638c270d75074e4f884932655054e2fc8494809300dc69b804902a633842734153809200dc69b815319d6139a0a9c049006e34dc273845106960d4ca0b80490bee06240c094e081df32fc4c84049806e47bc170804919d65014077845d08c217543188635098a04344f8824102a6074a120d3b3180a349a0e9c461098a06e69958584821b494c090817703b25442077c037021a0b840248ceb07be02741a58353075603bc17981d9080d03be1a9810d009233ac8f79405006e0b842e8877508b6312c31a84c5115227c40e980ef02a704a423f879f10b9012601b810d05c217742fb83b1077a0edc67083df013a054c29c82f30b26165c0ec84ab037211248a98637058a01220dcc5dd08be175c13c82d082a704341db91ef08e600dc17085d108be18c431a84c500f213ec2e9803722b2048612c822b24a605d407a410d806e0b840908037184207042fb815319d60f7c04e81a108ba0efc23083c722f6175431892050b3618fc14c817702fa04320d0c5f706960d4ca0b840703b206e414c820302fa4eca0a9c12123de06846708037184227c41209405134e11cc9e681a10baa00dc6108ce113e211cc0a981d927ea32c43d1932b1bea51f2120c47308be13149958078834317742fb834b06a6112ca0b95070bad048601b82e10ba617448f781a10242117422f84730c6201e42cd852d02a504862e985f706a61b44090858703db03dc14c412186a60684239812083a713e427d85d31a4e0afca6c8bf282431b4407b80370da2174c6108eb5024203be8f780ee82a732c43d08153025103be4d3940513e203bc63b41a189d2174401b8c2123de134c9a48ceb15d6117c239833113e2269c54b81a1170e31da0d0c9f119621e8c3b981a118ed03be0778cba834318842848cba82a717dc0a941898bba186c21385d682a711b40794129aa2a268a086cecf1196154c49b40f38d622ea2077c55328a500de01b8187006e17e407780f30b1e269c14e85f709ce06140c0842709a60a4c260825d27624ccc1208d1c806f17e409480ef01e6163c4d3857f053a177401b82cb021a06240d081d9050e05e40bf81d322a60d4c9d083c108e61134902860122ae05a40a941d384a6013c12d836d240a4a842dd41a1831217e401b829d03064c6a0c4c5f7025203bc2fc80f3021a00dc165858f134e15fc14e836f0c7e060c14a8d4b1602505c0f684730c02455c0a9c7ad12f61c9c3d7410d806e0b2c2fc812901de03cc2c7857f053a17742fb85190b26165c0bc8183148e05fc98683df07d24c6c0ec852d050e04342eb915306a6054c23991570b09054e54b89a70afe0f0c9028ec5242e324c23089f1098a1ecc63b91550c8a2c1a086cd831b1a35fc655953f190100de07980ef0bba17dc0e981d90a5a00dc30d8427140e134c2eb826917ee0dac99840378bee04a407785f901e600dc14e81d30b5618fc0ec858f134e15fc0a9842922a61f0c3628353274203ac0be83c108e6113402992050c0206840b487a10f561d5c34e8d23078a544c393810c82a717dc09480ef0bf203cc01b81d3053a16ac31f852d0b1e15fc0a982930b9e0d8c2ee83bf27420d2ca2541538bba0a2c02786272a0e0db490b845e806f03bc01b842709a62fdc79b4037825203cc2c985f70bf203bc14e81d30b5618fc29683df013a00dc14987c302a60624362834b065d054e2ee80cb09ae054c34b403781e604a41ef809d0b2e164c0e981d90bee17e4077829d0b56081c31f858f0afe17740be828b02ee013c2149153006e0d8e23981a1078a161201bc353152e15fc2fc829d106e0f0c90280370072324c230898713e2131458387b312ca4554493928483a717e409480ef01e6163c4d3857f053a17742fb8291051e4de4991825d260a3a84075817d152e0d8c1b7930d282e0d4c0e981ed08e618040d087a30f4247443ab846f078a01e48be41ed86a625b41e341d386a6165c1d88b1d08ba131453a950901a227c43ae40f381e6061c2fc829d01e617dc0e9920b1615074e2fc829d07fa076409480ef0d4a269c07985c30bee0dbc2978407163e0d4c2ea825d09ce134c68e824108bd03ce21681d3025203bc2fc829d23de07b4143828d0596269c2fb817902fe4c341f485390ba203cc23983bd076e1f04430c0d1271d1f062398f3b08be544c3e0807881e74c341bd851910c2485c3ca95131f3a437c87c80f321e521862e88d1f1d691dd62e88d490d2d0fa61d983b107561e54a898f9d1cde43547ec83e91ffd07b62fb8a2903d9074e0e9842d9ca6167a203c5dd22a6512a120c473280d074e2fc829d07fa076409480ef23de0dec2fb851910c2482c29c82930ba213e40be817701ee16ac1ee930d246600941a98ae50eea10b41de8407007a16142fc829d03a609047d890e91221101e2fc829d08be01e486381d31e9a0f1412090df1cde3ffc2038105014e30c23bac0f7004a05f498684730eea25b601b845c90c347bc2fc8129053a0ff40ec80ef06f6) (ReplayFast.packedGroup 6 0x13cc1ab8406844b00641ab842d024f51942ed850f0ba2172c2e28b0880f3036ca81405580aa00dc2bc85db00f20a340938351297651942e885cb0b8a2bf4a81412787d20a3403c803700aa049c112826d174a37440de802105ce36ea112d1cf0a8617e430087a323a2124414e8d89052a08945d2802128ba139c20c90f314d2248ca894225852228ac63b412780f2015401b8225276609b40938ba4844b01e4163828d00aa00dc2bc85db07aa09645d28dd1037a081c1708533004208bc0d1822487ab0fa48e782950a860f52148c291265627a44c280d514ba212220cc543130a259c2a68a8487ab2a5ca1a8c76852b0a5414984cd0a9a2d32148c5e1271d0a3603c83e90bf200dc02a875b0af2176c28b851106a20d342e885cb0b8a154ca2e8c330a86139c1468c2d053a124405e80c51e9e3f5c87990e72a26128406a83d4851b15e42a9851109ee17143ad81db05c207b203cc3e900aa00dc2bc85f9051a0d44a5d9465166617442e585c509ee10640ed8079053a060c29b4079851a015401b8351297617442bc85f907d2519459985cb0b8a106422d845d08be01e42628473052210d40bb925328dd10663ad85db0a8a30b2146c3e90bf2124414685850f7210642498259058a060c0bb830a892705f42fc84910a86038c40181771b5e232c2a684932656253220cc3e90bf212441468585006e0154071875b083209641628ba51b3a0b84185829902ea51ca20cc3e90bf212441468585006e01542a191e70a8a1714937833106aa4bbc693880308310a362a185f90519161601b85790a22171402a85170662154ca4983e90a86200c6118c4b1b6210622a9c5790a2e524c8c3454585c20cba2a1c29508ee2e642a689a28a770de41e0452f89ee076c29b4419a39e18043d1874d152e31dc51589e91a1252bc249854d11910a565bc854d13350a463ad85790a1e171427b829503060a421f4c03700aa15e48cb85f7285a4a841aa84f329561d6c2ed85f907d2106414e836d0e66519c24887cb03b20b6481780c10192139c3fa951321e510662bc919706aa50b4a55875b05c2066c9298297037e007c6a68ee51eb654421f4c03700aa15e48cb85f7285a4a841aa84f329561d6c2ed85f901c6106414e819d28ce12443e581d918da0fa481784e726a643ca20cc03700aa15e48cb94ab0bf21d6c62582e10a5e1f2c20c452f8af252c46108259058a37440b680f5045d10662bc9197069a068c3998c4b2956038c1aa942d0bee06fc772923b2a220eb40be81771b5e24fc20c94ab100615e48cb83310a5d14e69cf891c8a5f32c499587a325ca27a2296c939031a22b227ec93909a22d32249c8df0aee2452240c57924de2c3c288406d8896175a02ac05500d911b61f4845b817a037c021842c80db01b4a354439860a5042197c43924de011ca0b832f053110e62e98308886b0b2c17c92bf22ad0a562e98294885b145c28883fd86ae32a2145c5d305150fa67368f4f020a3ff21e2c4e323d6145a1b1c3630a9a155c43c43639072152c422429183b60a42197c5791a790c266ce8298852b1714143428d853a06740718f4f1ffa150c2a68974851706ac28842879a7a0a52036c5570a9626c202ac5f9006e15e42fb92cd285a13cc0238495090e0154a32940b03b24a8433e840680ab17e401b857905a64b34a168487092a0a1c02384f30bee33fc1ad8cd7235601b418e80e10cfa48ec89b87330afe09e41458c6d21ba439c7368f4f1f364be41c78054850f4b34a16804709e617dc28c8579050e5194a05941703b24a840c48407004a139c1ed95070cee02cc33f8371051a19a43c08588850f4b34a1680470bee15e41ad8cd7091a4e9c18e923b254219f4399828704f21e9c0d542d189fa0302129c56f079a4ef20e1c34b270506e6011801d038505b62cb92c6824b13445974037806e0492094c6171519049621c8bc10a9a26ba086c43516ed01260cd82c709aa049402440f387c6008c0ff4057939a15342a28c07108501268fb94f4806f00dc02493b305b605d49298240809300dc0248d37021a27c402b80e3058e066c07984b3037103ce9c480e309aa5174092943680af015c20b803705c203cc2ee82c709ae066c29985970b862f7a079c037021a27c40248d37152e034451d83dd024205b4583812901e611fc26f842110ba1f1c417416d934e4f34995912528f9015e01b8d37152e30844f880571312178412984810c021e943ce816c84a7177401b8d3700ae26242f08c210092485c17085f7152e17e424a84870cfa094c16384d71a92066c2998c19061214ec29c82790d11094e4f88a3b04a606861ee8121884e134c0e940578092485c2fc8057092204840c883c680af00dc61082e10bee01242ee81a1058e135c6a4819b01ba14cc046816f024a0f7c04e8c190a7614e46fc8056834300dc61081c10092068423982d083430b8451d81a31842485c1e380450342037ca0b8587017a5442168c049006e34dc4d3886083a7389c05f84c082db3fcc35f4121818631641e34049809200dc12082bf1a4e0b6c132857b03fa0482024c049006e05b4259810d13e217e43e581d282db00dc0248d37021a27c40b6819b05a105b601b810d065e0b1c26a812502d90cbe4f880371a6e0124168c803037104361708259058a15ec08685c104ce3a8411541b98bf2)) (q (ReplayFast.packedGroup 6 0xb8c2fa875296170b1c5814b098b8e2ad23a8d4930ea120de26b878f106e4a5a581c4d70b260c22580c61323c5238606b91cd26ea17f23fac7f511c12bf606b929a95f328ec0d04af58f4a471c3d18a05126124268d489090d9d2bc68b78add26252bae152922c95cb36b47654ae194564c4a52ec84510a927d62b9857512ad21f62f0861125924b643d1895d13ea15cc4ab47c38f86297443e495d92ba15dc4c94ad7aa6629620f6c5f503d927364e69312957f01b46704ab3995240ba4e6d11913992abe2fa8aad938a32ca534ca69143907b617681ec91fb3bbc47e895a842308449b3942e95472bc49454a47948e2f5254fcb5929a92a36546882e95230d0c8c84a8d88fe24a2537c0370c2e184c6e08a6494d3214423f8a0894b7357c4da4a4797b215244de4a3d973611fc4574a2985f63d92513cb7d06862d42512d2551c21280e07d800293f303fc78f428f851e0ada4f1c9f913c528062668a60828706340a149fd8ae6188a4f7cb5916bd278e5ad8577144925965078b42929f08049cd490d899a4eb239cc96d0e7203ec31d490792ca253c70a48739cee400c0828f568d6321cc358471d920e1c74486487390e639cc1c790fa90e70e6c1c08e74902b21cc40a887693a740b425e49c395222a624d3c61b248d268600e8023205e0f7a4cbc6150c2e29fa236c61108d926562498bcc931311fc59c4765a2f21d924c3c61b292925ee2508e9292e740741c4901092cb3ac40828f2891ff259447f83a3072e0e7473e496d932a2efc7ac496591fe25941cc83911d312596741839f223d23fe47f896507260e5474d49659d2a0e6c8a5494fa96e38aa2c6d2930b19249e2bc84f70a290a3e0be828e870b0e1449349239246397a4a6c4a1171924ce83a81031f0514866678113013e3c0a28fc9330a3e14848714933a0de147483d48a5914a398428e8e64924f43749578e6c924741bc1c49072923f407c74d80ff1f7923fe890911b074239fa469c2f90402234a47ed0291cb2077481c48a58a3e3a32449c893116e22946c08886890b121458c4199814e0662143c2871c41071e0e388fc870b23fc73583851cd123fe1c692ac91fb39c4878838921c11b1e36381e891ef186c26a8d0c86c70d8c5a646698cd22a8c47f84d111ee4d6447e4915922a13242688930922b2444484c4cb1681240e5709359168923fe5598aa911bb2a6c9ac8aac91b3236426884c911b9236646c84cb13d9237e52d84d111dd05063108829049a0502468c42710c20c7c26045bb8b76232a466d34f1d464ada464cb7b099a2d3a1bac5ff0f461e943b98374918f16c422248a9893e397a43ec56f138521e626689ee90c3109ca2d484984da2982422c5710ade212a41cc56f26e105060a08214906f037406d8ca8904318646a047f58ade23623e1ca5d13951f0649b9391159500c604f803088d717a423547b5813e353a3d7c0a710411eae27d8df880430084a2e47a780e63b623cfc15f08a6038a3cec05114791e0626793be8eeb184c64a403180622fa23a8c2c51b991c0e01587b487eb184c612410982120fd2368c0ad1889065e05681968d8b13248e046b1a20a39dc1c190fe867f0cfc19d887c8d2f2abc26888fe8cd3240c2688ab28ca3124487a4601927613445a74293899a4db2093c293133503de09384d101ed16ee26884cb131d16ae2cb85958ea219322c9c3511665162617887028b0f18745014585830a060c3274553a7762f0a2a6c2c100420064096826a8a8b0b940cd8c470a6606042ca86508a873b5c2908ee11da23b7c7e1452f929e2cbc2648b6e8873298c2668a5a824b10e409242258af201e626b94bb06a208942e880791951124e9b18baa890310746f74125824a247a236c61317a11176462856f11a110e626784cd12250f3e20483ce885b29b423f885c852b28044fe85711705015602a829487ab15dc2b78a2686c713245d5432f85ca1642184d28705a504860908cea85230a444ec856f13c50a462b8857715d10a3648784d115d90a1e7e091151cf20e4c74241c7a83639ac1c790da837f3b940df41279266132448940f789962d0a02ac4cf052100de0e38055006e03dc1a8875b16660bb418440f7838e015430c803701ee049c2be81bd28ca505c6a08286835713cca32850f28160764117412781ee015401b8579038e17e400f81ab050e15e42fa86190bb63d5426b829d024e0b64651428780aa00dc3388363038e15e4a3284e30bea17e424a8487051a0a740ce846d050d0a3633885f505c646c40c2832e81ef00dc0e3828d0af210b42fc85db00aa31542e985d109ee076c07b83d480db176c286806c8833185c30989ca880f13cc91d831d28150c2633885f50611071e02a8037080e071c17685f50eb619c4184c64f030a0c220e3c0550bea071c176864e838f015420c8037080e19c421c91a703b6071a20cc055006e19c42fc926f0ba613dc0ed843505da106493744398ce215e42fa86190bb60b8c8d88cd7231a076c22d848123ce1e9c21c925288b7174c4e244358bea0b8c4e291b088330a742974407806e01542fc840705da01542fa81850c9d101e3388c5509ee076c2e985d10bb60f521f4d47713de15bc4e943d58bea18649078c2c845f0d3c1174295931613444634291899a2312146c4f30bee14449fe862506ae0d3ca068406845f) (ReplayFast.packedGroup 6 0x4fcc17f9539123600842b9829512fe212a07bc021178e00dc01092c90f46474450b80f7061a00dc96487a323a20c1a07bc03725921e8c8e885e10c2227c496c80f72556054c46f430da556161c5414307860e4dc42979199255610e2183c621052a15dc4bf888285ff0ac430892c90f460bfc9f9895712b20c1626686ce85ff264c4ce84cd10f90ace077887c83fb04ac6ad81fd09b6170495182cb29810ac64fa895c83fb0b1c4d34121859223da048c61b084e512a010d42d024207f4010809106a220da048c5f90f96024401b85f9053a1942010c1fd0b262ccc01081fd292631541aa81db0ba607b4654402183fa0d54090803718aa524c2e985c5004212cc18340218bb6008455941fd890e17e4048829d006e0bfa098c265054a0ada090c2b1056607f41588091006e17e42c9830d092a109c2698ceb0242347458e813101bd07f615881fd0567164c24341fd806e180c3d191d10ad607f42fa82b1012217e42c98495060a2d3ca1a829d05660484a3c90e70aba423c7248dad28cd0c361ea8603061a1e8a1eac60315ea06742fc86011d4a4c4c14e8cd0860b15bc49d93f9115d07f61588593090e00dc0fe91cf170e2d4c5808bd083fb00dc8e785fd0f5a1c4c3d487230f461be48e882b10b26024427e81fd060a14e41f44305a6e20c142628cc515ae14dca7041fd89fa13dc2e285d307aa00dc8e785fd0f421d5c15885930bf20b040ed81fd08da0c1457584770596116c3b492a30b0226520fec3d5058213f427a84f70ba600dc8e785fd05620d5c012853303f913f61ea8091006e473c2fe87a30f5a1c4c3d487230df2474415885930af214547a8834f09fa07f41f49371060a13146628ad710c214de088934e87d32d3c1f48a59119a24420fec2b1069e00dc2fe87a10eae1ea439185930af20994160953103fa0094098891508b62ce4384890289fb024401b91cf0bfa1ea439182b10b2614dc29c937115e2180427e84d126b224a229cc7ad0e261e8c37c91d10ade14e454388cd127514e62b78ace8a6f15e428a82b1069e0f547a88037239e17f413282c12a6207f4012853382620c1423bc6210ade2eb43848b9a8263134c098445b88b62ba21f4c56f11ba14ca1eac091006e473c2fe87a90e460ac42c985f907d231541ea9435060a11b624a8d1c87ab17f43d087570f521c8c3d186f906ae32a41ea9371060a1314a70813102224d3c56b43d587aa134ca70813102221bec3e143d585220f54236845a87ab0f542b7857714164e1c509413182622342236c57113d64d644f9445b96ba2d1c9c38b3a87d3473c1f493710cd21a5a186c90912210c1648a919c856717d416082e922fe4ffa158c80305620acc182949303b61fd423b803708b611b418644778c2e184c532446d88da17942ff87a30a72475c5028b2c88db2cac2b78b6888b70acc182949303b61fd401b845b061a185c30988f114dd116ea1c82b185620acc182949303b61fd401b845b08ee1d4418686170c2629c222dc2b3060a524c0ed87f5006e11b422d85e50bfa1e8c3a694432626185c30988f088b73acc22d446d85660c14a4981db0fea15f401b846d0c061e8c3d0874d0a6e179420d91ad0662145427494b48feb17d413282e915d50c1601b8803060a0fcc9b894390ea34db423b856f17350c168e7803710061d44a1c83048f1f15bc5964751a39e00dc2ff8803060a14dc3d1874d284646b229bc5370ade2ce229bc8e1125914ce560856f1551125e20d94b488db116c41988f10ade3a9a22dc8e111d10ace01b85f9100612443e582b3139a038c309883518d50ace31089e908b60acc470882c88b715bc2bb82b310a90c3696c85e50bc624ac57e8b66860f473ca1a846d25b10c16643919d0c262e2c4708950851f076414c40918122164c01b85f909221f2c82e41b78bf21f2a048c487012104860908ceb1a3a0c7c0d040918bf206dc1638b03012209640db828f012217d4171942d2926076c1838b3318aa0c1461394a30ba63d6c14c428f836e17e416941b7a85a024412c81b68403099415f82db1a4e4c1c14741b78af206dc17185f52362315469e845a836f00dc0488201036e17e417fc49521e906de2bc85db05f20bfca8583df280a027431b84c5036e0c042f08ae086030c0464341b78af2099469381b711a50c068e985128403024412c8b33234e0c041838201006e0c32183c2e303b60c1a180d1a70402024417c803703b60c04186ca97100627343e1898514550c1e29b8c5486032abc2e98c548403349c10091a7124d0246a1685f901222c2c18383010a660b8c8d8817b06190c0604885db0bf21d4410185330c3217d48d8878f06022ad424a8185011e01bc77788fd092e53f40ed844f124d1e3e2fa82e314520c2a299c75104064ca404880370bf2023c2998495024114ce24a91cf1dde14ca3a8c2bf05b64b1c9d94533952e236496c87f50f86527452e4513a5561f0a24bcdaf1c2620aa048c0910bf20b4c17191b102f614ca048c091060f15f416282330ea2239c2e28c4b0f1d02462fc8091060e123424b4307857e0b6c18340918122099415f82db1a4e4ecc572817d0532171428991a70401125ea498205161d02462bc85f9092e524c102884d0122145a587c08f109b038c777884d1e91239e69381fd05b609940ed8aea90b7239c069885a8ea7))) (q (q (ReplayFast.packedGroup 6 0x1e441b38209184e4602072c17d1f9e01cc0c1906b007a41dc05e826504ce505c06f80e5062204d41598455032e418c12182a3023a29ac2509071064a41bc37d91810cb50476151807305aa0a8c039811d0e0a489c2704197a0d607fc10482190436419491f819691ef1c5404148f187de1c5454748ef88ce1eba474c7611f9d239e7e7929920e1237628c8559806e156246cd28d06d12326899906c8e8304e47e743699af637c2000c04b0e8a1d0494683690002017a401c17d1f9d13f61c7907889670e8c83c44aba34a418a149c1851851049e0be8f8280930a4c02484ab024e0824401826d1192212c46c40498966200c149820900910cae01b95228527200c27e88dd21ae12cc1498af7241a51b416592a309b632f41958d568527236427e88dd25e6435c2ff86030bca0a4c5b248df9236259a46ec03721ad12ae2558aaa91b3280452c44fd89fa200c26283610c3612ca23ac47524c90aa60c582a891a7525431b48d189ae01e4184427384e64f043798509118f1cec4634211859e0842466c29125ad1d963b288fe887b0fec200914287e30c541f583f1087a020a462c5d10ba6033a450c57b23d1223e30c943e90fb006c5f744b5896a21f41c783871c8d21f680783a11c8921e635a92290172046c43bc49909cd218624a94bb0921217e0f5916490ab47443a688548c030a6c300485b8ae2521a42ac2710b6a2492426c57103de521495b484b849a0f4241ec26515ca04c241dc2c11ba217c40ed8130906f00dc9f9422f8bee176c30e822f04ca2fea419c03726e10f4670f83d125550a3e2ea85c7051d06ee0de81bb0049173605a92888a5f17c414e44b592e6393222cc0a700c9113e93784f507b910a6a7e8279009d05ce028807707fe499a05fc17302de02fc62c433d8a5a2b320ecc037020717dc081416b808e0104278410383b205ac214844f0662040c30d84588207180c3d1877323b6040c19e845b8ae62d3a22cc5dd02d615ec25a444f82d60b242bd81d909ae1774a30845e88532084239917b06622c1ca828a3c82d713fc0b541d98bf213fc0ec844f08520a742ee80dd1b2235dc0e290448853036c2ee845a83b3135c27f85f9106611642e681d901ee35040e041d989ae116421480dd053a14bc0ec93829067177406d844d09fe17e422d829d09fe20cc22290449067113406d80dd0bba3524a0b8025289607640d181832785116e07b845b088a0b840d14103aa72514a080c10102063932416c03726951f0e1368d6487031f0c1c0839b1c891e061a18780835713240d5482b807e36643dc8d47134d1a161fb83e50d0920561be8b20900b48dc38f8469080a395496f47f59a0e46323e4c17902f64cfa108c24d04211f0e802838f1c851dd62cb91c282e305d40b8476984b6342a3a9cf431c8e03ec7b847519216063454e4709a4fe09d2297c5c70a5d1bee837840520ed1a5e27786c48cd313bc3ba46518bee538a326c5e9100a1f249ac4617a7ae18d42604601858e1d4a2d2c33322f2143a2c6c18d125115760ed8d07036514e608f8aa48a6f20ec1a1883c8a6728ec6aa452f8baa519a28ac4cd152113f643c89fa89970b9c2a644ab899a2ada0e1c1c329bd11de172864c88db02fc061445b9aa61116011935c88733aac44042a9a56e345c15443e9838203da156c2ad251503be1f480ef004232ec01b84390bca4b643098bc2887300840778b9687d300840778552821b137c08642ff86861112077c3e9067e10e448d80ef123600dc19e82ff0662034467091a9006e4b642f2898c88730cfc2b68b4e87d30cfc01b8803169e184c2b689492626246c17f843b13150f3e08f8aec86eb01fc8c1433f806e54aa19ec3750b4a168c6ea430d9106223c19c8876860f0cfc40a42ffa536168c2d791d485c703544c042df89fe27ba159c4d513a509a626988d084a7134c430423f8c3212aa0f6c26903d907f665b86048357184c129419ba95206aa0a2c4cb0289054e12383ce81ef03dc01b815305c607f40cd925283fb03dc01b815323620b7c17181350bf2186417782030a8a06040c284ab0f9612447de94031fce443c85080b9047e4bda0a9c15310f603da0a9c153004205ae4f8891b2a46256a0a9c0f70042146c65d89f10252468a086c4210d8903de01b80f7136e00845e3891b067a2d8207bc16b01ee15ec12c810d1a8203b41ef809d05964afc3bb410d83fa043496487a30ee618440a9829514b237dc4c84295899a55020fec10d01ee05ac2bd92c90f46178430881fd0b0e12cc3b981532a8222049658b4082a74a2c5bd410d81ee05ac010810d02a626ba086c29500421784086429582d603dc2bd802103fa161c2f08b7717524b2c455416ba5921e8c37c80f7004205ac0f583d5052a0acc076830d0ae60c1c6fb885b2a790ace15982fe852b0a54076893725921e8c37c91d115064adc64180d311410f5616d93b302ea494a186d371123603ba183c963118a4e2c4c742ffa5921e8c8e882ff060e259ca5088ca860f37dc52c42ff94aa37dc4c542b38ae6246c02a9370852b04948fc8c1510be23bc55d8a6282a709640b58ca11a82161c90a92050b1a18f207bc02101ee054c4f180372a46246c4b0415381ee054c01b93f312b6008414a803727e64b243d187731bee4a2c2c389ca852b00dc15989f11235054e07b80370042) (ReplayFast.packedGroup 6 0x239a1e3c2d706d3061483b42d780d60b5c7c180bd02ca030c83642d781ca0b5c83a424b80d600a499e8741105d00063c580af00521d143a38001251a1ae46f9806503323bcc12590271176419216bc4650052225216ac17b1fe1059619880e503fe485c1e341399cbe00a4946841481cb41cc1b480e5073e00a409c906d00d634ac09a8beb1de605940a8816705ae124209ccff1027210dc16a8f82886f07fc1d6906f0776397c057837b00d600a43d78469092241dc8b3843709ce126409a806b244e53dc2368fce827307fc1d6906f0776397c0228ff1015e0dec03580e1267a02cc05e8fcf1f061ebc234849120ee459c273849908a6489c08d813908f3312c77944539cbe00a421bc66b082b37cc0328ef31cba4b744904369a0e607fc1bd806b00520da4836804507760eb472f906f082a05ec070918520ee02cc7c184691fea4b7a20ad0731cbe02ac014813502b605247798fcf1be61994333811724ea3544838913301661046a79811a86d3039403580e3005204d40ad8368873f01ac071436997d63bca16bcc47146907fe0ff806b08f241d20ffc48f00d700a40ff907305ae41d41b4887507220e7c8368e5f008a01aa1dfc3fb17c90da683c82d703fe00a41b483bf075e104401b88b08823182c69743bfa0f20b5c83a802920de0efc306803711350efe231846720ee06147c14369a0e600a48368d1d077e468483883e511010b5e22a906d03fe41cc219802906d20dec20a906f06260b5c90b8e5f005a104463842d788aa41b41f78ef30f3200f43478ff1026a0b5c0338e5e85af02bc01482d718e11056245845520da41e420a83e5275241c220ac029006e22221b4c45520da07fc839843300520da483784150d06397c8388395005a31c41f2831508210da622a906d08a607fc839837d06d1104692d866686d300a46958871092a0fbc779803d0d1e0d8404641ff882e07fc208907120da00a41b48ef307d622021b4c1ff086e34741b4803d0d1e2084046443783fe41b4208848b20f2409c83880291a5200dc44488bf07d60f34779882b114d10461ee81ff204e010c2278a8086d300a4273951320ed07fea6784170772115483c8037005218340ff85971cba211a0ffd0790c1a14f428f80371795054ea7c8fce81bf0e342338085986a37ca014c0df1fe2054c72f81ff010a3bcc0a98e5f013e012c038802920e6037c7f8817b02f205dc83b906b1f060da41bd83b1076e41bc37d906d08d20c4c1b3926324ce091c11c907b07e3165c83243d7a99e41ba1b4c02904af105c83941978416418c3e1902682a700a48398c1f032e41d406f8ff101fa0a4a042d205010900a601492050052021606f8ff1010a1e647a5408581be3fc472f80fb052500a6042906d04ae0da472f8933189a3bcc06f8ff102f641dc1b482571f0602148368e5f126603ec7a5845502f241ac014804d014a01c46948d2b20f2054c071815d02be30621b4c085063641b20a9d07b0a3e054a181c3e703f1095e06f81771fe100a6042906d0636397c0148081874241e2014d02704ae04d4779808520da0c6c72f802920ca029402383690cce49d43da808120c6082497742d5817a44ca12bd079010a41b418d8e5f20ca3bcc05280df1fe2399c16a83a106d2230c336866f24821c1c0bd907707f6104403f819d05de095a16ac37b20ca02148368ef300e2102c06f8ff11cbe399c01482d502f60eb437d81790a4208e483542d59cbe037c7f881ff82ee24ca0fcc0a511ed0216042837b072a01bc72f40859de60acc16a80df1fe207fc1f780a503f2082438a808483f3037c7f881ff07de029420887430e0e49d454780df1fe2096c1818d2902f241ac72f804b00e234ac0ba81771f9e07e4499813d048e3d2c83d879f18310b561598e5f20ca3bcc16a83ef0cea0f5c104820b0956409a16ad06511b2397a159c0670072409a149c1771f050a2634d810e83ff0fec079c17b20ed037e06f8e5f01e63e0c07c8197a42e3d2a083c3ef0dd903ce0be80df1cbe03cc7a5810720ea05be340906d1f9e3d2c09b818500de0dec1de83b520e61bec05788f1023b481477940f381be039690b8e5e81bf062c029810b185241d4149907701ca037c0be8a4d1f9e235400a837720da41c41d884a1086e41ca06fc0e500a6062c0859075052641dc0828f4b185202f405382891f9e03cc0718455261a41b401680df147600f47798139023903ce0c194c1026a3f3c83b80bd014e014c899906d230200b49bc8bf701e64e24a198ef3023b0fc41f1907081e741bc0168135030641ac7e786fb20ee029c025818b08a6065c779816f05660fc4164811d01e641c20cbc135030641ac053804b00a607fc0cb811c83ff41ac053804b00a607fc0cbc1970352409a144c053031605f461440e580a6062c0859075052641dc0828f4b185202f405385d50b920394779802905120994133913320da138432d906f0df6200c0538139022241ac83b804b05aa081c08ed0630486047232dc0bd1a5234ac0be8fcf02720fc483883251aa6409a270c0bd226641b4014805306f64604341837102fa41c451d8fcf026a0fc216ac8c905673f3c835802920ee012c1f88b9320e2498c621932520c50396029818b021641d414981051e9630a4053804b01c907fe837807320c6090c5fe8c43257a004c00892630da6)) (q (ReplayFast.packedGroup 6 0x3fc40188f4b027e004c073803a8003001c72f92350f7e000402180310302306c042c4d507bd001e014808520e64ec48368c710cd61ae400080431fe202bc0ad400180863fc40429073015e4ec4836802920ee001c0ca81350f7e397c1ca8000800f4ec4836803b00521adc9468c711cbe027c003906e813f1acc04f8029276241b435b928d18e2397c931907700863fc401d80310362049c402810782de3e0a04fd3b120da0dec1be868320dd02160218ff10076162c07340438076021420b837b093a41bc9d8906d00623d2c014817b02ea05dc83b86fb1f9e3e0c23480b700864b7a042d3b120da00a483980851cbe02ac04f907902ee36ac7c140a5a5be03ca04fc0311e9602d41494085823a00c401d93b11e9605d47e7813d0026307c0844083a5be11a4021c6990e522e4a01dc36b276241b40188f4b00863f3c05b803b1de641d4014808b026a26fc16b8686808700ec7798043026a0b32021c083097200ec779804320ea2fdc0ba87bf18963fc472f84dd20d9020e021907720ea00c47a5802907b646841f1906d20de0c4421d837f091100ee01d8ff1010641dc04280431f9d021601d8ff1010641dc0188f4b027e004c83a8185032d00ee1e48085007603ca042c085064a45d40428c2b20da41d40188f4b20e6004c1f7813d1f9e05dc7c1809f243e41da04fc46506250216037907500620dec04281ff20da0a4c83780311e9603cc6ed91951bad0216837802920e602940bb8f8302f641dc1fc88050d99020e1e4803b00623d2c83a8029014204fc009819503fe1adc83692631bae064a01dce5f013e41d483880311e96397c015802900760efc839403d80623d2c0bb817d11d23fc201dc0311e96397c0158029082e0dec02f86650e3e4ec483a906d1bae4ea48374013a0e602940188f4b005e00a401e9075007641b41c8843b151e041c33a80130dc900ee01e907520e600c47a5802f007641c41f383f703f202061ce90788077020418e803d20ea41cc0188f4b005e00a4041907707f62f9472f91a100760ebc968408381020a0c18e8085005237cc8d081cf0932045c7e74081807a00c47a5802f20e641bc1fc907500522f9418d8e5e807b00f483980a500623d2c017808120de0ed4341907107ce0fdc04184130cf1020683980311e9600bc1fc808120da0fbc1be81f881031a0401ed07300623d2c01780291cbe2fac83680811be600f433783e70e0e41c418f906f014a1b8a18fc3ad0d05020683980811cbd0c4e0188f4b00523dcc348817524ea32d47f8411780623d2c09e80b70cca045c08d410980623d2c7e7813d1cbe027c05b802920da2fac084907320ea162c8c08df30cca0b5e08b811b044f12641ef420d80623d2ca4c869124ea32d41f5806a81cf039c60f8e5e81cf083483780311e96089c332866b0e3e1ae40738135027e3bcc166c36b0115039e01481f720da41e43cb907b0b2e41940b280e6844f029c0188f4b005641bc01484fd00bd08360188f4b00523f3c05b8137183e397c01580a7041a1adc35a928d2452017c08d94f32301083660f8e5f014e00c47a58fcf026e00a40ca41ff863e00ec1dc92da832f00c47a580b71f06065c72f80a70e060424351841120d9065e0188f831e9602dc014917720da26fc34392371f8a064e61e906e82cb02b4631412788d2049a0afc4e318a905761f3835b00823bca0adc0311e9600a40bd81811fe23f3c09b819482a731c4106868482a30e5c83c40f1805a002a073c17f20d503868bb8e5e810b30ac72f406ba2ee41b2022cd3520f1010e25b83de807b37cc04f8be680630114018839f02ca41b403580291a5234ac01e8ff102be057402192170c1a41d46958d2917be397452d404397be1a7c2278e5d008500f683c8045007a3bcc1cf813502ca41b40ff837b00520214837831301e241d434f8e5f1be61dfc33282090e3e34e483d8597032e4192042c13507620ecc83a84dd1cbd00f601e839e808714dc421403180d6021405e803101c2010c813403182ca41b490b8e5f005a41c40ff837b005204d40188ef31be6027c1f58be6806302140189075030a41dc838804503fe0ec483783ff20f2485c72f816520da00a453a815b02a23fc47e784bf014e1284618883f0a3e165c72e403180623bcc035808501ce00c4779803d807a351c53a8d291a56089a073c0bd01cd00c60358085242e059472f906d20e200a40188135204e010c8c240859f0641c404280f120e902160b2906d008a07fc1bd80290d3e0ec472f906f07fe064c04294d11df23bcc3928e5d1242464c0a988ba832701140ff83b120de0ffc34f8e5f20f2013403b816520da0dec234907705ae04d416a8119805a013401480a7032634d433281170dd2061c83582cd030204647e742d7808a07fc1d8906f07fe0594836869f1cbe00b483c807706f6092c332871f1e42147c0c3906b02f63fc436883f081e311cc03580f08497397c01480631be6397449088bb1de5059602281ff00d60edc0b2415382a2054a0b2d07501e318343e54045808a0b5c0794045a42e0112072c71f246e0d9c00980f0808b3fc40b2906d008a0394347824b1de5039672f90731fe20b5c83b816520da039483a81ff06f600a409a84151de605447e794e9078e3e0c477887920de19c446a4415815e00a46f986670cd649d435c8d5117c6) (q (ReplayFast.packedGroup 6 0x41948bb8e5f005602a400881f720e900461c6846700be0394332400b98960104004c22302c1001e0009071000a3fc41f383e51de641b40208c4b257204d47e780311e9602d40028ff1000241c400386912452046c25080f2800f00c47a580b520de00147f8802901490016014800720e6004c0578ef3001241b46258135032a1adc008800720e6004c779800920da002c6258041011a0b24002800120e234ac18e815d06ba135c686400b801241b4002800b25da0046002800700263bcc8378011093e248a008c00120e20c5c9469263000e41cc05780311e9600a4904806b288e397a005c00720e602bc00090710e8a4622004c005000e004c7799073000241c4014815311510016002800720e602bc0009071080200c47a5802906f6002c837800920da00cc18a83e502a6103c72f8745076a1c64a6590748013002c837837b000e004c77980311e960eb41d790751cbe0044004400b86f6001c0098ef3000a41cc000907100520c5c017906d001641d423192090e4a1ae400894e8805f00048388317000a001c83980af080200a41f28153081e397c3a2806b24c64822005c37b000e004c7799073015e00a41dd81390d6e00440ca4007800241c40188f4b0052001c8368033001600bc20b837b077a0ec472f906f014e017c9468172805f41d4003906d000241c40188f4b000a00f47e7804500ee100400581171cbe05f40174045800241c403b800720da0014200800b022e397c0188f4b08760c54014837b07661224837403d816e04dc2508763259e35e2005c005008a002c72f803d00d63ccc837406b800a00c4231812708d2041c83a403d87660ef4837846320e9002e04a80311e96001c8368033000241c400284010052002c20b837b00be199401e806b20dd00f61bd80311e960ec483a8ddb007a3e0a035cc31100a3e0c04090650b2e147c83c403d800241c40be94d7007901160228f83010241942cb907b048e01aa040c23900d7060c8354045800241c4003906d00623d2c00294990016397c1068ef3093e00c47a580b5000241c4200802906f60ecc041906e8017464c3358095000e41b40148044800f001c8bb8e5f20f20e3c1eb4007800e03840188f4b005200ac0538be0801300ac206400780623d2c09a813f08f100160009071000a0ffc1fb906f20e6001ca67906c800f41dc003800120e200141ff906f001241d40188f4b00d6397c015800b0cce1b5421d8315068e0f2c3b080e680d741dc003800120e200141ff906f07ee41cc1d992ed20da0614017c0311e9641d421d800120e200a47c180b5093e04647794009a0ea0dec976815120d900160038005001202048394009800e41d400284b31cbe01ac003907502a20016003907520ee00c47a580051cbe00ac053800b0cd61ae40ad4005800a41ec084906b005e002405082390486419411d90268013001c83a800120e200c47a5804d001201447c1906f015a41cc615906d08760f940b740ad80a241bc83a80311e96533c1d9837120da3fdc21d87f6805f02bc056802e814341dc002907b021241ac0188f4b014204dc07340a1800241c403b86e90d6600a40b294e9005f41942cb9072800b0424835800720ea0004838807700623d2c123800520da064c779802f0142004c0e780e10096065a0e7c1931de6004c002906d000e41d4a67906f03630e2c83c4193800e064c1bd808104ad064e084906b048e001c83a800120e201dc0188f4b0326397c025802b014e065e8fe800a83270014836810920d6091c615906f00a2064c8bb9072832700048388077005202bc90d8011826a312a002c10920d6091c0039075000241c403b80311e9600a4198843b022e397c002804d001201447c1906f02323bcc008816f07ca1efc839917b07661fda0b7c00120e20c540188f4b006600a41a3871b0d1a036409b880282330fac56d4005800241c403b800720ea04248358247022e397c0188f4b000a004477980a107d65484974401186f6127a002c00720ea04248358005014202b4779906525ba409a002c00120e201dc12381171cbe0c540188f4b087600cc014926725d2315c345871924e21acc1a383eb1de600d43df9235026a08240b289bf20ca00446b9800520c5045e0258399014e47f40784109830e41da04fc0b71f9d02060409074800f41dc003809f021204640098117124504763c286d10dc1046608c9076821300a40188f4b20ee042472f802b014e017c332923706d217347c141098212027c8f5401380623d2c09f80128213042408cc09f082d04260009071000e41bc18b809f20da04243a19073015e194a08bc49f1de504260188f4b0066000483882570daa21941f283d30692126427f811f09cd027e04f837b00623d2c01483b7077641cc72f80af0056017c3329237030206147e78f83016e4a2204fc37b000241c4003906f07fe01dc0188f4b20da027c1de8e5f20f206040c28fcf1f0604dc08c409f800e41b4837809f01cf06047e7409fa0e602bc0188f4b0052027c09b80af0f6e1d1a04fc00120e20f9440a4007831600048388029189a41b424e9073015e001c1bd83b51cbe31c4021c66f0e0e194a003c37722ba001a01dd48109cd001e1b88327003a00c424e8c4d091a540c04581811de61b9c009400180623d2c01d80431fe20004779813f0026162c0008ef30086) (ReplayFast.packedGroup 6 0x7940e687a10eae1e8c8e8826f04ea16cc2da85e30fce29b41b291c902a6368a09cc15b026e2a2452589670aae046c0a88a850bc617f43d487230f4647440ae826f0b6616bc09c88ed026e2a2452589670aae046c0a88a850bc617f43d4871714b229b4a6e8365074e0fb41d2415d904204dc169811682b704dc5448a4b12ce155c08d8151150a178c2fe87a323a2045c4e3827502b6093451b885d01a634cc476413983ba04e4294415b8aae178c2fe87a323a209bc2da85b304ea1e843ab87a90e461b243f381e503d2073402d805914da0d948e4852502a711bc204823082a304dc5448a4b12ce155c08d86030f46474409b8a89022e13cc2fb8a4b12ce155c0a8826f04ba0624a9b86711516296441c8a8682a304dc08b867105a504de08481168237045c08d81091511046e525847b14d904661268a950d8d045e08d81191512292c5418a59067615cc4b385550a161de43bd872f0d9604dc54281170c1211cc42e805b074a04e61b28a6c822f29642b9833b15161554285870d0c2228dc3608ad728fa186c08b41378d2621748e5847300b628dc0f483a9049209342058b71138d046e08c8a8914962a0c52c833b0ae6186408d8601146e259c08bc5550a161dec36586f504ea217402d80d503d2004412684d7022d049e06a8b94823723b45258a8314b20cec2b989670aaa142c3bd86f511ca09d208cca59150615cc46f411786c2271a084ca6d0af2217408b908b021a07f40848650822f2174536811703fa00440248aa70b5e2a1c7808a58822f2a1442e896714da15e452583c506ee49da086c01100920b8a084c1fd149615e4a328967037a17c4a0b885d09c646ec02d81090c36048457c8abe82132964a328a8714ee0f841e68e930cee153c0cd8a84820f404480583831c9903ce9ec8c0d1269039e069893c81cb13b43de40e1843e167206fc54f0c9902be06b93d2815b02b42008409225902b68948403227902ae72280f91c490296a3f8510814315c4419409fa0260bc4883409584ca2baa041c56f290502060f7821080d7294459389e500c713bc42d405f8bce495a022c2dd2491010e26788e08083135464e85c105d6530a01fd2a124de5104194853a80271744286845e8023004453080492872520a008c01113f601045bb803f0026010c165883a808701045bb803f002600444fd883b05d22dec0098b7916fe179c30880490b021e3c8f24013802227ec16082650c3a01045bb857d0e66465c8458321002606ec10b80cd05750106020803f000600fc00889fb00922dfc308857b111a2cb42b994830c46298437a82c104de09d45bd85b501a62474a648b6d26be45c2009c013007e00444fd80490af616742bf8b7b00862ddc75483f5290607ac9ce8a60808715ec2d08693232e0edc2474013802601069d7803e80272de40098b77002227ec2be803f00064eaa009c99b009213ac2a48013165a15cc9ca403f96f6184c5be8037009250e496c85e516c900460178ab7239600fc5bf804916fa00dc0089370807f2dec01f8b7d006e010412f83d11b4e09245bb85790ce22de427792bf10b501060178ab70a36298201fc00328a100be5bd802f0412212448e85710c2601244cd824d111a08b44a2403d806e1292017c84b1335000e001867116f1000e0178b77165a146400189fb006b2e946e8803183b607b2017cb7b0ada00a45308f3f133500a62f689708027184c5bd40038be2266c5bd820900522de400984ef238615fc4468b7b0412472c55b824d10b6212448e80e3033a01fc0698f2b204a4b740014029a37615e4a1692cd09e60d541d681bf0a7d004e5b28b7f0c0e2dec5bc84ef0b0204345b6829b16f62dfc5bc858116ca17a48dd899b0af2082455b8769049a0edc9da92570a2e49bc16582cf0ba2174c0d68a6103b60a9430b40118aee2cb2005cd250ef61bd413785af143d00264da8ad1179e28744258a88800f257c4de908312dd00160c088c5004900060028ff100220024836800700260eac839800120e20f9c7798c4b1a560c7402080290566397c1bd80311e9600ac055805f0cce47ec09a92b91f9e02dc06c84330015004601482b31cbe004c1bd80311e9600ac003800920da0eac83980ab00be19bc383800129ca41c2004c01306f600c47a582b31cbe00ac0028ff1005234a469590270022199c6f9806304963bcc72e803f001100460188f4b002241d421d80290566397c0009071062a004c015837b204e00147f886d523f60d1c1f58ef30f7204d40a5809f137d0046009837b0566397c003800120e200a41d883ad20e60044836401384ae0004838801320da0acc72f802902a5004e9768007800a3fc40bb8006801740ac1af4007a0de00147f88f83000e11a40794007800e0004838906f00261a4443285bd001641dc2508fcf000a05d47f840139f0600c47a580291ee5004663880ab0085002e00282d4800f00c47a58f83016a0004838906f07fe00147f88029000e41cc005906d07d63bcc0089181010603ca008c0311e9602d4000907107fe00a401a87bf231604d483a837f08ce26fc072868680173e0c003907320de002c77980111cbe1a0483a846700623d2c000907100523dcc34c872903625342008c00120e200a40fb80df20e9002e7c1800720e60004838906f07fe00147f880311e9600a46948d2b0016))))) (q (q (q (ReplayFast.packedGroup 6 0xdc02087f31a6e06dc8f6881a80831fcc3d18041026e1b64038807503ae03b410787d913e2084a107c7870db201c403a8ce70431075e3c386f90d56075c6738247041e1be4398824b19861f72125c07700e215cc671424780e601c48cc87d3193620220ebc07300e2091c4038c9b0fa2135436b91f10b820b9ca6141378f461d7c3c381d700e601d440988250ffe456c2d8813683af003401b81d70f0e1be46738155152a4ecc3ed81751b1d091e66187e8843335f43ed420f99861f7a0ebc0f700190106020800d07aa00848d28d268083010402c41a589de15a2020c0410f45056615587dc82ab330c3f54145801a048e01b8085836e180a006c123010a00343eb4085810a09343ea4085834a01c403a820f0b5e1e4c3fe400d801a1f3c042881104e61fcc039807700e220342108145031a1f32042c0851046055440f85d900b20b040ac8c9c834b00343e74159a80212bc9b54155801a1f3c66980d30f99048e13987f2810b2074091808519860162042c123103e1bf43968ce7010a04243f44123903a0b0430887fd0ade207c006829300e601c4a9d84d30f9e344c008400d903e09cc006824a813343247fd82f12149024e2f8883c810f0354008408580e601d49ad40418df2330a01cc18104310036020809302b21e9c10c804102b21e9c0388077001a05fc786400d80ee05640388041001a3c7404981231e310036020807100ee056404387a702fe3c34123817d1d92024c78c808508d211947888f17189a3c3c00687a700e201dc61c82c906ee54ec1da81552a26280c6fd400d80e201dc03a8efb001a026428c85351dea3c6c0eb8eed18de35a43328eff187e37ec01c8bf482b3024c04382470082056430781a5043305fc99f41a58c1e01c403a817f1dee01d4038860f02fa3b0c77e91a11d7211a40424159810e091c9be41238c82208a049c087048e0104039807100ea06043d3937d1da5021e043804102461e9a043c24707bd02163f7880f059e1f82020c159034a010426a8360808301040ac81a500e601dc03a8085010e40f410e83df1fa1021e024807300ea024c04387fb19161f8a043c07300ee18540438c5e812701cc03a87f919161f7a043c7670e021cf466193ed0fb9021640c804102b23744039807700ea0f7c1038fd080830564042829f0c72069410485d9012601cc03b8075008215ec1ef81611fa23f2410c8fd505d616247ed408582b20694164857b1a82532415280850ffa021c2b785731049021e1538818810b06946a0857b010e01cc03b8075010a3f4410d821919f64e64954923c854f0124039807700e220440088c5f068633ba152c2c90af653240ac81a51a8201cc03b82a50fda205c4058c5f0ece1c0466142a5859215eca648159034a3504039807700ea1fcc408805900221bfc66e415982b20d840d294690c3a081c0d2817d00ea31e433981811ab10a4e99b81a484e7472c40f42578ade2002125c07300ea09b49ad8058848f135430d836084771e5411d42438dce24f211dc38510e908de512875284634bf41194217970a0712080c91f0202085a116c1db1b3a249a035c06b17950896960830e8447520c02c42179c56042c7ba42118a9231fa106c4cd0ae60d0c13941ff8f0647720fcc06f0cf907de299837083e705e47b241ed8aa64eec22d41b7947a184c0f981b703da00dc69d91a3090e0d4423980210bf215ac2b894a914d252ec0de84f500ce47720f9ca3d0ada184c0db81ed03e607dc410882d160d07de0f985f9006e09b45348ab9085907ce2b685f903da00dc5469371160e17d40f98a69055a25c421641f383e23abc21641f1858250040c0936a83db0124239803703da33ac68e80d10662121c51e83510b5234ea0f6c1ed08fe2e34264898883db227c264888083bf3fac7f481df1fd907a65e185491791079e7b68e4301f63cf20f2c05b1351073e31187bd039b1bd4a9441bf81aa4f4a0d8d2ab00b1021630e808506c106b601b85fe833709d460788c70de502062b88080832f15b441641078702041a0c9c4c9090105ce07d94c482df133417f40f1873203c20b2c4fb15dd058e2ea894e81231774048415d806e291a0adc43916a1054e06b841d022a1f1ca10824e82a300dc96441478b02471209ec01904b20b14929854d02c6218a09cc417184104de2b78de080f315e403c82d280fb151411f407b879a15bc08a92b70de21bac379872d237e1bdc357915b0952320c0a385b1084610940f881f300fa01ec2b184091b25028e276857104be07bc955935b27721bc4375803306321cb437b8d7d1c3e15942b38a93014604f41f58247080649aa098d19f0261046e4ef9147054d045e483827f10e5016602c8a6d021a217202cc05901622a2408b811b15063a1c01b82af25922a143388a8a823701640588a89006e52ac54285e30e11045e02c81171506089475d411780b202c454480372a562962058c5f10c0901664b3813715120164a3d8a4b022e2a142a585e30bfa1e843ab87a90e2e1b243d1874d009200443f287e714da510c1b28475235e3b6c19a8341016a046c0f383a703d208dc0e583fb0161046e05a87e50fce016c2e686910caa098493d411780b204dc544947b0022045c33892cd05a60cc428188ec80b3292c4b381371512155c08d8151150a178c2fe87a90d9204e40f4805b00b2) (ReplayFast.packedGroup 6 0x40fa029c2091dc60a5c81f401980a6006486c94cf07621a848678e5d02aa43aa00cc0bb012e42bc04c80190166031c06480c51fc20a146df80bb0412175c8da909504163c4461380890306444409a9101177644ac351928d187d026605d8097215e02640be81771fc24034140907d09463d7c6a6904a813302ec04b8209030644046df80bb02fa09ec0bb8fe1201a0a04142907d03ba128c12a8f5f212a1134a0f409787624b9c608405d80a610040d290e72172026404d8f6700ba05dc80b405d812e04142c1805c8137082404d91f51e2d026e104820b20aa469484d409985023a42046c409080a000404284db080202ec04693a90002021404c820909b610242028401017602341b98f152132082c85a8409080a41442cc83dd26fe06e204cc4db0812101420080bb011a0824981408d815a2b22042c0010802101420480851f6a3efc2c58faa810b000420080851f5e082426d8fa30802165c7c98fb303c6028a042c001080a021404685971f210236104808c810b005400080970136082428c8535010a00ac04f8fbd1f0e026414180610cca31bc93681d124d23e3a04fc58b000102660f081e30b2e3e02042c2090b163c9c8fa8ecd0b2e3e5c1058f8f234a3dfa000c01d080210141fd8409012e08240008fb71f5a3eec7d28325010a3c9400a8099005a3e841d68455293d02667dc8c8d01761464298852b0a6a03047c281e1028a31bc3328061073644cc7d0408587f610247dd84051f4a10047d68fb9012e082401580150a3214d47c2868303c205141bd8c6880030824000840507f644bc200913f064a10248a68183199a4434842914b03c205f47f18255213e469482c4001817610041fd820900020214341837101da4392042c209000210141fd840909b6436c89a8c0b1b8602ec140827f04f60a1451081592422502a000c40507f6136c042800121b6302c04c818302b102669088099050241fa04cc1c905e50006042837b08020fec04b83ad0132439487890d1064a00540168ccd0a3200040f080610cca31bc936908d234a410a04cc3ad06f602ec20083fb012e026c09b85190a6a4ea488b843d210200b40f08c4100c1021620283fb0812026200ec40507f6102400e8085013345149d49134810b00740428401080a102404c809f229244e434184050812027c89c840122920eac0a880bd20be353468e91a082a3027c2048f6903aa05dc810409f85de1014204820902ee06241d88183013e05420c4c0bb0802101420484db031202b687680ad1bbe30420c4c409080a1a0c8718dcf05de05dc80980bb041207547b180bd20a23534226852f23ce354a0a8c25b2169026600e84091f7e10142048fab0802162c7da401d810a100420284db261e054400e80991f5e4ea47d3409981323e442c58f928133082404c8fa30147028c7648c271f3e0ec47d981558736260a051c20904163dec8d28f8a813308242c5808d811a3e248d28f78811b08241058ec7052e3de200ec151261e02ec200840509b606240eb808d003a028c851401d841200740c78202811b05dc0c18098803b00742c58ee2803b05dc104808d0306007410781551ff1083e1d8837083af43749d490e683134c3c2008189034a42e40c18177283a442a0eac1051081069620284012752082489390b3034a3c4c105904d234a425a0d2c20906e506260a8930f080210140bb8189034a060c90890af22020bc480641a5876214ac199418982ee02ec20081a503120ec41bb868304f614c466f8688831307540c441a5817610040c481a503ab0a04179415585e2055488041a583060ec4051837105e21a0c6cd8c028313060c26d8159996616420aac2f1041205541b98f0a82ab08241059049234a424a0a8d30f010a100420283fb02a205540ac80bb002a04dc8724155812e026c0aa90b7030644240bb82f1202905560aa90bd030644341788177203505560aa8159a162060c88182f102ee403a0aac5190a6a3134341837b02aa00b403086650cda31bc36e81d50ab2421a0aad0ad030643f40bb82f1201105461048f951f6e3eb47d28fb9002a146429a8f85028a31bc3328c3f189a3e820a2d26d1f1a46947be4137802a0de4076cdd3180502161778401080a0fec104824d010a096c07690b10c7e42fc0f0906681db03b47cb8f931f220ec468c8f990a6a07847c040ed81da429c86181e1050241a2076c0bb0146428c81a91a5211205f40c1827b1fa60af485582a300b1028e1d88683214a35ac6084085880210141fd840904b6430486290bb0b1642d203bce631d16148c74f4075801a028a039d2ab2402378a038caf901c501062b884b0801b2074020800d006e01c46734041903a003401b804100e31e243d280848083003402080ed026e206c2fb861300e601dc03a8071104e1ffc0a8856f0f46159c37c875f09d216c466e915b0fd2204c1328189060a201a038c00d0bee00dc03b807100ea176ca1681550c3a09940a29203213a4bc478d4155801a00dc03b807524424fac84e41458c3615e427980a5259a50b42ed800d0bee00dc03b807504ca0c8c81783dd0352427209bc07700ea13bc9ab82570acd03b6039807700ea05143d186f90f0e19c440d80ed05960ba40aa84ef0ace15bc0ac40ed8ce2206c0a287a30f0e1cd42bf881d00ee01d40d24041808200340a88823001a)) (q (ReplayFast.packedGroup 6 0x37442be81db0be246ec07480dd000a032c30c933f04ee01b2065c10903fa16940658c4b0199037e06583c509e60ccc0ed8097019a312c3dc8b32819b06740a383651dae232c49d8edd01be24fa04bc0971159032e99b80cb02660334399948e82134fac50340c588e603040848911018a24ea084d2b70de61abc34e81fd02120634087814323b20444550930d03c904264578881018b15bc6e240c18092004420d93470eaa4ada041c09502b100c6018810916a101c600282ed196500c66ae80950445001604a8dd1030a06040628031018215f4273861b0106504ca6484ad000a06f4096948f174a01c4067412d8bb613cc2f7902e810702540ac80c509ce02546e88187030a030409681db05324b8c2e294eb276200ec2628082825b37442be85db09e602942fb902e818b4c646e881db02ad00160c28dd10afa2b6428b84f109ea05ac6258167000900c62be803115b218d428b85d1025a03140abc0c1007904b69d8803a806315f410f859d006213cc2c8857d043e168401884f3025900c62be821f0b3a18d431480c10bb653ac9d880310bae192401d40318afa087c2ce81bd0c5203046e885db0b8e40b461d84e70b1e00c2096c035082d03062be85d3014a53ac06e817b06360614060829d0eb6505ca3293ae8183174c2e4860710c2030204ac09529d604b40ab815f0bee101a0afc12d03e2525a0abcdd103b615f405294eb1ba208ba096c09505ce53ac1a6857d014a0b04135812d174902562e282e70c3a176c27985d1036602520a3c983090a21d43a88e4a827b184c2b79372810701645e7808316a100f62fa803c8273179c0a3412189ca32ca084c56f179d022e9e282070036022c11840dd81ba0b142be85db1ba2215c5d282e1027a234a06ec259058a15f409080dd1ba24f1416e820681bb0b149298139174a4fac61094b1085e05b40bd84c2812f2b345cc809700920164a1d8010812f025c02c40139042004a04bd2ab0de61bd48e8869d0f5a1c3c0918bcb0be207f44d891bb1626016c23980dd012e14b449c80c781a6043a04bc135012e031a06eca19003e4f2c5e640db983e38f2063c7a302462f2c3e28b99021224e45e68121059e17a424986ee812f208401a93ae80f700dc03d403f8092004402c80d5088d007e2fa8579003e0a2c01ec2ed1559007e2bc8ee50ce2076a009c5790bea00f42c994bb0ba652a400f80131b3a0a74a33403da82217d42bc9465007a52a41a8859306f216aca20403d8af251941ee803d09a6109c2608181140d00f601f815f0af2105c2cd858f003e245401e849500d21d9201ecaff22de0a4401e8b16807f15e42fa94650c3200fc06e80db195231548b0850e807f01ac2bc8097007e05a204bd2dd184e145a01fc01f0af251941ee841700d600fc0af88d106e2055c0be8b09012e031c8f5942882bf15e400f946506e201ac01f857928ca17d41ee8417011e025c55a8242812f008401b84e3038e43848788f531e12358487583f920020c0a035c5f503e500fe009829d003f17d42bc86052426004e2bc823f00260d441a7803f0b8e17242e28511234a252c0af806b09a6094c1ee801f0e9101ae2bc803f0b8a14442f9823f002624542e491a512960d442f685df012e105c2cd857f00d621843b24097806e069201fc2e500260d4433891790af2025c01f834f06ae18642ed864f082e50240c291eb036a315427b800508ae11545f6823a812f0bf4a04403f8af218642ed85d10baa10ac28882d90869004e2bc823f0bb6004c269842719c247c40e98b370341004e1728579035a08fc01f8597082e025c28b850f002613dc3b5403fa59a072401f859283934b341168579047e0724327808f030a4fbc7b28ab50c32176c1bb81d11666007c8f3850f050e17446a988750e72241c482854315cd07462bc84e30a2d07262bc85c50a1d06960db81a4836b18649fd41ada4de171423b41a597e20c020c4c2c9061105be13282db057e04c20acc1230f4647440d8415582461e8c01b86cf26e218545d8415192de25a4195895480f7468c2d185af25010036006807a823b003408e4145801a1e72089c00d0225005e0068016826f003432a40f7801a1ba2076c00d2485032607f8458818f3cec45840c58c661444a1684f703b503063ca88b1006e06dc87a40bd868615cc10685b30b6a14249c0816e8133227c0c68ac2805318e40018af300520264059c77b015b1bd40d840a3836a341c1034099985e2d5c04c833b168902666528b571771022623e8b8c80a709d43108f3880072ec40448003023e014c5db86710131026e3ac924c81332f2c5de856d135625f43bd86f52556021453f40538bda18145c6810d113d000e582809901362ebc8e1857f175a181402486710006228c42788450cd207bc04f40038c0a000c302804900a6027e0428058813719c401a40998bda2eba04bc2e50c6a136418594bb0b8a3d92046c0f710f60702044c0850112295c338947d14f6178c01b8bf123c629f2044d2ab0dea1eb45c881ac810b0ba42fa843e80bb00dc2ff87a323a24aac4758a7d140a295a029d43b1719007606a885480331cac8194001803a0004042808d0b2e017420284010032162c0298285080a100400c858b00a60a0426d8405080200642c58053011214fc13f81588113101420092110031014e1048053234a) (q (ReplayFast.packedGroup 6 0x5fc05c8cae805b0b2c065862b0b3a15fc2ed85d90bba00b46f58ded192e2e9c0ad846506862dac021877707e500b606585bf0c5a05e40bf84bd234200b46b88c7b1ade329c6b58465129900b60f18c3f0cca48dc0168c9119ca1e6c65c402d8bba176452d4015823e032c2ec85dd002a358c6d080571b51005606581090756047c2ec85dd002a546c6b380571b6500562ed85d90bba00546f58ba702b60d0c0084015823e000403280cb0bb617642ee801518f635bc2328ba702b60d0c01b8b6a802b047c016806506f6176c2ee80a903c608e461f8251022619b410484010dba237404880151a2101962ee80cb0bb235c46f38ded00af078c52d4001819604241d5811f030600046b88db51bda36940f18c3f0cda49043c2817719d10006084811f00ca00040bb8cd48003042408f80cb00ca03ac1bd80a7005a015c6b78deb0152078c11c94e70002044a02bc05702ee33b202bc11f01960dec02b81771995015e0f18c3f0cda1b7446e85db0bb2177402b8a270ab5029e1d5817719b101961d5837b0196029c078951b1ace36cc0f1810b030601946ca94f10cd903c606580f11ade37ac0f18c3f030619b4a788da081e3032c2ee810b01e21374008866b026a035c35c81990252316c178818318c104a62ee80e2815f02bc0ca411f8bb2177408784911801043e2ec85dd0f95042606589ba8207032c2ed862f0c56069c11581c0808f011c2ed85dd2a4d037e1d183991b7103366d9839b1bd5032e0cf85d90bb617740e087cb09223452062c2cf0f6102ee21386948103031404080bb162619c48ae8b1905362bfc54e85e9019601643b782352389032e05d80051622031458980cd162a15b48ae829b153a260c43a916f0b0e1d4448580d304ea4ad48e894270195033606687370175033658980c58176001458889830a9203148b786a9143d031606680c501be040ca4580028207037c26280810176186c51a82c90519037e05d8005023d0316062801f023d031606680c513cd03360628621017603340028b1101be040c4c1897d0ee21dec8aa870b0dea09d442c80bb098a18841b0861b149e292424d932e820702ec0028b1104be260c067c621019d037e05d8005162218844e0825f1306033e8f0897c819b0314065c61d098a020405d85d9193a28d416188d6818b02ec0028b1113064c7c3bd86f50412131404092ab04ea070406280cb145e0a6c6818a35058e2162065c5490195031605d800516224c7c3bd86f504ea1b7c3898549098a020430e9151146a0b0c06288f501970464388810510e9031626280810176454426881411535020631986310c4a02ec06280cd09fe047c04089e7019614e41e78b291306212c529887504da243c1ba80d30db5020606580811536020406689d915d215ac8b7918f148609b44828add256a034c43a40818102260c06684ff038218cc31886250ad602ec2ec916f0d821afc50f92b529060c648db854901a209bc2d9825d0f7a0d0c06f80cf0b323064081821515f60fbc1f5905307ba0f7c9998023148a322438e4103819a18cc318856b13b627844e087ab02c6266206fc343066203344c191b704de097427f81c1023e18c4312856b017617640f180111332338406f85c709ce12141f2920320ad037e06684ff0382047c318846119c2139c242905b183e396a067c56b0176033c81b83eb1dd20854047826d1381033e31285d9244502064c180cd0196277458a8a9d15ba02041368a4a819b18cc05d86250c6254ea065d1cb01750316a098b10817702ec58880cb018a13140c48add0189032e0628b1702461e8c8e88add04da4aac52540c5962e03148b788cd0245031658b80bb162245bc04a81230f46474436780c50ade4aac52140c5812a4aac52740bb962e048c3d184ff006e45bc35486cf00922b740818b130c96161c525409d802202ec04e84ff0ce2057205dc93b013a47cc0ce8ea5106a038c62784730a06140439f409d906a3a94071819d1e8d010e09187a323a2004499a8049013a025c02181230f460124367856d0ae6245a021c0430106007a021c1230f46025c02480bb002200dc0db80428177250c30993b70d9d029609187a300921b3c04ec61f00f5025e04e8071012d027604b81f102461e8c024805903da372204bc04902461e8c136801f161a10641958128812306e40ff408d8c2a129a00cc0191dd501de04680dd003e0232036c17f29e900168e585f1237601b4002807680db001400f857901220edc966806c8123096c2d04077882e1da2036c59123fd00d602492b4801b229403b4005800a0124008809500b20034a758331255617c437991bb0e7611cc8d6925f112900362e28005012a46ec27984e901ba0164008848f012e4aac375806d006a0032036c5eb092d003655e8b9b02722e7a002c09503fa15f4a3285db0be203a48dd800509e64b3420380a50122112c13c827d07c202742eb40058afa07f41e280dd012e00144d18abd15fe225402d854f0ac2481c0ce8929031a3932002c5f12376037402c806d0b96481c0028109122a02ec06880c5159e2b0c55588fb0fe2003205dc57d01ba001408485cb240e174c2e881fd0be251946e880df267e2ad40c180cf07fa06ec599406d81ba025c0fe857d0b4a37440ed83c50be246ec28894eb18ea11440368361017615848ef88a480db) (ReplayFast.packedGroup 6 0x84a15419f80420b7a0ccc02118b9065e01089c2832b00847e341918042288a0c4c02117b9060e0108c9883030084a0c417f80424f820b3c02127c9058e01093d882c300846ae415f804229ca0aec0211739056e0108a3e82b300845684157804227da0aac0211679051e0108ab0828b00845a84143804224620a0c021127904ee01088e2827300844da413780422872099c02113a904c60108a2c825b00845b1412980422a62091c02117a504860108a5e823f0084533411d80422402089c02111e5043e010896e821b00844a9410b80422692084c02112bd040e010892e81eb151c04040a580422a7a041c021179d01ee010801f144500de2138002804300dc010807b02461e8c8e880830a2501ee01b8095286a00862fc8037004201ec00980488043048c3d18037010600848f380a51bea01ec56b8915025e094a01bc1030212042c01b81b701ea2e8c2f285fd0f46251c5eb8a0516b5042e07a8bc301ea042449b803725921e8c5028b4a8213040c0ac81ed006e03d45e392c90f462b8c13286cf009202ec9e44103810a056207fc2ed024103d619f80f481ef338400140f5806e03d4091406d80da350207ac7a30ee64a2c5a740f38976000a078d30d000503be0028bc081db0ce404040eb84d23382036c06d0c4a0b1c12c8233240a07d4036d2a106da261c313861b04120bbc17d806d05f209f40c1821b0c7a04ec94f9283030e19fc1ef80ed080219da06fc0c318b1025e09a8096819b093c95b81110dd6198c25e40979d8215ec04b40cb9c62128473d40418af60102064c287010101e609b87208027004c03c40a3a41a000a000c0010145030e00082d08173000444740af800210a2054c0010fe9029e00081b2814300042ae40998002268204bc001134d02460008688809f000402740898002302203bc001289501d6000816080cb000469f4061800235da02ec00123e1015e0008bfe80970004191404380024632020c0010c6d00be13c9304805b0994098402980ea2132001c0291586472c00140298052010c0014029805a227c01486110aea00d401780410b0e01641679455135100d621980d5006900b602b8b8d113e0434001848b0102010426b802d175228344d4804b0aaa15841b04057941a227c0018b8d0be2043402084d7000618141b08081011207e2025c003016201ba014c02d000600a45d84043800a2ea2016c005000701045d780431762025c00988210006048c3d2802d288a4f2435f40038096010c0018baf0bc6152c2ff87a30ee63cb40208bb1012e2084a9189ec809701040218bb1175e025c4108003009615440ec95231421012e020804317622ebc04b80131766048c35287a305d247449558a7880872ebc0218837175a010c31c8baf0082028402580790091012e0218bad00ae07bc5d78037009646f45624057975e2eb402185710c720554104804104da51f2021c04300b22ebc9798122808728345d68baf053e025402b86210ada010a02bc265175e048c3d091550f461e1c02082c9175a34c431c805706c6055202bcba9175a2ebc308804103b201240cb404b8096015c2758baf006e01dc5d885e1185e45a202bcbaf0096048c3d18773006e01dc5d8861100824a2c5dc8b4703b20a545b9404b975e01dc5d8803725ea012c06e804104da0162025cbaf07d20004104804b14f22ebc03b8bb129b613140218bb480972ebc03b8bb1175e00dc5da92c90f462d0c9e4856f1b91011e2b986110f7a07344fe40419262227c0208099008e2ec402580d3222601644d4826504ea1bcc8e886af0e1e0bd441482cb141a48b448a81110285011e0238005005300a45d4404b808221a40208047000a2b140148bb10c2254d4563856d11f2034c95a404792622ebc5d681230f4628145a04041808e472c02081230f46474403b8bb10bc203bc137805d04ba0afc69381a9129d011e498804b2396010406e8ba900ee2ec44d480472a25012e8e5804100ee2ec401b86c32471011e069953c808301045db804714fe097c4cb88b101e615cc5a4404181ba0102023c041126a00049d9811105b6536c92988b1098a062c06986ad04e9010649a8a15008e2f2c0258d270a362ef40f58bb100821e2445891b727f1012e53f93d918ca520a023ca1504824f6453f8bbd0ae2520a021c03726e215bc4f68a57012a2d0a016c965141e15d44f6400180024a840168001019618ac02183bd0b41010e0878d14805b01bc000402ba68e0042000c5c1005a000401585b9138900b60c38000805700042e08187005606bc0c080f4805700040c380cb0b8218bc2ec8103056a346c01b817b030208946608c9f19fa33e468282f121510056341803a80030884000811f0bb617741ac808101be0332000c5d90bba12440008015023e0f0c06585d90bba011c52d8cfd03c6346a00ac01500020dec08f804b0196176c2ee8de71ade36846e380a90472101407b8665078637ac0c881e300c2051408e802b08d23394061817718910056000801506620f0a00ac0010bba01241bd811f0196176c2ec80151bd62e9c46d815b0ae6372c6f68d75030605e40548c9719da201435980af00210056000837b023e032c0c18179021e32446f38d6f19ca371c0f180ff01922014332400186f6047c08480cb0756000400a802d190a546c6da8d671b66119405481e3048a)))) (q (q (ReplayFast.packedGroup 6 0x9b207dc21d2a1903e600080950042020c27680f9010a022c161819f05ce0adc01c85d50092000c1e4937a81f305140918083012a00842b980db0c2245b41e6938d02b903ce1618187057100fe01f830c815702ac48340ef9d3a25ec71a40df81be403c80e80b91c8d037e06f80c10102393206fce4501764042055c0bb010202aa069c0d30219009601280df0bde181420b40e582c24ad203fc07d01e5009619880df01de03e41a9834b0756008400080fb189600940c881c101ca184460e812d021a01fc09840e582c2073a012c00102c200840b280250996065404180a501c903ee06f80f9076e0d4c1d58165038503e60778021015a04e2077c0df2956105a075c0010245037e06f81a501d60d44066802081d7037c0d280b30271037e05880df01d603d44d840eb800a26ba06fc0b3015a03ba06ec17f0245036e2648144819f0dec1b34081870e0202061c383010103061c48080817f0e5404040bb8742020205cc38f0101016e02d80808167153c04040ad8aaa0202054c3930101029e1cd80808143120c040409f88fa020204ec3650101026624c8430800713040014097825e000a045c12b0005021626a800280fb134c001407b8c36000a021c01b02d5008e002802280270014009403f89fe0c1a01ec32d013100e600080ba803f0b3c32f81a6802f464c00b4009804202cc692400786760202000c671010a002400291cb003e00f40008007013a2f0a003c671010a17d400480052396007c01e8001000e15ec2d080392376307c0ce8ea501622fe40408107189611442258043045100f603d8bc2800303fc04285f50c3200fc4108000803f02142fa80092376472c00280070ce2007c01e9221038236742bd803f0b4206743e080db135d00f6035801f001200144d7808b007a02142fa80090c0e46ec8e58005000e03fc33886191c9e029c6d6827d050209e401f80b9014202c4225844d0102041c358807d120e382404b854f05e2274204bc05b1ca1022e01e85f50012181c8dd91cb000a001c33886190f8226bc0ef80a703b609e443e80b91c0247e4058844b00e3041c040403d8bea00248dd91cb000a001c60f87c90b42275c318803d00e21f040ef89ae80e348140378605017d00f633886568073021401e401f8ada021400f8039007b4854724803c8073021400491cb00b2097c2fa91bb000e15ec2d087c9183e11cc07f80030c2a19c401f803900e208a46258bf9020e020430280111e620302038cd9d290638f42dd403f801217d4003857b000a03fc30c82c910422284054822a80730cf44ba8549019e287a00fc56d010a17d407f80030ce2027c06e8615003e256c50c825f019d007e05686228013021402c85f501060024010801f01ba15b433881a51e7e042200fc0070af616742bf80830012008407f8167272603fc04b8082800f001c004c071003d001e07f8003010a17d43388007001200e48e591bb08e600fc0088bc300fa035475f805880fb01644208853109621b201fc03f00f726cc02c8bc90bf6286a01fc0590022097c06e85b710a100e60048007009203fc0018615010a19c40d2802100f6022a004c007009203fc0018615010a19c400481a5010600842b6808a801302142fa91bb08e61f2400380ff000619c430c80390012037c9028169018200440a98058801302142fa82ed1966136c07f80070c3219c4050803d04ce09742ca857f007216143ba91bb091e00043e480c300120f7c8dd84730c7203ac420807d066200fa075d1bb091e0dec23980031c6e03ac02c80f901f600445c788b7116a1a5c44140fb9b4e224a07cc0f91d7e004207cce2f03c205cc7bb40eb9c6e03ac08280f91c3103ae4fc8e0280fb210411b807d01d627e47028e071c1a0a846ff40eb820a03e470e8e1b1c2e0a84711407d81d6079c11e8f4101f63dba004c57b010a19c410f81c5088a05ac29d4007800e02142fa85ab10f618646a081f301fe19c400480b101020ddc03784b512ea3a9419e87c10a9e3abc02c400980060694010808302c603342b68615143d001e08d8021010a03fc00186710106002403e8163272e00840d28549119e054408a800680130214004811ba396096a087c9f10445008e011801b1cae2902075ce391c7638b41508e408087186402140c38bda00143388619018644cc9c4853a8183016406089288087010c10b40dda5561bc4375872d0dee097c08d40cd8a9204e204dc0d3034d025e00183cd0289011602280828117287ca418549021d011602294b080db3abc0cb4045808a0b1412c857b065e169c045809b0b21011606e802109da19c4a58857f008a01b404b8003033206843628144808b15eca588c210afe096433880dd004213b42b682c5278a022c0f582dd008a15940b6817b0f1a4d440c7873d0baa130c0cc80cd0005034605d8161010600c4010856d0c261afc075815d01a2109c269899881d7136c9a4819881a3000c0d68082819b057470581448177048c036815d0bd202ec0ac84d7035e059c02c8427059e033406880eb02221db20d7c083006200842b682230177020c0ae82650176000c0cc81ad884245c40a24031802600c20d4cc7d000503163d98623018a1bdc37a82a8804300845e240978042025a018c0210061039e01080e6834f0084458400980420022003c021000d06960108bca8343) (ReplayFast.packedGroup 6 0x10c00c80d102f200cc077866106e252b2021c00904da034201ed205242e05c2013c00901a209b403f82790c4a002400c8d9701e600f407780910192112c013403d8ad600ce0248222804f02bc2cf400981a20024013814f02f248ba013c0d10012187407f40098032034400480ef09ae01bc02680fe801305e406880f30af6002403a85cf007a4ac2004c0f30032005c068817900120b242bd8177130e01043cf8085004e13c41478060804f089c0008179130e16840ba81770492166c0bd80d1026a005c0c592a1263a11140199441013214ac044807704ba009c021863b0e7225b405a802103624a243758691237e47ec06c8193115d010e02480110086020c072943b0199010e60982f6801315ec16480092a0e010c1038075200d01a603480810176383a034ce1501823d8200fc01f00d200ca05cc08101723a5a01ec03d0345013602681792a0d04360778010805700ac0718049002e034410481c118a63cd408185752569042e041858d1129042604280fe820f03bc037402389be0012004c0230011024e0498008809f013c19e4105809e33d2081c04f0f8103fe1b0800881fb013c4ba40fba81e002207cd369001103de2f8800881e717bc00440ef89160022075c04f11f503a60278acc81cf013c56a40e5809e28c206ec04f12ed036e0278aaa81a7013c56540d1809e0672066c04f10cd032e027886c818f013c43540b7809e21ba058c04f159d02a60278978814b013c4e7409f809e2b4a04dc04f147102563538008811f11cc046d1bb0011022e9b280088107013c55e401f809e007a03fc0e90011001e04581a901e605ec07d4005801200145e38007015a26da003c009000a2f1c03f800716a501fe004804f011a00145e388b300fe26dc93c808300b61a6c02c8587127e1c9c063408d801200145e380490022017406a88b2810700240028bc71d5e2f4203fc8b3013e2e7a039d1eb00d203da033c0b1001101763dd819a809f472c004404d8ac21974054867a806700cc01c804d009e029c0868e32809f445c2508fdc809b02ec05480ca807300e405d80a91d0100e674b80a7223900ce0778fdf017e0452018c08b298100b6a60808b178600045e381ab169500a606a801d0511008698488b2803f05240ce401ba4ba002200cc6930011005e0028008802701644948ead173d00260048017006203e2004c00902b200040918137002615dc0a240138c2204dc00981610c461c4c360831902724ad41268829042a04fc0a0401381f2004c00bc02d01d6006c01c801901fe005c2648157003e048200bc0eb003600cc26f84210bd2029430880290042188c3d98fcb011a1bd43ab827508d611c405b80168067006407f80a5003605540af84c92905005e02686230dea09d40e7826f01fa00cc18a8261002e4a2201cc001012a029400d80db0445006e000801b012a042407c8039003704dc00d80ff005a03ac00f8058803704dc07580210c22058400d80f8808b15cc02e403980f63502016c00902b100a600c8029007203e2014c01901fe01640168001025a008409b92ab0de21cb418c825f003203fc0288083031213b49dc8da700522b7c0398d7d0a3a28ca016c1370012056400fc0f925561bac8aa825f059e4d1460b8111021617a437784db09be03c200cc0190012000404a819502c2008400f811d028e056c2b9825f01361d7200fc019000202540b08021003e050c0228112803f058401680010042007c09680458ae6520a016c019000202540ca8161004203e4094815f024215cc35f87b3237e01fca2c8082803304dc0758611003206440b0802101f200b408181430d821afc3d98319236e46fc03f826f008e4e3426f945904c609841f5810503f635f2016c14500420584075861103221b0418c800902720dd40ac40198002048c00c800902b218440b08191166a042c3088161004203e4323801b80fa00dc4d640198c220644004813302ae04ec46081a68013000402280d10012034c06685f70032092400d8083032a05840838afb22c607bc089401b857e00b49934019801217dc072804503820344066801902de006a016c2db0059006e02280d101ca0704066808f009e03e40bd801b02ea019c078404f81f2011400480d101ca0704066808f0032006c0fa8067006e04e40958e4f0abe09e4027406781ba21dc830903b1cb6078c09c401b81f20c6c0339217003603dc10280dd10ee3bc481d820b206100661008203011e0062068c14501ca008404180ff01a6033402c92ab04be07bc37893b901a21cb41f58ade81cb002407c804529561942069c04503010336022813680ff01f401b899880bb001ca8c4009808a002407c80010af2017407c80130302069c07380e480db00dc03f4009834e000402281910106069401084eb019a14143bd86f500121604036827501fe034a004c021154607ac6938008819b03340d240f981f2012408d80ff025e520c08f412f825e03540d3412f8002046c07f8195009203e495a412b844a393a062c2cf0c22031208dc0110002048c308814101f21cfa084c161044603e6084814481a30f649554095812a0084041856d030603e40b086bf0e9e03440a080110f02051202ec615032a01f402e41159fca453c2509142821b3a3c2508e96821315bc0414107a9060482082c6150c46314404640ff81f2)) (q (ReplayFast.packedGroup 6 0x1540df400580060d64005801123f2038c0028913128203b400481031e79001600180e323f20494008800b000a005444188b5003222dc239813c802b000c07191f900220d64006800b031a008c79e800913710016001800d001600fc0768b550142063400a80090009003e0018049015a004c9cb8834801b003406980db001e03aa006c00100160034010801d01d2000c04180490022006423991ad0e9646fc06d809f28b202c200ec00301a60074008400d8006034c0008011020a003400ec34301b5003600180490019003e001801101ae02f2006c26d152e073a005c00d0016005c069400d801603dc0008017001e007c5e380030022023c001800d009200743e28d6d05960b3c02c82650059007e00b801f001624da007c0170002007c007800b106222e445b80210356220a011c0a10049007e00f8001002e002c5e3401f8006004406b84cf003e47443a682710b6a00a200fc00d0bce1f1432282cf001e1464165801f00b1003e005800f0045009602d80148047005c50b400f800600ac005800f0002005c5e3400f8016179c00680070046005c07b8841011e003c32287c5003a13344c9400f81ee210404780d5002e037416582cf12d2028c26382b1001d008e00b80230016001c01282cf059600bc06a8026805f002c4298059049a0b0c1328031056a217c44140278046002c0038025059e0b2c07b808f04ea1bcc39d8de901460162012c00d0bce017c322824d0f8a214c8e894148047001c00685e70016008c1658017019603549f34023802e002c00380cb01aa09d4379873b01ee0294006808f1bd2028c04d806301cd002e0018011004a000406a80271116008c2a484cd0015009e01280d50046152400180490c2214549cb8886801715cc005402580460094000821100a615246cf84eb0c3e466c0098275066e0d1437586f30e76009c44e841b0053022c22040278f8a1df42f3800d0c861494013802908363482013c263083e1962012c02300a603dc000808f004a15246cf80bd09d6009c2838337068a473413a86f30e763794220841f167e00a63e2877d001a190c2928527080a01440e58079019d009e3bc877b0e761bd499d40258a9213ac3dd8c0e8047000c024884101ee023c00089b713220d0c2b98cf724bd008603d8108803f0b040174015899e06340144013815a0172007d3730b5a16bc6ee400780060042002c0a71e8d000e0018095000e0dc4002800f00c9001e0038027000603cc0468095003e003c00084170066037c22893b1021600ec03680230081001e001809500dd000e033806f00ce0ddc01b8003000221dc00f817d000e004c06f80252046008400a8100806f019c1bb8003000221dc033801f000e004c06f94f3004a408c80c84a11f99004e001800110ee00142c3801700ce042c02781030046027407a913a800f00142c38001002e019c001801f002601c402780f50205000e002809700fa001c0078f2f0005001e0028541000e09b200fc02701a1003e002800f0b0e0342007c5c7011a1124077803701f6000400f8027007207dc00b800f002500e600f85c7011a03bc07d85d5000a18740488032804f161c002401f8b8e041c04640058002001200ac455003e0094483400580ce0012009c87700e2042c011913b2246030c74e400f80de0094038800f0205001620b80f7002601cc0138059000a023400a80c908aa00e426d8185003e225406385e900b200dc03e82cf0dde1f1437c934f02224ec4001403981ee023403980c908aa03c4088817d003e4d140634015806e01f4341801500d9009e009817b0079004e009800900de009c43b83770081009e00980d100b200140118042802700e401380230042004c041402790ee009a01cc877000a01640218023004f009c01c404389ae020c4d182cf28aa28241648b39173613242b780c4804f47ac002805901ee023422a80430046008404189a3059e009c0568017172d010e8f58877189a010602080b9226202ec7444041a29e3a74060913a8073010401c914e8083010401cc06f0071010689180bf00de3a7201ec0d109ae03c40a4814d02961aea00fc01f00d208da00fc0df01562892007c0ad01f900362c089b3002e160428c86110afe010c059806f0ac2003402d88b706ee226404e904f008213140228886801b15fc2c0803d0a32010c03780b3002e0ddc745800d013a003c00f8dad174239dc08c82cf14163ea45384043802e146403381e91786012430881ed143d010600b81c10af60384020403d807a1604054403d8b0202dc01e8083013a02cc28c805b06ee01bc745403d81ee005c033808d002211cc06980c701b613ac2a48126805f024c03f4027822e01fa00fc27d00fd003e13c807e801301fc00c800902f205d40bb8017082e1274077802f295a0124007810f00fe0064004806b02f205dc24e94ad02ea00bc0078a9702ca081c00b841701a20b242bd822b0b2e170c07c80ff09d202140778473021a01640d8841d1d6e097c37580870cb222542f488b2801301fc00f80091b2e1af200fc07f0012365c4eb807f0012365c2d0807f01a200f40798625004e007c13c8057009600ce1e080c8803f13e400c80f30a7e05ec1b78c4d064e0c94247845f003e01b2013c56b0032034401e800901e6009c021826d006603bc6a4940a8087034401e80270ad6) (q (ReplayFast.packedGroup 3 0x2c0098001001218440088005001e02b402d8119002a008450f8573003d0086010800b0992007a009c0010016008c3dd8013117a000c02388848027008c3dd800501420354009802104da009412f92b727be1bc437986210e1a1cec22185b10a110096005896b139202b4953401381aa008c00584c7002626c2011c00b1781000e0018048803f000c598401d8006224200ac00313fd00460018b80801f000c4cf400980062e22003c003091d0016001800506b2003407180070022133c06b87bb00262104001801101ae06340688f3c800f000c0028359000e000c0718009001e2102004c0030f7603547ae80ad08ba) (ReplayFast.packedGroup 2 0x116001400d810d002e000c5cb80030002184400380350ada2e6a000c005003604340008b9f0007000c1718007803600044598007002e1844004841b115624344404009802e225c44c93db10fd001e0868005802e00140038018800b002c009801d001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33987 : (runProg 6 (evenMask 217) (s33987,get4 s33987 0) p33987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h48 h64 h76 h79 h84 h90 h91 h102 h107 h112 h116 h117 h120 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s33987 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4551 u102 102),(R (R Z7451 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5273 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1992 7),Z6014,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6733,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z268,(R (R (R (R Z4852 u48 48) u76 76) u102 102) u112 112),Z7618,Z268⟩,⟨(R u91 Z1375 91),Z5565,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2256,(R Z6196 u28 28),Z2256,Z2256⟩,⟨Z3386,Z6860,Z3386,Z3386⟩⟩,⟨⟨Z553,Z4989,Z7776,Z553⟩,⟨Z1644,(R Z5674 u107 107),Z1644,Z1644⟩,⟨Z2572,(R (R Z6362 u18 18) u28 28),Z2572,Z2572⟩,⟨Z3596,(R Z6994 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5130 u84 84),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1821,Z5774,Z1821,Z1821⟩,⟨Z2836,(R Z6546 u28 28),Z2836,Z2836⟩,⟨Z3789,Z7216,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4669 u48 48) u112 112),Z7485,(R u65 Z32 65)⟩,⟨Z1114,(R Z5299 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6050,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3191 62),(R Z6754 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4877 u76 76),(R Z7683 u116 116),(R u7 Z336 7)⟩,⟨Z1458,Z5593,Z1458,Z1458⟩,⟨Z2310,(R Z6240 u18 18),Z2310,Z2310⟩,⟨Z3443,Z6884,Z3443,Z3443⟩⟩,⟨⟨(R u79 Z626 79),Z5016,(R Z7813 u116 116),(R u79 Z626 79)⟩,⟨(R u65 Z1694 65),Z5697,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6400 u18 18),Z2623,Z2623⟩,⟨Z3644,Z7042,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5153 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,(R (R Z5803 u107 107) u117 117),Z1837,Z1837⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6586,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨Z3858,Z7267,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R (R Z7525 u18 18) u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),Z5520,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u58 58),(R Z6094 u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3231,Z6784,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4900 u76 76) u117 117),Z7726,(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R (R Z5621 u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,(R Z6294 u18 18),Z2346,Z2346⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩,⟨⟨Z667,Z5042,Z7834,Z667⟩,⟨Z1727,(R (R (R Z5725 u48 48) u102 102) u112 112),Z1727,Z1727⟩,⟨(R Z2664 u116 116),(R Z6442 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3689,Z7076,Z3689,Z3689⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5223,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1867 u116 116),(R (R Z5838 u48 48) u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2953 121),Z6632,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3880,(R Z7293 u18 18),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4822 u76 76) u117 117),(R (R Z7564 u18 18) u116 116),Z164⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5544 u48 48) u112 112),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2188,Z6134,Z2188,Z2188⟩,⟨Z3337,Z6811,Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),(R Z4933 u117 117),(R (R Z7752 u28 28) u116 116),(R Z488 u76 76)⟩,⟨(R u91 (R u79 Z1585 79) 91),(R Z5655 u102 102),(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩,⟨Z2418,Z6328,Z2418,Z2418⟩,⟨Z3545,(R Z6936 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z692,(R Z5072 u84 84),Z692,Z692⟩,⟨(R Z1764 u102 102),(R (R Z5749 u102 102) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2738,(R Z6496 u28 28),Z2738,Z2738⟩,⟨Z3737,(R Z7156 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z980,Z5253,Z980,Z980⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5960,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u57 Z3019 57),Z6672,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4387 u107 107),Z7377,(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4575 u117 117),Z7463,(R u1 Z9 1)⟩,⟨Z1076,(R (R (R Z5278 u48 48) u107 107) u112 112),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z6024 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u128 128),Z6737,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4857 u76 76) u102 102),Z7636,(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1379 91),(R (R Z5570 u48 48) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2264 u48 48),Z6208,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3413,Z6866,Z3413,Z3413⟩⟩,⟨⟨Z561,Z4994,Z7782,Z561⟩,⟨(R Z1655 u128 128),Z5682,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2585 u18 18) u58 58),(R Z6370 u18 18),(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3610,(R (R Z6999 u28 28) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u79 Z754 79),(R Z5137 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1825,Z5782,Z1825,Z1825⟩,⟨(R Z2849 u56 56),(R Z6555 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3805,Z7231,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4719 u117 117),(R Z7497 u18 18),(R u1 Z36 1)⟩,⟨Z1123,(R Z5308 u117 117),Z1123,Z1123⟩,⟨(R u121 Z2117 121),Z6060,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),Z6760,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4882 u76 76),(R (R Z7695 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R Z1470 u30 30),(R (R Z5599 u102 102) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,Z6252,Z2319,Z2319⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩,⟨⟨Z632,(R (R (R Z5022 u48 48) u107 107) u112 112),Z7820,Z632⟩,⟨(R u65 Z1701 65),(R Z5704 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z6410 u28 28),Z2637,Z2637⟩,⟨Z3651,(R Z7051 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1844,(R (R Z5817 u48 48) u112 112),Z1844,Z1844⟩,⟨(R u57 Z2941 57),(R Z6594 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3862,Z7275,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z87,(R Z4770 u76 76),(R Z7532 u18 18),Z87⟩,⟨Z1182,Z5524,Z1182,Z1182⟩,⟨Z2163,Z6102,Z2163,Z2163⟩,⟨Z3254,Z6789,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4912 u84 84) u107 107),(R Z7735 u28 28),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),Z5631,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2356 62),Z6304,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3512,Z6911,Z3512,Z3512⟩⟩,⟨⟨Z679,(R Z5047 u117 117),Z7839,Z679⟩,⟨Z1735,(R Z5730 u102 102),Z1735,Z1735⟩,⟨Z2670,Z6452,Z2670,Z2670⟩,⟨Z3696,(R Z7091 u18 18),Z3696,Z3696⟩⟩,⟨⟨Z917,Z5230,Z917,Z917⟩,⟨Z1871,(R (R (R Z5843 u48 48) u112 112) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z6644,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3884,Z7301,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4830 u76 76),Z7584,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5550,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,Z6150,Z2207,Z2207⟩,⟨Z3353,(R Z6841 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4970 u107 107),(R Z7756 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1592 91),(R (R Z5659 u102 102) u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2507,Z6338,Z2507,Z2507⟩,⟨Z3550,(R Z6948 u18 18),Z3550,Z3550⟩⟩,⟨⟨Z699,(R Z5109 u84 84),Z699,Z699⟩,⟨Z1788,(R (R Z5757 u107 107) u117 117),Z1788,Z1788⟩,⟨Z2745,Z6508,Z2745,Z2745⟩,⟨Z3754,Z7169,Z3754,Z3754⟩⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R Z5258 u102 102),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1930,(R Z5976 u18 18),Z1930,Z1930⟩,⟨(R u57 Z3030 57),Z6692,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4399,(R Z7398 u18 18),Z4399,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4623 u48 48) u112 112),(R Z7472 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5287,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R Z2053 u56 56),Z6036,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6743,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4863 u76 76),(R Z7649 u28 28),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1389 91),Z5579,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6218,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3424,Z6870,Z3424,Z3424⟩⟩,⟨⟨Z599,(R (R (R Z5005 u48 48) u102 102) u112 112),Z7797,Z599⟩,⟨Z1659,(R (R Z5687 u48 48) u112 112),Z1659,Z1659⟩,⟨(R Z2608 u116 116),(R Z6378 u18 18),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3616,Z7016,Z3616,Z3616⟩⟩,⟨⟨Z775,(R (R (R (R Z5141 u48 48) u84 84) u102 102) u112 112),Z775,Z775⟩,⟨Z1829,(R Z5791 u107 107),Z1829,Z1829⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z6564 u28 28) u116 116),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3823,Z7241,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4745 u76 76),(R Z7509 u18 18),(R u1 Z42 1)⟩,⟨Z1127,(R Z5510 u102 102),Z1127,Z1127⟩,⟨(R Z2131 u107 107),Z6068,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3207 126),Z6771,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4887 u48 48) u76 76) u112 112),Z7713,(R u7 Z344 7)⟩,⟨Z1484,(R Z5606 u102 102),Z1484,Z1484⟩,⟨Z2326,Z6264,Z2326,Z2326⟩,⟨Z3458,Z6892,Z3458,Z3458⟩⟩,⟨⟨Z644,(R (R Z5029 u48 48) u112 112),Z7824,Z644⟩,⟨Z1712,(R Z5712 u102 102),Z1712,Z1712⟩,⟨Z2656,Z6420,Z2656,Z2656⟩,⟨Z3661,Z7061,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,(R (R Z5822 u48 48) u112 112),Z1849,Z1849⟩,⟨(R u57 Z2945 57),Z6610,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3868,Z7280,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z7551 u18 18),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1205 u56 56),Z5530,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2173,Z6112,Z2173,Z2173⟩,⟨(R Z3261 u128 128),(R Z6794 u18 18),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z440,(R (R Z4917 u84 84) u117 117),(R Z7743 u28 28),Z440⟩,⟨Z1568,(R (R Z5636 u48 48) u112 112),Z1568,Z1568⟩,⟨(R u62 Z2368 62),(R Z6311 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3522,Z6919,Z3522,Z3522⟩⟩,⟨⟨Z683,(R Z5053 u117 117),Z683,Z683⟩,⟨Z1752,(R (R (R Z5736 u48 48) u102 102) u112 112),Z1752,Z1752⟩,⟨Z2680,Z6468,Z2680,Z2680⟩,⟨Z3712,(R Z7134 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z940,Z5242,Z940,Z940⟩,⟨Z1888,(R (R (R Z5849 u48 48) u112 112) u117 117),Z1888,Z1888⟩,⟨(R u121 Z2961 121),Z6652,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4099,Z7337,Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4838 u76 76) u102 102),(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5555 u107 107) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2215,Z6172,Z2215,Z2215⟩,⟨Z3372,(R (R Z6846 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z515 u15 15),(R Z4975 u117 117),(R (R Z7761 u28 28) u116 116),(R Z515 u15 15)⟩,⟨Z1614,Z5664,Z1614,Z1614⟩,⟨Z2530,Z6346,Z2530,Z2530⟩,⟨Z3568,(R Z6956 u18 18),Z3568,Z3568⟩⟩,⟨⟨Z703,(R Z5115 u84 84),Z703,Z703⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5763,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2781 62),Z6522,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3775,Z7197,Z3775,Z3775⟩⟩,⟨⟨Z1038,(R Z5262 u102 102),Z1038,Z1038⟩,⟨Z1945,(R Z5990 u28 28),Z1945,Z1945⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6708,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,⟨(R (R Z4441 u48 48) u112 112),(R Z7413 u28 28),(R (R Z4441 u48 48) u112 112),(R (R Z4441 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4651 u48 48) u112 112),(R Z7477 u116 116),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5293 u48 48) u112 112),Z1105,Z1105⟩,⟨Z2083,Z6044,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6750 u18 18),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4872 u76 76) u107 107) u117 117),Z7672,(R u7 Z309 7)⟩,⟨(R u91 Z1393 91),Z5586,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,(R Z6228 u116 116),Z2295,Z2295⟩,⟨Z3430,(R Z6876 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z620 u15 15),(R Z5010 u102 102),(R Z7806 u116 116),(R Z620 u15 15)⟩,⟨(R u1 Z1677 1),(R (R Z5692 u48 48) u112 112),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,(R Z6392 u18 18),Z2613,Z2613⟩,⟨Z3635,Z7024,Z3635,Z3635⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R (R Z5147 u84 84) u102 102),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1833,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1833,Z1833⟩,⟨(R u120 Z2920 120),Z6576,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3833,(R Z7246 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4756 u76 76) u84 84),(R Z7518 u18 18),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),Z5515,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2149,Z6080,Z2149,Z2149⟩,⟨Z3211,Z6780,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),(R Z4893 u76 76),Z7719,(R u1 Z398 1)⟩,⟨Z1497,Z5611,Z1497,Z1497⟩,⟨Z2339,Z6278,Z2339,Z2339⟩,⟨Z3472,Z6896,Z3472,Z3472⟩⟩,⟨⟨Z654,(R (R Z5037 u48 48) u112 112),Z7829,Z654⟩,⟨Z1723,(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),Z1723,Z1723⟩,⟨(R Z2660 u116 116),Z6428,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3674,Z7071,Z3674,Z3674⟩⟩,⟨⟨Z859,(R Z5178 u84 84),Z859,Z859⟩,⟨Z1857,(R Z5828 u117 117),Z1857,Z1857⟩,⟨(R u121 Z2949 121),(R Z6622 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3876,(R Z7285 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z160,(R Z4814 u76 76),(R Z7557 u18 18),Z160⟩,⟨(R u120 Z1223 120),(R (R (R Z5535 u48 48) u102 102) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2183,Z6124,Z2183,Z2183⟩,⟨Z3323,(R Z6802 u18 18),Z3323,Z3323⟩⟩,⟨⟨Z462,(R Z4926 u102 102),(R Z7748 u28 28),Z462⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5643 u117 117),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6318,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3528,Z6926,Z3528,Z3528⟩⟩,⟨⟨Z687,(R Z5063 u84 84),Z687,Z687⟩,⟨(R Z1759 u102 102),(R Z5741 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2691 u56 56),Z6484,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3719,Z7146,Z3719,Z3719⟩⟩,⟨⟨(R u91 Z958 91),(R Z5247 u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1897,(R Z5864 u117 117),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6664,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4231,(R Z7359 u28 28),Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z247,(R Z4844 u76 76),(R (R Z7595 u28 28) u116 116),Z247⟩,⟨(R u91 Z1369 91),Z5560,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2246,Z6188,Z2246,Z2246⟩,⟨Z3380,Z6856,Z3380,Z3380⟩⟩,⟨⟨Z547,Z4983,(R Z7767 u28 28),Z547⟩,⟨Z1637,(R Z5668 u117 117),Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z6354 u18 18),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z6975,Z3591,Z3591⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5123 u84 84) u117 117),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z5769 u48 48) u112 112),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6532,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3782,(R Z7208 u18 18),Z3782,Z3782⟩⟩,⟨⟨Z1047,(R Z5267 u102 102),Z1047,Z1047⟩,⟨(R u7 Z1984 7),Z6000,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩,⟨(R Z4515 u102 102),(R Z7446 u28 28),(R Z4515 u102 102),(R Z4515 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4561 u48 48) u112 112),(R Z7459 u116 116),(R u1 Z5 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5275,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1993 7),Z6016,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6734 u18 18),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4853 u76 76) u102 102),Z7619,Z269⟩,⟨(R u91 Z1376 91),(R (R Z5566 u48 48) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2257,Z6200,Z2257,Z2257⟩,⟨Z3388,(R Z6861 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z555,Z4990,Z7777,Z555⟩,⟨Z1646,(R (R Z5676 u107 107) u117 117),Z1646,Z1646⟩,⟨(R Z2581 u58 58),(R (R Z6364 u18 18) u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3606,(R Z6996 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1822,(R Z5775 u117 117),Z1822,Z1822⟩,⟨Z2837,(R Z6548 u28 28),Z2837,Z2837⟩,⟨Z3799,(R Z7217 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4671 u48 48) u112 112),(R Z7486 u116 116),(R u65 Z33 65)⟩,⟨Z1118,Z5301,Z1118,Z1118⟩,⟨(R u57 Z2100 57),Z6052,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6755,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4878 u76 76),(R Z7690 u28 28),(R u7 Z337 7)⟩,⟨Z1461,(R Z5594 u117 117),Z1461,Z1461⟩,⟨Z2313,Z6244,Z2313,Z2313⟩,⟨Z3445,Z6885,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z628 79),(R Z5017 u117 117),(R Z7815 u116 116),(R u79 Z628 79)⟩,⟨(R u65 Z1695 65),(R Z5698 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6402,Z2632,Z2632⟩,⟨Z3645,(R Z7043 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1838,(R Z5806 u107 107),Z1838,Z1838⟩,⟨(R u57 Z2938 57),Z6588,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3859,Z7272,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4762 u76 76) u84 84),(R (R Z7526 u18 18) u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R Z5521 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),(R Z6096 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3232 u64 64),Z6785,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4909 u84 84),(R Z7728 u116 116),(R u65 Z422 65)⟩,⟨(R u126 Z1536 126),(R (R Z5625 u48 48) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2347,(R Z6296 u18 18),Z2347,Z2347⟩,⟨Z3505,Z6905,Z3505,Z3505⟩⟩,⟨⟨(R Z675 u30 30),(R Z5043 u117 117),(R Z7835 u116 116),(R Z675 u30 30)⟩,⟨Z1729,(R Z5726 u102 102),Z1729,Z1729⟩,⟨Z2665,(R Z6444 u116 116),Z2665,Z2665⟩,⟨Z3690,Z7077,Z3690,Z3690⟩⟩,⟨⟨(R Z913 u84 84),(R Z5224 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1868 u116 116),(R (R (R Z5839 u48 48) u112 112) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2954 121),Z6634,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3881,Z7294,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z165,(R Z4824 u76 76),(R Z7568 u28 28),Z165⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5545,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2194,Z6136,Z2194,Z2194⟩,⟨Z3341,(R Z6816 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4935,(R Z7753 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1586 91),(R (R (R Z5656 u48 48) u102 102) u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6332,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3546,Z6939,Z3546,Z3546⟩⟩,⟨⟨Z693,(R (R Z5104 u84 84) u102 102),Z693,Z693⟩,⟨Z1765,(R Z5752 u102 102),Z1765,Z1765⟩,⟨Z2740,Z6498,Z2740,Z2740⟩,⟨Z3738,Z7157,Z3738,Z3738⟩⟩,⟨⟨Z989,(R Z5254 u117 117),Z989,Z989⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5964,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),Z6680,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4391,Z7388,Z4391,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4587,(R Z7466 u116 116),(R u1 Z12 1)⟩,⟨Z1079,(R (R Z5281 u107 107) u117 117),Z1079,Z1079⟩,⟨Z2030,Z6028,Z2030,Z2030⟩,⟨(R Z3121 u116 116),(R Z6738 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4858 u76 76) u102 102),(R Z7645 u28 28),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1381 91),(R (R Z5571 u48 48) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2282,Z6212,Z2282,Z2282⟩,⟨Z3415,(R Z6867 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z564,(R (R Z4995 u48 48) u112 112),Z7783,Z564⟩,⟨(R Z1656 u128 128),(R Z5683 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2586 u18 18) u58 58),(R Z6372 u18 18),(R (R Z2586 u18 18) u58 58),(R (R Z2586 u18 18) u58 58)⟩,⟨Z3611,Z7002,Z3611,Z3611⟩⟩,⟨⟨Z758,(R (R Z5138 u84 84) u102 102),Z758,Z758⟩,⟨Z1826,(R Z5785 u117 117),Z1826,Z1826⟩,⟨(R Z2850 u56 56),(R Z6556 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3806,Z7232,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4734 u76 76),(R (R Z7499 u18 18) u116 116),(R u1 Z37 1)⟩,⟨Z1124,(R Z5309 u117 117),Z1124,Z1124⟩,⟨(R u121 Z2119 121),(R Z6062 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),(R Z6762 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4883 u48 48) u76 76) u112 112),Z7698,(R u7 Z341 7)⟩,⟨(R Z1471 u30 30),(R (R (R Z5601 u48 48) u102 102) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,(R Z6256 u28 28),Z2320,Z2320⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩,⟨⟨Z635,(R Z5024 u107 107),(R Z7821 u116 116),Z635⟩,⟨(R u65 Z1703 65),(R (R Z5708 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z6412 u28 28),Z2651,Z2651⟩,⟨Z3654,(R Z7054 u18 18),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z845 65),(R Z5170 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R (R Z5818 u48 48) u112 112),Z1845,Z1845⟩,⟨(R u57 Z2942 57),(R Z6596 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3863,Z7277,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4773 u76 76) u102 102),(R Z7546 u18 18),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1187,(R (R Z5525 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2164,Z6104,Z2164,Z2164⟩,⟨(R Z3258 u128 128),Z6790,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z7737 u28 28),(R u65 Z430 65)⟩,⟨Z1553,(R (R Z5632 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u62 Z2358 62),Z6306,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3515,Z6912,Z3515,Z3515⟩⟩,⟨⟨Z680,Z5049,(R Z7844 u116 116),Z680⟩,⟨Z1740,(R (R (R Z5732 u48 48) u102 102) u112 112),Z1740,Z1740⟩,⟨Z2674,(R Z6456 u28 28),Z2674,Z2674⟩,⟨Z3707,(R Z7097 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z921,(R Z5231 u117 117),Z921,Z921⟩,⟨Z1873,(R (R Z5845 u48 48) u112 112),Z1873,Z1873⟩,⟨(R u121 Z2958 121),(R Z6646 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3886,Z7303,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z4831 u48 48) u76 76) u112 112),(R Z7588 u28 28),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1279 121),(R Z5551 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6155,Z2210,Z2210⟩,⟨Z3355,(R Z6843 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z493,Z4971,(R (R Z7757 u28 28) u116 116),Z493⟩,⟨(R u79 Z1595 79),(R Z5661 u102 102),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 Z2509 57),Z6340,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R (R Z6949 u18 18) u28 28),Z3563,Z3563⟩⟩,⟨⟨Z700,(R Z5110 u84 84),Z700,Z700⟩,⟨Z1790,(R Z5759 u107 107),Z1790,Z1790⟩,⟨Z2772,Z6510,Z2772,Z2772⟩,⟨Z3756,(R Z7192 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z1023,(R (R Z5259 u102 102) u107 107),Z1023,Z1023⟩,⟨Z1931,Z5980,Z1931,Z1931⟩,⟨(R u57 Z3032 57),(R Z6694 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4407 u117 117),(R Z7400 u18 18),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4627,Z7473,(R u1 Z16 1)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5288 u117 117),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6038,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6744,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4864 u76 76) u117 117),Z7653,(R u7 Z302 7)⟩,⟨(R u91 Z1390 91),Z5580,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6220,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3425,(R Z6872 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z605,(R Z5006 u102 102),Z7798,Z605⟩,⟨(R u1 Z1663 1),(R (R Z5688 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),(R Z6380 u18 18),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3619,Z7018,Z3619,Z3619⟩⟩,⟨⟨(R Z779 u15 15),(R (R Z5142 u84 84) u102 102),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1830,(R (R Z5792 u107 107) u117 117),Z1830,Z1830⟩,⟨(R u120 Z2907 120),(R Z6568 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3824,Z7242,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4746 u76 76),(R (R Z7512 u18 18) u28 28),(R u1 Z44 1)⟩,⟨Z1128,(R Z5512 u107 107),Z1128,Z1128⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨(R u126 Z3208 126),Z6774,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,(R (R (R Z4888 u48 48) u76 76) u112 112),Z7714,Z387⟩,⟨Z1485,(R Z5607 u102 102),Z1485,Z1485⟩,⟨Z2330,Z6268,Z2330,Z2330⟩,⟨Z3469,Z6893,Z3469,Z3469⟩⟩,⟨⟨(R Z650 u69 69),Z5030,(R Z7825 u116 116),(R Z650 u69 69)⟩,⟨Z1713,(R (R Z5713 u102 102) u117 117),Z1713,Z1713⟩,⟨Z2657,Z6422,Z2657,Z2657⟩,⟨Z3663,Z7064,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,Z5823,Z1851,Z1851⟩,⟨(R u57 Z2946 57),Z6614,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3873,(R Z7281 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R Z4778 u76 76),(R Z7552 u18 18),Z141⟩,⟨(R Z1206 u56 56),Z5531,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2175,(R Z6115 u18 18),Z2175,Z2175⟩,⟨Z3318,(R Z6795 u18 18),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z452 26),(R Z4919 u84 84),(R Z7744 u28 28),(R u26 Z452 26)⟩,⟨(R (R Z1574 u15 15) u27 27),(R (R Z5637 u48 48) u112 112),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩,⟨(R u126 Z2380 126),(R Z6312 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,Z6920,Z3524,Z3524⟩⟩,⟨⟨Z684,Z5056,Z684,Z684⟩,⟨Z1753,(R (R (R Z5737 u48 48) u102 102) u112 112),Z1753,Z1753⟩,⟨Z2681,Z6472,Z2681,Z2681⟩,⟨Z3713,(R (R Z7135 u28 28) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z941 u27 27),(R Z5243 u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1893,(R (R Z5852 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6654,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4107 u117 117),Z7346,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4839 u76 76),(R Z7592 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R Z5557 u107 107),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2242,Z6176,Z2242,Z2242⟩,⟨Z3373,Z6848,Z3373,Z3373⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4977,(R Z7763 u28 28),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5665 u48 48) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6348,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,(R Z6961 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z704,(R (R Z5118 u84 84) u107 107),Z704,Z704⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5764 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u62 Z2789 62),Z6524,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3776,Z7198,Z3776,Z3776⟩⟩,⟨⟨Z1041,(R Z5263 u102 102),Z1041,Z1041⟩,⟨Z1948,(R Z5992 u28 28),Z1948,Z1948⟩,⟨(R u121 Z3055 121),(R Z6710 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4443 u48 48) u112 112),Z7420,(R (R Z4443 u48 48) u112 112),(R (R Z4443 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4655 u48 48) u112 112),Z7479,(R u65 Z22 65)⟩,⟨Z1108,(R (R (R Z5294 u48 48) u112 112) u117 117),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z6046 u18 18),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6751,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4874 u76 76) u107 107),Z7674,(R u7 Z316 7)⟩,⟨(R u91 Z1427 91),(R Z5587 u102 102),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2297,Z6232,Z2297,Z2297⟩,⟨Z3433,(R Z6879 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z621 u15 15),(R Z5011 u102 102),Z7808,(R Z621 u15 15)⟩,⟨(R u1 Z1678 1),Z5693,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2618,(R (R Z6394 u18 18) u116 116),Z2618,Z2618⟩,⟨Z3637,(R Z7025 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1834,(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),Z1834,Z1834⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6578,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨Z3839,(R Z7253 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4757 u76 76) u84 84) u102 102),(R Z7519 u18 18),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),Z5516,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6082,Z2151,Z2151⟩,⟨Z3228,Z6781,Z3228,Z3228⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4894 u76 76) u117 117),Z7722,(R u1 Z402 1)⟩,⟨Z1498,Z5616,Z1498,Z1498⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨Z3473,Z6897,Z3473,Z3473⟩⟩,⟨⟨Z656,(R (R (R Z5038 u48 48) u112 112) u117 117),(R Z7830 u116 116),Z656⟩,⟨Z1724,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1724,Z1724⟩,⟨(R Z2661 u116 116),Z6432,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3675,(R Z7072 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z897,(R Z5182 u84 84),Z897,Z897⟩,⟨Z1859,Z5831,Z1859,Z1859⟩,⟨(R u121 Z2950 121),Z6626,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3877,Z7286,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4815 u76 76) u102 102),(R Z7558 u18 18),Z161⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5536 u102 102),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2185,Z6126,Z2185,Z2185⟩,⟨Z3326,(R Z6803 u18 18),Z3326,Z3326⟩⟩,⟨⟨Z473,Z4927,(R Z7749 u28 28),Z473⟩,⟨(R u91 Z1580 91),(R Z5649 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2401,Z6320,Z2401,Z2401⟩,⟨Z3530,Z6928,Z3530,Z3530⟩⟩,⟨⟨Z689,(R (R (R Z5066 u48 48) u84 84) u112 112),Z689,Z689⟩,⟨(R Z1760 u102 102),(R Z5742 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2692 u56 56),(R Z6486 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3725,Z7147,Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5248,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5865 u117 117),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6666 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4239 u117 117),Z7364,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨Z262,(R Z4847 u76 76),(R Z7596 u28 28),Z262⟩,⟨(R u91 Z1370 91),Z5561,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2250,Z6190,Z2250,Z2250⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩,⟨⟨Z548,(R (R Z4984 u48 48) u112 112),Z7769,Z548⟩,⟨Z1638,Z5670,Z1638,Z1638⟩,⟨(R u121 Z2548 121),(R Z6356 u18 18),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z6976,Z3593,Z3593⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5126 u84 84),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1818,(R (R (R Z5770 u48 48) u112 112) u117 117),Z1818,Z1818⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6536 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3783,(R Z7209 u18 18),Z3783,Z3783⟩⟩,⟨⟨Z1049,(R (R Z5270 u48 48) u112 112),Z1049,Z1049⟩,⟨(R u7 Z1986 7),Z6004,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3079,Z6725,Z3079,Z3079⟩,⟨(R Z4523 u102 102),(R Z7447 u28 28),(R Z4523 u102 102),(R Z4523 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4563 u48 48) u112 112),Z7461,(R u1 Z6 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5276,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z6020,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6735,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4854 u76 76) u102 102),Z7623,Z270⟩,⟨(R u91 Z1377 91),(R (R Z5567 u48 48) u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2258,Z6202,Z2258,Z2258⟩,⟨Z3390,Z6864,Z3390,Z3390⟩⟩,⟨⟨Z557,(R Z4991 u102 102),(R Z7780 u116 116),Z557⟩,⟨Z1649,(R (R Z5680 u48 48) u112 112),Z1649,Z1649⟩,⟨(R (R Z2582 u18 18) u58 58),(R Z6366 u18 18),(R (R Z2582 u18 18) u58 58),(R (R Z2582 u18 18) u58 58)⟩,⟨Z3608,(R Z6997 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5132 u84 84),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1823,Z5777,Z1823,Z1823⟩,⟨Z2840,(R Z6552 u28 28),Z2840,Z2840⟩,⟨Z3801,Z7222,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4679 u117 117),(R Z7490 u18 18),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1119,Z5302,Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z6054,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),Z6757,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4879 u76 76) u117 117),(R Z7691 u28 28),(R u7 Z338 7)⟩,⟨Z1464,Z5597,Z1464,Z1464⟩,⟨Z2316,Z6248,Z2316,Z2316⟩,⟨Z3446,Z6886,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z629 79),Z5019,Z7818,(R u79 Z629 79)⟩,⟨(R u65 Z1698 65),Z5700,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6404,Z2634,Z2634⟩,⟨Z3647,Z7048,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5163 u84 84) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1842,(R (R Z5812 u107 107) u117 117),Z1842,Z1842⟩,⟨(R u57 Z2939 57),Z6590,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3860,Z7273,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4763 u76 76) u84 84),(R (R (R Z7529 u18 18) u28 28) u116 116),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5522,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u58 58),Z6098,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3233 u64 64),Z6786,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4910 u84 84) u102 102),Z7729,(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),Z5626,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2348,Z6300,Z2348,Z2348⟩,⟨Z3506,Z6909,Z3506,Z3506⟩⟩,⟨⟨(R Z676 u30 30),Z5045,Z7836,(R Z676 u30 30)⟩,⟨Z1732,(R Z5727 u102 102),Z1732,Z1732⟩,⟨Z2668,Z6446,Z2668,Z2668⟩,⟨Z3691,Z7078,Z3691,Z3691⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5227,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1869 u116 116),(R (R Z5841 u48 48) u112 112),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2955 121),Z6636,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3882,(R Z7297 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z166,(R Z4825 u76 76),(R Z7578 u28 28),Z166⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5547 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2196,Z6138,Z2196,Z2196⟩,⟨Z3351,Z6817,Z3351,Z3351⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4967,(R Z7754 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u79 Z1589 79),(R Z5657 u102 102),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u79 Z2443 79),Z6334,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3547,Z6940,Z3547,Z3547⟩⟩,⟨⟨Z695,(R (R Z5106 u84 84) u107 107),Z695,Z695⟩,⟨Z1773,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1773,Z1773⟩,⟨Z2741,Z6500,Z2741,Z2741⟩,⟨Z3739,Z7158,Z3739,Z3739⟩⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z5256,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1925,Z5968,Z1925,Z1925⟩,⟨(R u57 Z3021 57),(R Z6684 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4393 u48 48) u112 112),(R Z7390 u116 116),(R (R Z4393 u48 48) u112 112),(R (R Z4393 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4595 u48 48) u107 107) u112 112),Z7468,(R u1 Z13 1)⟩,⟨Z1080,(R (R Z5285 u48 48) u112 112),Z1080,Z1080⟩,⟨Z2043,Z6030,Z2043,Z2043⟩,⟨(R (R Z3123 u116 116) u128 128),Z6739,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z7647 u28 28),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1384 91),(R Z5573 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6214,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3417,Z6868,Z3417,Z3417⟩⟩,⟨⟨(R Z571 u28 28),Z4996,Z7787,(R Z571 u28 28)⟩,⟨(R Z1657 u128 128),Z5685,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2596,(R Z6374 u18 18),Z2596,Z2596⟩,⟨Z3613,Z7003,Z3613,Z3613⟩⟩,⟨⟨Z770,(R (R (R Z5139 u84 84) u102 102) u107 107),Z770,Z770⟩,⟨Z1827,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1827,Z1827⟩,⟨Z2851,(R Z6560 u28 28),Z2851,Z2851⟩,⟨Z3808,Z7233,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4740 u76 76) u102 102),(R (R Z7502 u18 18) u28 28),(R u1 Z39 1)⟩,⟨Z1125,Z5312,Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R Z6064 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z6764,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4884 u48 48) u76 76) u112 112),Z7707,(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),(R Z5603 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2322,Z6260,Z2322,Z2322⟩,⟨Z3454,Z6890,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z5025 u107 107) u117 117),Z7822,(R u79 Z637 79)⟩,⟨(R u65 Z1704 65),(R (R (R Z5710 u48 48) u102 102) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6416,Z2652,Z2652⟩,⟨Z3656,Z7055,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R Z5171 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R (R (R Z5819 u48 48) u112 112) u117 117),Z1846,Z1846⟩,⟨(R u57 Z2943 57),Z6600,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3864,Z7278,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4774 u76 76),(R Z7548 u18 18),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1193,Z5526,Z1193,Z1193⟩,⟨Z2166,Z6108,Z2166,Z2166⟩,⟨(R Z3259 u128 128),(R Z6791 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4915 u84 84),(R Z7738 u28 28),(R u65 Z431 65)⟩,⟨Z1555,(R (R Z5633 u48 48) u112 112),Z1555,Z1555⟩,⟨(R u62 Z2365 62),Z6308,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,Z6913,Z3519,Z3519⟩⟩,⟨⟨Z681,Z5050,Z7845,Z681⟩,⟨Z1741,(R (R (R Z5733 u48 48) u102 102) u112 112),Z1741,Z1741⟩,⟨Z2675,Z6460,Z2675,Z2675⟩,⟨Z3708,(R Z7128 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z924,Z5239,Z924,Z924⟩,⟨Z1879,(R (R Z5846 u48 48) u112 112),Z1879,Z1879⟩,⟨(R u121 Z2959 121),(R Z6648 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4023 u48 48) u76 76) u112 112),(R Z7305 u116 116),(R (R (R Z4023 u48 48) u76 76) u112 112),(R (R (R Z4023 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4832 u76 76),(R Z7589 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1280 121),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6160,Z2212,Z2212⟩,⟨Z3357,(R Z6844 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z497,(R (R Z4972 u48 48) u112 112),(R Z7758 u28 28),Z497⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5662 u102 102),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u57 Z2512 57),(R Z6342 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z6953 u18 18),Z3564,Z3564⟩⟩,⟨⟨Z701,(R (R Z5111 u84 84) u117 117),Z701,Z701⟩,⟨Z1791,(R (R Z5761 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u62 Z2777 62),Z6512,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,Z7194,Z3763,Z3763⟩⟩,⟨⟨Z1027,(R Z5260 u102 102),Z1027,Z1027⟩,⟨Z1936,Z5984,Z1936,Z1936⟩,⟨(R u121 Z3045 121),(R Z6702 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4419,(R (R Z7409 u18 18) u116 116),Z4419,Z4419⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4633 u117 117),Z7474,(R u1 Z17 1)⟩,⟨(R (R Z1102 u18 18) u30 30),Z5290,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6040,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6746 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),Z7667,(R u7 Z305 7)⟩,⟨(R u91 Z1391 91),(R Z5582 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6224,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3427,Z6874,Z3427,Z3427⟩⟩,⟨⟨Z609,(R Z5007 u102 102),(R Z7801 u116 116),Z609⟩,⟨(R u1 Z1666 1),(R (R (R Z5689 u48 48) u112 112) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z6386 u18 18),Z2611,Z2611⟩,⟨Z3620,Z7021,Z3620,Z3620⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z5143 u84 84) u102 102),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1831,(R Z5795 u107 107),Z1831,Z1831⟩,⟨(R u120 Z2908 120),Z6570,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3825,Z7243,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4747 u76 76) u117 117),(R Z7515 u18 18),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z5513,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z6076,Z2145,Z2145⟩,⟨(R u126 Z3209 126),(R Z6777 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4889 u76 76),Z7717,(R u1 Z389 1)⟩,⟨Z1495,(R Z5608 u107 107),Z1495,Z1495⟩,⟨Z2332,Z6272,Z2332,Z2332⟩,⟨Z3470,Z6894,Z3470,Z3470⟩⟩,⟨⟨Z652,Z5034,Z7826,Z652⟩,⟨Z1714,(R Z5715 u102 102),Z1714,Z1714⟩,⟨Z2658,Z6424,Z2658,Z2658⟩,⟨Z3668,(R Z7068 u18 18),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1853,(R Z5824 u117 117),Z1853,Z1853⟩,⟨(R u57 Z2947 57),Z6618,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3874,Z7282,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4780 u76 76) u117 117),(R Z7553 u18 18),Z158⟩,⟨(R Z1207 u56 56),(R Z5532 u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2177,(R Z6116 u18 18),Z2177,Z2177⟩,⟨Z3319,(R (R Z6796 u18 18) u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z456 26),Z4923,(R Z7745 u28 28),(R u26 Z456 26)⟩,⟨(R Z1577 u15 15),(R Z5639 u117 117),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u126 Z2384 126),Z6314,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3525,(R Z6922 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z685,(R Z5059 u84 84),Z685,Z685⟩,⟨Z1754,(R Z5738 u102 102),Z1754,Z1754⟩,⟨Z2682,Z6476,Z2682,Z2682⟩,⟨Z3715,(R Z7136 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z942 u27 27),Z5245,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1894,(R Z5858 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z6656,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4163 u48 48) u84 84) u112 112),Z7347,(R (R (R Z4163 u48 48) u84 84) u112 112),(R (R (R Z4163 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4842 u48 48) u76 76) u112 112),(R Z7593 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5558 u107 107),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2244,(R Z6180 u18 18),Z2244,Z2244⟩,⟨Z3375,Z6849,Z3375,Z3375⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4979,(R (R Z7764 u28 28) u116 116),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5666,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6350 u18 18),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z6965,Z3570,Z3570⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R (R Z5120 u48 48) u84 84) u112 112),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5767,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u62 Z2790 62),(R Z6526 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3778,(R Z7200 u116 116),Z3778,Z3778⟩⟩,⟨⟨Z1044,(R (R Z5264 u102 102) u117 117),Z1044,Z1044⟩,⟨Z1949,Z5996,Z1949,Z1949⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6712 u116 116),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,⟨Z4467,(R Z7421 u116 116),Z4467,Z4467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4659 u48 48) u112 112) u117 117),(R Z7481 u116 116),(R u65 Z23 65)⟩,⟨Z1112,(R (R Z5296 u48 48) u112 112),Z1112,Z1112⟩,⟨(R u57 Z2089 57),(R Z6047 u18 18),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6752,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4875 u76 76) u107 107),(R Z7676 u116 116),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5591 u48 48) u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2304,Z6236,Z2304,Z2304⟩,⟨Z3437,(R Z6881 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5014 u48 48) u112 112),Z7809,(R Z623 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5694 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R (R Z6396 u18 18) u116 116),Z2619,Z2619⟩,⟨Z3641,Z7026,Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z5151 u84 84),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1835,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1835,Z1835⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6580,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3841,(R Z7254 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4758 u76 76) u84 84),(R (R Z7520 u18 18) u116 116),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5517 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2154,Z6090,Z2154,Z2154⟩,⟨Z3229,Z6782,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z415 65),(R Z4897 u76 76),Z7723,(R u65 Z415 65)⟩,⟨Z1499,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1499,Z1499⟩,⟨Z2344,(R Z6288 u116 116),Z2344,Z2344⟩,⟨Z3498,Z6898,Z3498,Z3498⟩⟩,⟨⟨Z657,(R (R Z5040 u48 48) u112 112),Z7831,Z657⟩,⟨Z1725,(R (R Z5723 u102 102) u107 107),Z1725,Z1725⟩,⟨(R Z2662 u116 116),Z6434,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3677,Z7074,Z3677,Z3677⟩⟩,⟨⟨Z909,(R (R Z5188 u84 84) u117 117),Z909,Z909⟩,⟨Z1862,(R Z5833 u117 117),Z1862,Z1862⟩,⟨(R u121 Z2951 121),Z6628,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3878,(R Z7288 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4819 u48 48) u76 76) u112 112),(R (R Z7562 u18 18) u116 116),Z162⟩,⟨Z1235,(R (R Z5538 u102 102) u117 117),Z1235,Z1235⟩,⟨Z2186,(R Z6130 u28 28),Z2186,Z2186⟩,⟨Z3328,(R (R Z6804 u18 18) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z484,Z4929,(R Z7750 u28 28),Z484⟩,⟨(R u79 Z1582 79),(R Z5653 u102 102),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2412,Z6324,Z2412,Z2412⟩,⟨Z3531,(R Z6932 u18 18),Z3531,Z3531⟩⟩,⟨⟨Z690,(R Z5067 u84 84),Z690,Z690⟩,⟨(R Z1761 u102 102),(R (R Z5743 u102 102) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2729,(R Z6488 u116 116),Z2729,Z2729⟩,⟨Z3733,(R Z7150 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z976,(R (R Z5251 u48 48) u112 112),Z976,Z976⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z5871 u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4379 u102 102),Z7372,(R Z4379 u102 102),(R Z4379 u102 102)⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4849 u76 76) u102 102),Z7612,Z265⟩,⟨(R u91 Z1372 91),(R Z5562 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2251,Z6192,Z2251,Z2251⟩,⟨Z3384,Z6858,Z3384,Z3384⟩⟩,⟨⟨Z550,Z4986,Z7771,Z550⟩,⟨Z1640,(R Z5672 u107 107),Z1640,Z1640⟩,⟨(R Z2556 u117 117),(R Z6358 u18 18),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3594,Z6979,Z3594,Z3594⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5127 u84 84) u102 102),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1819,(R (R Z5772 u48 48) u112 112),Z1819,Z1819⟩,⟨(R u126 Z2816 126),(R Z6538 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3786,(R Z7210 u18 18),Z3786,Z3786⟩⟩,⟨⟨Z1054,Z5271,Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6008,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6726,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R (R Z4527 u48 48) u102 102) u112 112),(R Z7449 u28 28),(R (R (R Z4527 u48 48) u102 102) u112 112),(R (R (R Z4527 u48 48) u102 102) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4567,Z7462,(R u1 Z7 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5277 u107 107),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1996 7),(R Z6022 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6736,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z290,(R (R (R Z4855 u76 76) u102 102) u117 117),(R Z7625 u116 116),Z290⟩,⟨(R u91 Z1378 91),(R (R (R Z5568 u48 48) u112 112) u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2262,Z6204,Z2262,Z2262⟩,⟨Z3412,Z6865,Z3412,Z3412⟩⟩,⟨⟨Z559,Z4992,Z7781,Z559⟩,⟨(R Z1654 u128 128),Z5681,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2584 u18 18) u58 58),(R Z6368 u18 18),(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3609,(R Z6998 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5133 u84 84),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1824,Z5778,Z1824,Z1824⟩,⟨(R Z2848 u56 56),(R Z6554 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3803,Z7223,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z35,Z4691,(R (R Z7491 u18 18) u28 28),Z35⟩,⟨Z1121,(R Z5303 u117 117),Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6056,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z6759,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4881 u76 76),(R Z7693 u28 28),(R u7 Z339 7)⟩,⟨(R Z1469 u30 30),(R Z5598 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,Z6250,Z2318,Z2318⟩,⟨Z3447,(R Z6887 u18 18),Z3447,Z3447⟩⟩,⟨⟨Z631,Z5020,Z7819,Z631⟩,⟨(R u65 Z1700 65),(R Z5703 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6408,Z2635,Z2635⟩,⟨Z3649,Z7049,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5164 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1843,(R (R Z5813 u107 107) u117 117),Z1843,Z1843⟩,⟨(R u57 Z2940 57),Z6592,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3861,Z7274,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4766 u76 76) u84 84),(R (R Z7530 u18 18) u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R Z5523 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u58 58),Z6100,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3234 u64 64),Z6788,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4911 u84 84),(R Z7733 u28 28),(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),(R Z5628 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2354 62),Z6302,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3509,Z6910,Z3509,Z3509⟩⟩,⟨⟨(R Z677 u30 30),Z5046,Z7837,(R Z677 u30 30)⟩,⟨Z1734,(R (R Z5728 u102 102) u117 117),Z1734,Z1734⟩,⟨Z2669,Z6448,Z2669,Z2669⟩,⟨Z3692,(R Z7080 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5228 u48 48) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1870 u116 116),(R (R Z5842 u48 48) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2956 121),Z6638,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3883,Z7300,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4827 u76 76) u102 102),Z7583,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5549,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨Z3352,(R Z6829 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z491 u90 90),(R Z4968 u102 102),(R Z7755 u28 28),(R Z491 u90 90)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5658 u102 102),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z6336,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3548,Z6942,Z3548,Z3548⟩⟩,⟨⟨Z696,(R (R (R Z5108 u48 48) u84 84) u112 112),Z696,Z696⟩,⟨Z1787,(R Z5756 u107 107),Z1787,Z1787⟩,⟨Z2744,Z6502,Z2744,Z2744⟩,⟨Z3741,Z7159,Z3741,Z3741⟩⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z5257,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1928,Z5972,Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z6690,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4395 u48 48) u112 112),(R Z7393 u116 116),(R (R Z4395 u48 48) u112 112),(R (R Z4395 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4619 u107 107),Z7469,(R u1 Z14 1)⟩,⟨(R (R Z1097 u18 18) u30 30),Z5286,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R Z2052 u48 48),Z6032,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3124,Z6741,Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4862 u76 76),(R Z7648 u28 28),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1388 91),(R Z5577 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6216,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3422,Z6869,Z3422,Z3422⟩⟩,⟨⟨(R Z572 u28 28),Z5001,(R Z7792 u116 116),(R Z572 u28 28)⟩,⟨(R Z1658 u128 128),Z5686,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2607 u116 116),(R Z6376 u18 18),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3615,Z7010,Z3615,Z3615⟩⟩,⟨⟨Z772,(R (R Z5140 u84 84) u102 102),Z772,Z772⟩,⟨Z1828,(R Z5790 u107 107),Z1828,Z1828⟩,⟨(R u120 Z2856 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3821,Z7234,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4744 u48 48) u76 76) u112 112),(R Z7508 u18 18),(R u1 Z40 1)⟩,⟨Z1126,Z5509,Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z6066,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z6765 u18 18),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),Z7712,(R u7 Z343 7)⟩,⟨Z1479,(R (R Z5604 u102 102) u117 117),Z1479,Z1479⟩,⟨Z2325,Z6262,Z2325,Z2325⟩,⟨Z3456,(R Z6891 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z641 79),(R Z5027 u107 107),Z7823,(R u79 Z641 79)⟩,⟨Z1706,(R Z5711 u102 102),Z1706,Z1706⟩,⟨Z2655,Z6418,Z2655,Z2655⟩,⟨Z3658,(R Z7058 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R (R Z5821 u48 48) u112 112),Z1848,Z1848⟩,⟨(R u57 Z2944 57),Z6608,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3866,Z7279,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4776 u76 76),(R (R Z7550 u18 18) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1203,(R Z5528 u117 117),Z1203,Z1203⟩,⟨Z2171,Z6111,Z2171,Z2171⟩,⟨(R Z3260 u128 128),(R Z6793 u18 18),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z436,(R Z4916 u84 84),(R Z7742 u28 28),Z436⟩,⟨Z1557,(R (R (R Z5634 u48 48) u112 112) u117 117),Z1557,Z1557⟩,⟨(R u62 Z2367 62),(R Z6310 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3521,(R Z6918 u18 18),Z3521,Z3521⟩⟩,⟨⟨Z682,(R Z5052 u117 117),(R Z7846 u116 116),Z682⟩,⟨Z1746,(R (R (R (R Z5734 u48 48) u102 102) u112 112) u117 117),Z1746,Z1746⟩,⟨Z2676,Z6464,Z2676,Z2676⟩,⟨Z3710,(R Z7133 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z938 u27 27),Z5241,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1885,(R (R (R Z5848 u48 48) u112 112) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2960 121),Z6650,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4095 u48 48) u112 112),(R Z7322 u28 28),(R (R Z4095 u48 48) u112 112),(R (R Z4095 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4834 u76 76) u117 117),(R Z7590 u28 28),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R Z5553 u107 107),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6168,Z2213,Z2213⟩,⟨Z3359,(R Z6845 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4973,(R Z7759 u28 28),(R (R Z514 u15 15) u27 27)⟩,⟨Z1606,(R Z5663 u107 107),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z6344 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z6955 u18 18),Z3566,Z3566⟩⟩,⟨⟨Z702,(R Z5113 u84 84),Z702,Z702⟩,⟨Z1794,Z5762,Z1794,Z1794⟩,⟨(R u62 Z2780 62),Z6518,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3769,Z7196,Z3769,Z3769⟩⟩,⟨⟨Z1032,(R (R (R Z5261 u48 48) u102 102) u112 112),Z1032,Z1032⟩,⟨Z1937,Z5988,Z1937,Z1937⟩,⟨(R u121 Z3046 121),(R Z6704 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4435 u107 107),Z7412,(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4647,Z7475,(R u1 Z18 1)⟩,⟨Z1103,(R (R Z5292 u48 48) u112 112),Z1103,Z1103⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z6042,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6748,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4870 u76 76) u107 107),Z7669,(R u7 Z306 7)⟩,⟨(R u91 Z1392 91),(R Z5583 u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6226 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3428,Z6875,Z3428,Z3428⟩⟩,⟨⟨Z618,(R (R Z5008 u102 102) u117 117),Z7803,Z618⟩,⟨(R u1 Z1672 1),(R (R Z5691 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u116 116),(R Z6390 u18 18),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3633,Z7023,Z3633,Z3633⟩⟩,⟨⟨(R (R Z782 u15 15) u48 48),(R (R Z5146 u84 84) u102 102),(R (R Z782 u15 15) u48 48),(R (R Z782 u15 15) u48 48)⟩,⟨Z1832,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1832,Z1832⟩,⟨(R u120 Z2914 120),Z6572,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3830,Z7244,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4754 u76 76) u84 84),(R Z7516 u18 18),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R Z5514 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2147,Z6078,Z2147,Z2147⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6779 u18 18),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4890 u76 76) u117 117),Z7718,(R u1 Z392 1)⟩,⟨Z1496,(R (R Z5610 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2336,Z6276,Z2336,Z2336⟩,⟨Z3471,Z6895,Z3471,Z3471⟩⟩,⟨⟨Z653,(R (R Z5036 u48 48) u112 112),(R Z7828 u116 116),Z653⟩,⟨Z1720,(R Z5716 u102 102),Z1720,Z1720⟩,⟨Z2659,Z6426,Z2659,Z2659⟩,⟨Z3672,Z7069,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5177 u48 48) u84 84) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1855,Z5826,Z1855,Z1855⟩,⟨(R (R u57 Z2948 57) u58 58),Z6620,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3875,Z7283,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z159,(R Z4782 u76 76),(R Z7554 u18 18),Z159⟩,⟨(R Z1208 u56 56),(R Z5534 u102 102),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨Z3322,(R Z6797 u18 18),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z459 26),Z4925,(R Z7747 u28 28),(R u26 Z459 26)⟩,⟨(R (R Z1578 u15 15) u27 27),Z5642,(R (R Z1578 u15 15) u27 27),(R (R Z1578 u15 15) u27 27)⟩,⟨(R u126 Z2393 126),Z6316,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3527,Z6925,Z3527,Z3527⟩⟩,⟨⟨Z686,(R (R Z5062 u84 84) u102 102),Z686,Z686⟩,⟨Z1758,(R (R Z5739 u102 102) u117 117),Z1758,Z1758⟩,⟨Z2686,Z6480,Z2686,Z2686⟩,⟨Z3716,(R Z7143 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z943 u27 27),Z5246,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1895,(R Z5859 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2964 121),Z6660,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4227 u48 48) u112 112),(R Z7358 u28 28),(R (R Z4227 u48 48) u112 112),(R (R Z4227 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4843 u76 76),(R Z7594 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1368 91),(R (R Z5559 u48 48) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2245,Z6184,Z2245,Z2245⟩,⟨Z3376,(R Z6854 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4982 u107 107),(R Z7765 u28 28),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5667,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6352 u18 18),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z6973,Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5121 u84 84),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z5768 u48 48) u112 112),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2792 62),(R Z6528 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3780,(R Z7202 u18 18),Z3780,Z3780⟩⟩,⟨⟨Z1046,(R Z5266 u102 102),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z5998,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6713,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,⟨Z4473,(R Z7442 u116 116),Z4473,Z4473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4667 u48 48) u112 112),(R Z7484 u116 116),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z5297 u48 48) u112 112),Z1113,Z1113⟩,⟨(R u57 Z2093 57),(R Z6048 u18 18),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3181 62),Z6753,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4876 u48 48) u76 76) u112 112),Z7678,(R u7 Z335 7)⟩,⟨Z1447,Z5592,Z1447,Z1447⟩,⟨Z2306,(R Z6238 u18 18),Z2306,Z2306⟩,⟨Z3441,(R Z6883 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z625 u15 15),Z5015,(R Z7810 u116 116),(R Z625 u15 15)⟩,⟨(R u65 Z1692 65),Z5696,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z6398 u18 18),Z2620,Z2620⟩,⟨Z3642,(R Z7039 u18 18),Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z5152 u84 84),Z811,Z811⟩,⟨Z1836,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1836,Z1836⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6584,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3854,Z7266,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4760 u76 76) u84 84),(R (R Z7524 u18 18) u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),Z5519,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u58 58),Z6092,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3230,(R Z6783 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4899 u76 76) u117 117),(R Z7725 u116 116),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),(R Z5619 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3501,(R Z6899 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z663,(R (R Z5041 u48 48) u112 112),Z7833,Z663⟩,⟨Z1726,(R (R Z5724 u102 102) u107 107),Z1726,Z1726⟩,⟨(R Z2663 u116 116),Z6440,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3679,Z7075,Z3679,Z3679⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5222,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1865 u116 116),(R Z5834 u117 117),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2952 121),Z6630,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3879,Z7289,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z163,(R Z4820 u76 76),(R Z7563 u18 18),Z163⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5540 u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2187,(R Z6132 u28 28),Z2187,Z2187⟩,⟨Z3333,(R Z6808 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4932,(R Z7751 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1583,(R (R Z5654 u102 102) u107 107),Z1583,Z1583⟩,⟨Z2413,Z6326,Z2413,Z2413⟩,⟨Z3534,Z6933,Z3534,Z3534⟩⟩,⟨⟨Z691,(R Z5071 u84 84),Z691,Z691⟩,⟨(R Z1763 u102 102),(R (R Z5748 u102 102) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2735,Z6492,Z2735,Z2735⟩,⟨Z3735,Z7152,Z3735,Z3735⟩⟩,⟨⟨Z977,Z5252,Z977,Z977⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5956,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨Z3018,Z6670,Z3018,Z3018⟩,⟨Z4383,(R Z7375 u116 116),Z4383,Z4383⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4850 u76 76) u102 102) u107 107),Z7613,Z267⟩,⟨(R u91 Z1373 91),Z5564,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2252,(R Z6194 u28 28),Z2252,Z2252⟩,⟨Z3385,Z6859,Z3385,Z3385⟩⟩,⟨⟨Z551,(R Z4987 u117 117),(R Z7774 u116 116),Z551⟩,⟨Z1643,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1643,Z1643⟩,⟨Z2560,(R Z6360 u18 18),Z2560,Z2560⟩,⟨Z3595,Z6986,Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5128 u84 84),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1820,(R (R Z5773 u48 48) u112 112),Z1820,Z1820⟩,⟨Z2825,(R Z6544 u28 28),Z2825,Z2825⟩,⟨Z3787,(R Z7211 u18 18),Z3787,Z3787⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5272,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z6012,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6732,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R Z4531 u102 102),(R Z7450 u28 28),(R Z4531 u102 102),(R Z4531 u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33987 ok33987)
