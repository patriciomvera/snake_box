import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31719 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1106006) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 123158187999296) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1144019866924826688) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 1103512763877933126) (lf 2007219) (lf 2007219))) (node (node (lf 110510650499205) (lf 1144014369366392843) (lf 110510650499205) (lf 110510650499205)) (node (lf 1581201) (lf 954863182198259752) (lf 1581201) (lf 1581201)) (node (lf 9003002018649834291348) (lf 9150612004428334268512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204511772910) (lf 8560199052099731406856) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10134659219) (lf 15033171992) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 9371900847131911159852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944727638820388896) (lf 1130496974890811412) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244331) (lf 972878684514615316) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 1117021358502264856) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 9150449851752004452406) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 1103490771363348516) (lf 16712016101) (lf 16712016101)) (node (lf 3391845) (lf 891802891542118436) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597573) (lf 100059182333963) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 125358553464916) (lf 129204227498147) (lf 129204227498147)) (node (lf 14765605004) (lf 1008916274136957000) (lf 14765605004) (lf 14765605004)) (node (lf 2040053) (lf 828743704423596040) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 1116998269764829248) (lf 1155085) (lf 1155085)) (node (lf 1387172460461588500) (lf 1144019866924613672) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48934106505241) (lf 1103469878763061256) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 7969660049559096819724) (lf 3547567) (lf 3547567))) (node (node (lf 10000416900) (lf 1026915279751708696) (lf 10000416900) (lf 10000416900)) (node (lf 96114251522628260181950494) (lf 864793387331960884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442819) (lf 1130496975025029142) (lf 15772442819) (lf 15772442819)) (node (lf 3162431) (lf 828750302432985110) (lf 3162431) (lf 3162431))) (node (node (lf 10625756950164884619280) (lf 11543150636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369674949) (lf 1026920777310224438) (lf 15369674949) (lf 15369674949)) (node (lf 131407411962059) (lf 1130512369261789222) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359091) (lf 107764488208452) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409392645) (lf 837764092583575563) (lf 1409392645) (lf 1409392645)) (node (lf 11611234469) (lf 128657893703776) (lf 11611234469) (lf 11611234469)) (node (lf 16040714439) (lf 1117009263874228308) (lf 16040714439) (lf 16040714439)) (node (lf 13872496543863466164312) (lf 7305604282303086018568) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187979) (lf 136348502523990) (lf 1187979) (lf 1187979)) (node (lf 100617327796375) (lf 123151745499176) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554312) (lf 137997836746760) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293455) (lf 972878683977744396) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 954868679756480536) (lf 100065692762246) (lf 100065692762246)) (node (lf 7084410014100092207262) (lf 1008922871206674484) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1099005867797004452) (lf 1130507970409906202) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227975) (lf 8560262110191096102934) (lf 3227975) (lf 3227975))) (node (node (lf 6644097059) (lf 13422362676) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 900822185827434554) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538449985582) (lf 1130534359763107882) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441021) (lf 972885277557784644) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 9328836660) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 1026915279751708712) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076821) (lf 1053967664244621398) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056427) (lf 882806691161735176) (lf 2056427) (lf 2056427))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 7822239236948668891180) (lf 1531963) (lf 1531963)) (node (lf 1810645) (lf 134702523580428) (lf 1810645) (lf 1810645)) (node (lf 3244315) (lf 7969714097152671875092) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 1053958868151468056) (lf 1269787) (lf 1269787)) (node (lf 106115557171361) (lf 1117018059967332404) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577847463) (lf 1130512368859136032) (lf 16577847463) (lf 16577847463)) (node (lf 3473749) (lf 7305793446681575456800) (lf 3473749) (lf 3473749))) (node (node (lf 55528894308389) (lf 125356540198966) (lf 55528894308389) (lf 55528894308389)) (node (lf 99135754527527676485861384) (lf 9371972912422530613306) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1958121) (lf 1130514569895690302) (lf 1958121) (lf 1958121)) (lf 9060433944)))) (node (node (node (node (lf 548871) (lf 1138778) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 139650862661696) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519692063694858) (lf 9372062987713613070400) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 109960357789828) (lf 102260621656075) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959857203) (lf 1053942375476805672) (lf 3959857203) (lf 3959857203)) (node (lf 7986667591) (lf 9371999957110039068772) (lf 7986667591) (lf 7986667591)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 17046683672) (lf 10403111059) (lf 10403111059)) (node (lf 105565801365676) (lf 1026915279752085548) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101296800) (lf 1130512368053829652) (lf 15101296800) (lf 15101296800)) (node (lf 3375413) (lf 7453376399873705295892) (lf 3375413) (lf 3375413))) (node (node (lf 253975) (lf 12214255656) (lf 253975) (lf 253975)) (node (lf 11953940559313576148996) (lf 8412616117599299239990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016101) (lf 137999715794980) (lf 16712016101) (lf 16712016101)) (node (lf 3309929) (lf 891813892429758502) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597575) (lf 9060401192) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 737366) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 9150593976835685220424) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 666607517010395144) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940485) (lf 1117002667811340360) (lf 9731940485) (lf 9731940485)) (node (lf 65425170161703) (lf 1117002666804314152) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332377) (lf 1130494775062216712) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 675616915288408076) (lf 3227913) (lf 3227913))) (node (node (lf 116558232961156) (lf 5771788312) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117051) (lf 1053944574500094004) (lf 140200686117051) (lf 140200686117051)) (node (lf 59930162520101) (lf 1103489670912180246) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326271) (lf 8560009908611962896406) (lf 3326271) (lf 3326271))) (node (node (lf 123708011454609) (lf 109962706092076) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 8634103147273783115830) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1126030764498763978) (lf 1130531060959739942) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3375481) (lf 1044943977549987910) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 94567328858156) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513262256791076880) (lf 8634103163766457532500) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 136905775325369) (lf 7305631303900850290696) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 125351037190155) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 1117015860944044072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007624) (lf 1130531058946473992) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 828744804740546580) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 1116998268757737496) (lf 13745439023113) (lf 13745439023113)) (node (lf 9371810785588483047582) (lf 1144030862041055284) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638225095) (lf 137999044706330) (lf 15638225095) (lf 15638225095)) (node (lf 3457353) (lf 972878684917268506) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 15033172020) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 954865381624414266) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718443) (lf 138001998348358) (lf 17114718443) (lf 17114718443)) (node (lf 3359103) (lf 1044946171204337738) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122439) (lf 125351036878859) (lf 1122439) (lf 1122439)) (node (lf 1958063) (lf 100059182432296) (lf 1958063) (lf 1958063)) (node (lf 102762974708232082422267924) (lf 1144042956669141078) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 893021) (lf 1044936277747367944) (lf 893021) (lf 893021))) (node (node (lf 5436088337) (lf 1144039658134208523) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957843482) (lf 9371765739143089799212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8523620431) (lf 1130514566540247052) (lf 8523620431) (lf 8523620431)) (node (lf 3178785) (lf 7010501419716539875348) (lf 3178785) (lf 3178785))) (node (node (lf 10404368998033136959498) (lf 123151745466392) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 7379535399074901999670) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787955366) (lf 1130522264463933472) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3359067) (lf 8560181050895361425440) (lf 3359067) (lf 3359067))) (node (node (lf 94569074278532) (lf 109963645616186) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906183) (lf 900825484362317888) (lf 128107668906183) (lf 128107668906183)) (node (lf 974931) (lf 1130531062570352702) (lf 974931) (lf 974931)) (lf 1105960)))) (node (node (node (node (lf 286739) (lf 15301927012) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 15772246211) (lf 8634031099575349706824) (lf 15772246211) (lf 15772246211)) (node (lf 1859795) (lf 138004279394384) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 1008908580441292858) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 102260353220648) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 138002266234954) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 6124985642184786214924) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 105557411561496) (lf 14161240211) (lf 14161240211)) (node (lf 35738356211743) (lf 9150611975841031946284) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181475939) (lf 1103509461987557396) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 8781541973183208931348) (lf 3506485) (lf 3506485))) (node (node (lf 12819112095) (lf 14227767336) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 8634031089679745056822) (lf 15369543875) (lf 15369543875)) (node (lf 61030211084331) (lf 1130531060825522212) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441003) (lf 882796791798988838) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 123154362794024) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 16643981398) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 1008922871206690900) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 5903633718300100444168) (lf 7986667575) (lf 7986667575))) (node (node (lf 139275) (lf 1026937269984591883) (lf 139275) (lf 139275)) (node (lf 101717107957927) (lf 1008922871206674472) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 138001058430984) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 7453178237092054122508) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 954863182198259736) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117023) (lf 109956934729780) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731139018789) (lf 137998776270870) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 747680006884605974) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880453079184) (lf 123156845821996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027664488512367419398) (lf 9372062982216054931510) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9224444022773874507946) (lf 1130507971483648042) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3473785) (lf 127555697705040) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 100064618266676) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 139654620758136) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 123151745499222) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 828752500516749320) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433735) (lf 136348770959450) (lf 1433735) (lf 1433735)) (node (lf 9076653868811560468630) (lf 1144042956669141032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107521051) (lf 1130484879725854732) (lf 6107521051) (lf 6107521051)) (node (lf 3293463) (lf 7969669061156398088212) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 1026930672914726936) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028256) (lf 123151745499188) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040927399) (lf 1103472079396962336) (lf 16040927399) (lf 16040927399)) (node (lf 3342667) (lf 7010501426313609642016) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 17046683700) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 1026922976333447226) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958095) (lf 134704671424600) (lf 1958095) (lf 1958095)) (lf 116557292929035))) (node (node (node (lf 1122313) (lf 837769595309211702) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 6040223784) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 1117015860944044122) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 7453367386077380771848) (lf 2007261) (lf 2007261))) (node (node (lf 10805715081) (lf 426008) (lf 10805715081) (lf 10805715081)) (node (lf 103916399583387) (lf 9371783753541599313964) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913288357932333383710) (lf 1130534357749841932) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3211559) (lf 8781388850795878055956) (lf 3211559) (lf 3211559))) (node (node (lf 102265185853578) (lf 139646433148952) (lf 102265185853578) (lf 102265185853578)) (node (lf 13356277955) (lf 8412553067204515938358) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365385072806) (lf 1130494776941264932) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3277151) (lf 855785095276511268) (lf 3277151) (lf 3277151))) (node (node (lf 125355869642884) (lf 123157785346106) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502109321) (lf 9371900858127027437632) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007667) (lf 1103509465208782916) (lf 1007667) (lf 1007667)) (lf 425995)))) (node (node (node (node (lf 1106053) (lf 16643981323) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 139651399532616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832722061) (lf 1008916274136924232) (lf 14832722061) (lf 14832722061)) (node (lf 991349) (lf 5534689829625983565832) (lf 991349) (lf 991349))) (node (node (lf 1155211) (lf 1144016569262653498) (lf 1155211) (lf 1155211)) (node (lf 29140480991253) (lf 900825483422728232) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 1130484879457419272) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163))) (node (node (lf 29138736029701) (lf 94561490010136) (lf 29138736029701) (lf 29138736029701)) (node (lf 69823216705567) (lf 100061598367796) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 720658412006014998) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 8560262109091584475156) (lf 3522871) (lf 3522871))) (node (node (lf 855771900802187414) (lf 15301640232) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13490495621) (lf 1053942375477067830) (lf 13490495621) (lf 13490495621)) (node (lf 109412288176133265261609002) (lf 134702523793446) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3285391) (lf 891817192172601406) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 139646432772107) (lf 872488965) (lf 872488965)) (node (lf 1351104630041640972) (lf 15704342618) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 1144030862041071700) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 675614716265152520) (lf 2089207) (lf 2089207))) (node (node (lf 385055) (lf 9060434006) (lf 385055) (lf 385055)) (node (lf 101717107859607) (lf 1144030862041055272) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 1103490769484300296) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 7453223273088327909388) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279781031942) (lf 1116992771199516696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551866543) (lf 1117002666804314164) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 1130493676758532122) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 882787995705966614) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 139649520484396) (lf 2617548835) (lf 2617548835)) (node (lf 13893165251) (lf 8412580091001303466042) (lf 13893165251) (lf 13893165251)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 7969885260326791331908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 109960223064116) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 954857684640038952) (lf 4228243499) (lf 4228243499)) (node (lf 116562394103954) (lf 1026943867054456918) (lf 116562394103954) (lf 116562394103954)) (node (lf 1007723) (lf 8560027915313891016712) (lf 1007723) (lf 1007723))) (node (node (lf 1695919) (lf 1026943869403299936) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 1008900880973856812) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 1103472078054785036) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 6125039689778361270292) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233353) (lf 116554004594712) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575609) (lf 1026943867054456884) (lf 12953575609) (lf 12953575609)) (node (lf 16040878279) (lf 134702523744288) (lf 16040878279) (lf 16040878279)) (node (lf 3342673) (lf 891813892027105312) (lf 3342673) (lf 3342673))) (node (node (lf 29139809902627) (lf 116560447045686) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166948361) (lf 1026922976333479994) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718443) (lf 134706147819630) (lf 17114718443) (lf 17114718443)) (lf 9060122648))) (node (node (node (lf 79790579942186610048679940) (lf 100064618561590) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1581231) (lf 139646432870440) (lf 1581231) (lf 1581231)) (node (lf 9003002018649834406084) (lf 1144039658134208602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 891787498379329544) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 13422362648) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 954857684774584364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288977) (lf 1103472078591655956) (lf 6510288977) (lf 6510288977)) (node (lf 3326247) (lf 7453250299084138692628) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 1026943867054456856) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 864791190053584950) (lf 13624729795) (lf 13624729795)) (node (lf 57731139051561) (lf 1103486373316771876) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490145) (lf 1044936279626416164) (lf 3490145) (lf 3490145))) (node (node (lf 10846892702916925472774) (lf 109964048269376) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 972888033719779464) (lf 1008911876090445888) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 111830139851395718072385586) (lf 138001997496390) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12885426187))))) (node (node (node (node (node (lf 155653) (lf 704523) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 125357211287616) (lf 12282355879) (lf 12282355879)) (node (lf 58829979607107) (lf 9371954901322555981888) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 1130534361642156102) (lf 2056439) (lf 2056439))) (node (node (lf 79174032212100) (lf 900822189115768890) (lf 79174032212100) (lf 79174032212100)) (node (lf 105564794618000) (lf 100061598367784) (lf 105564794618000) (lf 105564794618000)) (node (lf 5973401671) (lf 9371972933313251541088) (lf 5973401671) (lf 5973401671)) (node (lf 1148555360443678910) (lf 972852292208951304) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10403094675) (lf 15301640216) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 1026915279752052780) (lf 12953559227) (lf 12953559227)) (node (lf 123709890961569) (lf 134702523645972) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326251) (lf 8560145015501272629268) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 1144042956669141016) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 7822320307239519846454) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 1130512369127571492) (lf 15638241481) (lf 15638241481)) (node (lf 3424613) (lf 8560181053094384680996) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138823) (lf 102258474024971) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 128657088397396) (lf 129205167038635) (lf 129205167038635)) (node (lf 120959836651660) (lf 1053952271081750600) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007269) (lf 7231790284410349322248) (lf 2007269) (lf 2007269))) (node (node (lf 9887652990688889487364) (lf 109960223178824) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499191) (lf 954873077803057192) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 1130491476527284232) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 8559955859918876213260) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 1116987273641295896) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405495) (lf 900822184887795764) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772442787) (lf 134702523662358) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 7305631311597431685142) (lf 3244351) (lf 3244351))) (node (node (lf 10625756967207516225552) (lf 100067101294636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14295801989) (lf 1053942375477100598) (lf 14295801989) (lf 14295801989)) (node (lf 131407411962027) (lf 1130514568285077542) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391859) (lf 1044942878038360132) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 954857684640038923) (lf 2483134469) (lf 2483134469)) (node (lf 12684992683) (lf 136354475212896) (lf 12684992683) (lf 12684992683)) (node (lf 130855776895174) (lf 8412724220483030745172) (lf 130855776895174) (lf 130855776895174)) (node (lf 1693419988264583272) (lf 693629114774667272) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187975) (lf 139647037456470) (lf 1187975) (lf 1187975)) (node (lf 105015642742935) (lf 136347495645224) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866671304) (lf 1103500665089097736) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326223) (lf 891789697402585100) (lf 3326223) (lf 3326223))) (node (node (lf 100066162565254) (lf 105558888153112) (lf 100066162565254) (lf 100066162565254)) (node (lf 9371810785588751548590) (lf 1026937269984591924) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1099004218327990436) (lf 1130511268944838682) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 7453223280784909303834) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 14227767348) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 900822186095870010) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648386740299874350) (lf 134702926594110) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3473789) (lf 1044942872669454404) (lf 3473789) (lf 3473789)))) (node (node (node (lf 188423) (lf 6040223755) (lf 188423) (lf 188423)) (node (lf 1433771) (lf 1053936877918584872) (lf 1433771) (lf 1433771)) (node (lf 48933972254741) (lf 1117018059967332438) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 891813890416492552) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 1144037459715145824) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 819749696221659180) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510305367) (lf 1130507969470382092) (lf 6510305367) (lf 6510305367)) (node (lf 3277083) (lf 8560009907512451268628) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 1117009263874179096) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559201) (lf 1144039658134208564) (lf 12953559201) (lf 12953559201)) (node (lf 16040648871) (lf 1130514567882424352) (lf 16040648871) (lf 16040648871)) (node (lf 3490133) (lf 882793493264105504) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 128655075131446) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 9371999934020294885434) (lf 119310502125765) (lf 119310502125765)) (node (lf 1949928) (lf 138001460625470) (lf 1949928) (lf 1949928)) (lf 123154362794008)))) (node (node (node (node (lf 155659) (lf 15033491552) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 116561655005256) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 954873077937373256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 134704670638160) (lf 2056419) (lf 2056419))) (node (node (lf 109960827576454) (lf 102263910252602) (lf 109960827576454) (lf 109960827576454)) (node (lf 3959873587) (lf 1144014369366392872) (lf 3959873587) (lf 3959873587)) (node (lf 5839052823) (lf 9372063010803357253738) (lf 5839052823) (lf 5839052823)) (node (lf 3187075) (lf 5682263784414951669772) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 94560953106456) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1144008871808548908) (lf 1564735) (lf 1564735)) (node (lf 15101264032) (lf 1130514567077117972) (lf 15101264032) (lf 15101264032)) (node (lf 3391797) (lf 891794095449096212) (lf 3391797) (lf 3391797))) (node (node (lf 516127) (lf 12482723880) (lf 516127) (lf 516127)) (node (lf 13490495683) (lf 9371846809433940754486) (lf 13490495683) (lf 13490495683)) (node (lf 15638241481) (lf 1103500666968145956) (lf 15638241481) (lf 15638241481)) (node (lf 3342697) (lf 101166210482214) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1204363) (lf 5771689995) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 15033172054) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 9150611991234194735176) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 7969660047360073564168) (lf 8121147479) (lf 8121147479))) (node (node (lf 11611021453) (lf 1144024264971190283) (lf 11611021453) (lf 11611021453)) (node (lf 11437512784544503578662) (lf 1144024264971190312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1103475376321282056) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 6051225687487578062860) (lf 3260681) (lf 3260681))) (node (node (lf 14228299908) (lf 123151745187864) (lf 14228299908) (lf 14228299908)) (node (lf 106115691372703) (lf 1026926274868150324) (lf 106115691372703) (lf 106115691372703)) (node (lf 55531981545509) (lf 1130511268676403222) (lf 55531981545509) (lf 55531981545509)) (node (lf 3350935) (lf 738672807629848598) (lf 3350935) (lf 3350935))) (node (node (lf 105563922088080) (lf 116559775957036) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630279) (lf 9371972910223507357750) (lf 1630279) (lf 1630279)) (node (lf 1126030764498763946) (lf 1130534359494672422) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3408249) (lf 111063023091786) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 1026915282100977708) (lf 9463472261) (lf 9463472261)) (node (lf 12684992677) (lf 139653278580836) (lf 12684992677) (lf 12684992677)) (node (lf 12396644407632502259728) (lf 9150611997831264501844) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136904835801273) (lf 720650712538939400) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302667) (lf 128649974726663) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 1144037459110920232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454554312) (lf 1103512759717183496) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211543) (lf 7231799298206673846292) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 954873077803057176) (lf 48929945346069) (lf 48929945346069)) (node (lf 9371806279240076607646) (lf 123151745466420) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15638225063) (lf 1130522264061280282) (lf 15638225063) (lf 15638225063)) (node (lf 3162443) (lf 882790194729222170) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 15301640244) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 9371900854828492554298) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 138002266783818) (lf 16040943823) (lf 16040943823)) (lf 3383707))) (node (node (node (lf 1237127) (lf 136348502523956) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 102258474123304) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 1144050653250650198) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711434936395595868) (lf 7305766411889671651336) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 9731940489) (lf 1144042956669141003) (lf 9731940489) (lf 9731940489)) (node (lf 11585104749883086422042) (lf 7379535393577343860780) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523620383) (lf 134699570298892) (lf 8523620383) (lf 8523620383)) (node (lf 3211553) (lf 7305649324896429572116) (lf 3211553) (lf 3211553))) (node (node (lf 10404369013426501148682) (lf 125351037157400) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 5570601027) (lf 837769592020877366) (lf 5570601027) (lf 5570601027)) (node (lf 1071984269831225510) (lf 1103509462792863776) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3391835) (lf 1044923081460154400) (lf 3391835) (lf 3391835))) (node (node (lf 125355869642914) (lf 116560715481146) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125705) (lf 8412616123096857378880) (lf 119310502125705) (lf 119310502125705)) (node (lf 974899) (lf 1130534361105285182) (lf 974899) (lf 974899)) (lf 11543830572)))) (node (node (node (node (lf 548883) (lf 15301640203) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 125357748158536) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576127045770) (lf 9150539933640156676168) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1859763) (lf 138004682096720) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 1026922976333217803) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 102260621656104) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603593) (lf 134704670924888) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 6272559594774731063308) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 116553870016536) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 9371972904725949218860) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876195) (lf 1130531059751780372) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 972858889278717972) (lf 3522869) (lf 3522869))) (node (node (lf 10671579287) (lf 704552) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 9150539923744552026166) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801067) (lf 1103512761596231716) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457387) (lf 101166478917674) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 123151745089547) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 17046683734) (lf 1417261) (lf 1417261)) (node (lf 647243) (lf 1026937269984608340) (lf 647243) (lf 647243)) (node (lf 17114800375) (lf 828744803935240200) (lf 17114800375) (lf 17114800375))) (node (node (lf 385041) (lf 1053958868151468043) (lf 385041) (lf 385041)) (node (lf 101717107957911) (lf 1026937269984591912) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 1103486371437723656) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 7305631306099873546252) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 100061329932312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911309487) (lf 109957203165236) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076773038304280644) (lf 1130531059885998102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506497) (lf 891813891356016662) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880453079184) (lf 125355869110316) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027664488512300269574) (lf 864793388808405050) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742821) (lf 1130511270018580522) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 1044953873154637912) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 100059182432267) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 94561490010152) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107619411) (lf 128649974726742) (lf 6107619411) (lf 6107619411)) (node (lf 1121530463204868280) (lf 7231862342004387381256) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1695879) (lf 139647037456474) (lf 1695879) (lf 1695879)) (node (lf 136902151184567) (lf 819749693805723692) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584816600607743361050) (lf 1130485979237498892) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 8559964871516177481748) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 1053952271081603096) (lf 18143619751945) (lf 18143619751945)) (node (lf 21475368992) (lf 125351037190196) (lf 21475368992) (lf 21475368992)) (node (lf 16577798343) (lf 1130493677161185312) (lf 16577798343) (lf 16577798343)) (node (lf 3178833) (lf 7305649331493499338784) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 102266795671606) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1053944574500323386) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958063) (lf 138003206307928) (lf 1958063) (lf 1958063)) (lf 1105944))) (node (node (node (lf 22541666230281) (lf 837769590141796363) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452263) (lf 123151745187880) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 1144037459110920282) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 882780299124572168) (lf 2007229) (lf 2007229))) (node (node (lf 1187977) (lf 12214255640) (lf 1187977) (lf 1187977)) (node (lf 105015911276715) (lf 7822320301741961707564) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288354633530064926) (lf 1130485979774369812) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3227943) (lf 7305658332095684329492) (lf 3227943) (lf 3227943))) (node (node (lf 102264984453258) (lf 123151745499160) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624713411) (lf 8633913996089433210934) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1130496975964553252) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 891813892295540772) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1026926274868330560) (lf 128106595131529) (lf 128106595131529)) (node (lf 811091) (lf 1130534361507938372) (lf 811091) (lf 811091)) (lf 12214255627)))) (node (node (node (node (lf 1138821) (lf 17046757502) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 14227783764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832672909) (lf 1026930672914841672) (lf 14832672909) (lf 14832672909)) (node (lf 958565) (lf 5903624711100845686792) (lf 958565) (lf 958565))) (node (node (lf 1269899) (lf 900825487650652224) (lf 1269899) (lf 1269899)) (node (lf 1387172460461703204) (lf 105558888153128) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769431) (lf 1103464381204840456) (lf 66526963769431) (lf 66526963769431)) (node (lf 3416479) (lf 7305577262904345001996) (lf 3416479) (lf 3416479))) (node (node (lf 46732801155093) (lf 954857684640038936) (lf 46732801155093) (lf 46732801155093)) (node (lf 96111964126363120197550110) (lf 1026920777309929524) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925347) (lf 1130491477466808342) (lf 1925347) (lf 1925347)) (node (lf 3359035) (lf 693636811356061718) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 15704342568) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 1116992771199778870) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261412394) (lf 138001058676774) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309935) (lf 972881985465417790) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409359877) (lf 94567060111404) (lf 1409359877) (lf 1409359877)) (node (lf 1351139264859291684) (lf 16643981402) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 909391) (lf 1008922871206723668) (lf 909391) (lf 909391)) (node (lf 17114783927) (lf 7969669054559328321544) (lf 17114783927) (lf 17114783927))) (node (node (lf 647199) (lf 123154362794070) (lf 647199) (lf 647199)) (node (lf 135802102669479) (lf 6040502312) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 1130512367248523272) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 8781388846397831544844) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 102260621656088) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200551866527) (lf 1144024264971190324) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304034852) (lf 1130494776270176282) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 909809593470238742) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 12214255668) (lf 2885984291) (lf 2885984291)) (node (lf 927851487757353094) (lf 9150449853951027707962) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826438324271) (lf 134701583564842) (lf 69826438324271) (lf 69826438324271)) (node (lf 3375485) (lf 8560181070686570725444) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 116557292929076) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 94563771711528) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1053965465221333078) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 828753600028393480) (lf 1007707) (lf 1007707))) (node (node (lf 7600842271574581133446) (lf 1026943867054456843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644513974) (lf 1026915279751774252) (lf 16644513974) (lf 16644513974)) (node (lf 6510321749) (lf 1130493675819008012) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 828750302298767380) (lf 3522841) (lf 3522841))) (node (node (lf 10330573015638421454868) (lf 116554273030168) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691389089) (lf 1053965465221333044) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040878247) (lf 138001058627616) (lf 16040878247) (lf 16040878247)) (node (lf 3375445) (lf 972878685319921696) (lf 3375445) (lf 3375445))) (node (node (lf 55528894275619) (lf 12214517814) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 1053944574500356154) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485263) (lf 138004682702958) (lf 140203773485263) (lf 140203773485263)) (lf 109960223064088))) (node (node (node (lf 79791760533807327459983364) (lf 1008906381149601846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953428113) (lf 837769590141796392) (lf 12953428113) (lf 12953428113)) (node (lf 9003002018649834406036) (lf 1117021358502264922) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523735103) (lf 7969885227341442498568) (lf 8523735103) (lf 8523735103))) (node (node (lf 1812111379) (lf 14227767320) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 8412670155297269645356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288929) (lf 738671711003901972) (lf 6510288929) (lf 6510288929)) (node (lf 3408169) (lf 882806691967041556) (lf 3408169) (lf 3408169))) (node (node (lf 2214846487) (lf 1053965465221333016) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 8265006136212335362102) (lf 14161600707) (lf 14161600707)) (node (lf 66527500509225) (lf 855774097408770084) (lf 66527500509225) (lf 66527500509225)) (node (lf 3514795) (lf 855774094523088932) (lf 3514795) (lf 3514795))) (node (node (lf 10846928731713944436742) (lf 116561118134336) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1044945627757707400) (lf 1026926274868363328) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023669) (lf 1103500669249847366) (lf 2023669) (lf 2023669)) (lf 13422878792))))) (node (node (node (node (node (lf 286725) (lf 1138774) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 128655746220096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 9371972915721065496640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023651) (lf 138002265931850) (lf 2023651) (lf 2023651))) (node (node (lf 900799099506311300) (lf 954865381221548043) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 1008906378532012072) (lf 1466419) (lf 1466419)) (node (lf 5973401623) (lf 9150639026026098540640) (lf 5973401623) (lf 5973401623)) (node (lf 140204511772862) (lf 1044909887320621064) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 12013707411) (lf 15704342552) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 1116987273641639980) (lf 12685107373) (lf 12685107373)) (node (lf 15101296856) (lf 138001058529300) (lf 15101296856) (lf 15101296856)) (node (lf 3391789) (lf 7305793440084505690132) (lf 3391789) (lf 3391789))) (node (node (lf 253979) (lf 11543085096) (lf 253979) (lf 253979)) (node (lf 55531042054213) (lf 900819986804178998) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040041) (lf 1130514568150859812) (lf 2040041) (lf 2040041)) (node (lf 3457381) (lf 1044925280483409956) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204359) (lf 105562176487464) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 136353669906516) (lf 129205167055019) (lf 129205167055019)) (node (lf 14765555852) (lf 1144024264971337800) (lf 14765555852) (lf 14765555852)) (node (lf 2007253) (lf 7305577260705321746440) (lf 2007253) (lf 2007253))) (node (node (lf 1206973497100812292) (lf 109960223211592) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638307680295) (lf 109956934729768) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 1103472077786349576) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 8781316788803793485836) (lf 3178761) (lf 3178761))) (node (node (lf 14228299922) (lf 109955995041816) (lf 14228299922) (lf 14228299922)) (node (lf 106115691405487) (lf 102260621656116) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 138001058545686) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 720658409120333846) (lf 3277119) (lf 3277119))) (node (node (lf 87046201075363972919787536) (lf 102266124582956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369543813) (lf 1144014369366687798) (lf 15369543813) (lf 15369543813)) (node (lf 131407411765419) (lf 137999850012710) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424627) (lf 108863999836230) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 94563771711499) (lf 2483200005) (lf 2483200005)) (node (lf 11611234445) (lf 139653010145376) (lf 11611234445) (lf 11611234445)) (node (lf 12396644407632502259728) (lf 9150593983432754987092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583256) (lf 8559982879317617229832) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302673) (lf 139646433148939) (lf 1302673) (lf 1302673)) (node (lf 135802505322647) (lf 139646433181736) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007636) (lf 1130522262853320712) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227925) (lf 7969903243938975268876) (lf 3227925) (lf 3227925))) (node (node (lf 819742003734659206) (lf 1026926274868150296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9371810785588751548574) (lf 1053958868151468084) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1099005867796758692) (lf 1130512368456482842) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293511) (lf 7453250302382673575962) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 704564) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8633977048683239768122) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538449985582) (lf 138001461477438) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3506557) (lf 972886377069412422) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319495) (lf 123154362794036) (lf 319495) (lf 319495)) (node (lf 1433767) (lf 1116987273641295912) (lf 1433767) (lf 1433767)) (node (lf 102762974726248130400632900) (lf 1144039658134208598) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007725) (lf 101164197216264) (lf 1007725) (lf 1007725))) (node (node (lf 2214731785) (lf 1144037459110920203) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909034) (lf 8412535047308448284716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523620443) (lf 1103490769752735756) (lf 8523620443) (lf 8523620443)) (node (lf 3293467) (lf 6125057704176870785044) (lf 3293467) (lf 3293467))) (node (node (lf 50031738707987) (lf 1144030862041055256) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526433) (lf 1117021358502264884) (lf 12953526433) (lf 12953526433)) (node (lf 16577519783) (lf 134700912476192) (lf 16577519783) (lf 16577519783)) (node (lf 3539285) (lf 891800692518862880) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565667) (lf 139650191573046) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147973) (lf 9372062984415078187066) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007735) (lf 1130522266477199422) (lf 1007735) (lf 1007735)) (lf 128649974185995)))) (node (node (node (node (lf 286731) (lf 15033171979) (lf 286731) (lf 286731)) (node (lf 57727112224777) (lf 13422477384) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198019) (lf 8265096218100487585864) (lf 13893198019) (lf 13893198019)) (node (lf 2056403) (lf 138003205521488) (lf 2056403) (lf 2056403))) (node (node (lf 109960827576452) (lf 1008908577555300359) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550856883) (lf 864793387331960872) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 137999045009434) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 5903624713299868942348) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 3489988632) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 8412724198492798189612) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709823844512) (lf 81372115501076) (lf 123709823844512) (lf 123709823844512)) (node (lf 3424565) (lf 7969885233938512265236) (lf 3424565) (lf 3424565))) (node (node (lf 10805829787) (lf 12885426216) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 954863182332723254) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712016073) (lf 1103509463061299236) (lf 16712016073) (lf 16712016073)) (node (lf 3359083) (lf 972878685722574886) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335435) (lf 6040125451) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810634) (lf 15301640278) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 663631) (lf 9371972920119112007752) (lf 663631) (lf 663631)) (node (lf 8121147447) (lf 8559955857719852957704) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988677) (lf 116557292945492) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 116554004594728) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972287513) (lf 1130496974085505032) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 6272586616372495335436) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 125351036878872) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 1053947873035026484) (lf 140200686117047) (lf 140200686117047)) (node (lf 59930430971973) (lf 1130512368188047382) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375425) (lf 8781388851895389683734) (lf 3375425) (lf 3375425))) (node (node (lf 123156108132496) (lf 11543429164) (lf 123156108132496) (lf 123156108132496)) (node (lf 98530627489893313900199942) (lf 9150639002936354357302) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030764498567338) (lf 134702523826218) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424633) (lf 972888582535184458) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 1026915279751708683) (lf 10000343173) (lf 10000343173)) (node (lf 11611185293) (lf 136355146301546) (lf 11611185293) (lf 11611185293)) (node (lf 1728595) (lf 9371972926716181774420) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933528) (lf 7969714090555602108424) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1695883) (lf 128649974726667) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 1117018059967332392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869851) (lf 1130534357481406472) (lf 6241869851) (lf 6241869851)) (node (lf 3227927) (lf 7305586274501646270484) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 109956934729752) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 128649974693940) (lf 1581121) (lf 1581121)) (node (lf 16577847529) (lf 1130531060154433562) (lf 16577847529) (lf 16577847529)) (node (lf 3195211) (lf 8560172040397571784730) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 15704342580) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 102260621885498) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943791) (lf 16443179088) (lf 16040943791) (lf 16040943791)) (lf 3539327))) (node (node (node (lf 1368199) (lf 139646432870411) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 105557411659816) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 1026943867054456922) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056413) (lf 8560145008904202862600) (lf 2056413) (lf 2056413))) (node (node (lf 10805715085) (lf 327704) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559979) (lf 837764094731173932) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523571287) (lf 137998105182220) (lf 8523571287) (lf 8523571287)) (node (lf 3244321) (lf 738671708118220820) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 128649974693912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 837769592289312822) (lf 5033746499) (lf 5033746499)) (node (lf 1108013066850189478) (lf 1130531060557086752) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3440987) (lf 828753601907441700) (lf 3440987) (lf 3440987))) (node (node (lf 1026915284114751620) (lf 12482953274) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 954868679890862144) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007715) (lf 1130514570298343492) (lf 1007715) (lf 1007715)) (lf 11543085067)))) (node (node (node (node (lf 548899) (lf 15704342539) (lf 548899) (lf 548899)) (node (lf 58827831894059) (lf 128656283091016) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832722117) (lf 9371900862525073948744) (lf 14832722117) (lf 14832722117)) (node (lf 1728691) (lf 1130531064315183192) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 1053944574500093963) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 1053944574500093992) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 1103458883646619656) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 828743704692031500) (lf 3260675) (lf 3260675))) (node (node (lf 29138736029715) (lf 5771690008) (lf 29138736029715) (lf 29138736029715)) (node (lf 69823216705591) (lf 900819985864507444) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 1130534358286712852) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 1044916484390387732) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 737320) (lf 12819095707) (lf 12819095707)) (node (lf 14295834821) (lf 9371900852629469298742) (lf 14295834821) (lf 14295834821)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162479) (lf 972878685991010346) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7158066364012550996100) (lf 125353386082344) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 15033172058) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1053958868151484500) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 7231799291609604079624) (lf 2040055) (lf 2040055))) (node (node (lf 385035) (lf 1117009264881107028) (lf 385035) (lf 385035)) (node (lf 105015777091751) (lf 1053958868151468072) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769369) (lf 1130507969201946632) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 6272631652368769122316) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 1026920777309929496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911309471) (lf 1008916274136809524) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076773038304280612) (lf 1130534358420930582) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522881) (lf 101165136740374) (lf 3522881) (lf 3522881))) (node (node (lf 123158188531856) (lf 128654404042796) (lf 123158188531856) (lf 123158188531856)) (node (lf 13490512067) (lf 864793389076840506) (lf 13490512067) (lf 13490512067)) (node (lf 7315742765) (lf 1103490771766001706) (lf 7315742765) (lf 7315742765)) (node (lf 3539321) (lf 1071975470918910040) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 102258474123275) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 819749693805658152) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 136347495645270) (lf 14295916739) (lf 14295916739)) (node (lf 2056315) (lf 7305649318299359805448) (lf 2056315) (lf 2056315))) (node (node (lf 1433759) (lf 139646433181707) (lf 1433759) (lf 1433759)) (node (lf 12886417590) (lf 837764092583641132) (lf 12886417590) (lf 12886417590)) (node (lf 1810525) (lf 1130488178260787212) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 7453178241490100633620) (lf 3408153) (lf 3408153))) (node (node (lf 48930482233365) (lf 1117002666804314136) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691421881) (lf 128649974726708) (lf 106115691421881) (lf 106115691421881)) (node (lf 16577798311) (lf 1130494776672829472) (lf 16577798311) (lf 16577798311)) (node (lf 3244369) (lf 8781388857392947822624) (lf 3244369) (lf 3244369))) (node (node (lf 8338730055520019054755) (lf 105565330604086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 1144016568389910586) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718415) (lf 134705745166440) (lf 17114718415) (lf 17114718415)) (lf 196619))) (node (node (node (lf 40134926016521) (lf 900819990092513334) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583343) (lf 125351036878888) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 1053967664244621402) (lf 121510599237829) (lf 121510599237829)) (node (lf 1810621) (lf 7969876220142187741192) (lf 1810621) (lf 1810621))) (node (node (lf 1319057) (lf 12482723864) (lf 1319057) (lf 1319057)) (node (lf 105015911211163) (lf 900814489246040108) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1130488178797658132) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 747678907372978196) (lf 3260711) (lf 3260711))) (node (node (lf 837756402512576650) (lf 128649974726680) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161584323) (lf 9150422830154240180278) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 134702523777060) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 101166076264484) (lf 3342687) (lf 3342687))) (node (node (lf 30239724216359) (lf 128655343566906) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906121) (lf 1053947873035206720) (lf 128107668906121) (lf 128107668906121)) (node (lf 811059) (lf 1130514570432561222) (lf 811059) (lf 811059)) (lf 12482723851)))) (node (node (node (node (lf 1204357) (lf 94560953106443) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 14227816532) (lf 102816082665643) (lf 102816082665643)) (node (lf 14765605060) (lf 1117002666804428872) (lf 14765605060) (lf 14765605060)) (node (lf 958549) (lf 6051198663690790535176) (lf 958549) (lf 958549))) (node (node (lf 1400971) (lf 105562176700480) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703188) (lf 105559156588584) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287348761) (lf 1130485978969063432) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122309) (lf 94563771711512) (lf 46732801122309) (lf 46732801122309)) (node (lf 96114251527134608856825886) (lf 1053942375476805684) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1859779) (lf 1130493676490096662) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 6051252714582900473878) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293657) (lf 16643981352) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853765) (lf 1144014369366655030) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288167125515646877738) (lf 1130507971215212582) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342703) (lf 1044939579503476798) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 94561490010123) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 17046683738) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 1026937269984641108) (lf 13893198023) (lf 13893198023)) (node (lf 2023607) (lf 8559964864919107715080) (lf 2023607) (lf 2023607))) (node (node (lf 647215) (lf 123151745466379) (lf 647215) (lf 647215)) (node (lf 135802102669463) (lf 123151745466408) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762026697) (lf 1130514566271811592) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 828755799320117260) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 1053944574500093976) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833775) (lf 116554004594740) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108474179749) (lf 1130496975293464602) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162439) (lf 972859988790345750) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 12482723892) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 9371810782835944980538) (lf 1646665) (lf 1646665)) (node (lf 1648386740300103726) (lf 138000118448170) (lf 1648386740300103726) (lf 1648386740300103726)) (node (lf 3391869) (lf 909834882237677636) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 116553870114827) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 94564040146984) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 1117015860944044118) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 7305658325498614562824) (lf 1007675) (lf 1007675))) (node (node (lf 1187857) (lf 1053965467167572064) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 1116987273641361452) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 1130494775330652172) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 7305631310497920057364) (lf 3162395) (lf 3162395))) (node (node (lf 10330573015638421454856) (lf 1008922871206674456) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953575585) (lf 1117015860944044084) (lf 12953575585) (lf 12953575585)) (node (lf 15235342503) (lf 1130507970812559392) (lf 15235342503) (lf 15235342503)) (node (lf 3391829) (lf 1044936279357980704) (lf 3391829) (lf 3391829))) (node (node (lf 29140078370853) (lf 12214550582) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852041) (lf 1144016568389943354) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773485231) (lf 1130511271360757822) (lf 140203773485231) (lf 140203773485231)) (lf 116557292929048))) (node (node (node (lf 79791760605864921497911300) (lf 1026920777309929483) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1581229) (lf 864791188308672552) (lf 1581229) (lf 1581229)) (node (lf 9002984002601856041108) (lf 1144042956669141082) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 8560181037701221892104) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5570207763) (lf 704536) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 8634031084182186917932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510223393) (lf 1130493676355878932) (lf 6510223393) (lf 6510223393)) (node (lf 3457321) (lf 891813891221798932) (lf 3457321) (lf 3457321))) (node (node (lf 4228128799) (lf 1144037459110920216) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 8412580088802280210486) (lf 15235342531) (lf 15235342531)) (node (lf 1621353596925313064) (lf 1130507971080994852) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3539297) (lf 7305793448880598712356) (lf 3539297) (lf 3539297))) (node (node (lf 10846928735012546469894) (lf 12885606464) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1044953874296258696) (lf 1053947873035239488) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2056437) (lf 1103509465343000646) (lf 2056437) (lf 2056437)) (lf 14228185172))))) (node (node (node (node (node (lf 548869) (lf 737291) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328513094792527882) (lf 9371999937318829768768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023635) (lf 1130531063375659082) (lf 2023635) (lf 2023635))) (node (node (lf 900799099506311300) (lf 102260353220619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691421747) (lf 1026920777309929512) (lf 3691421747) (lf 3691421747)) (node (lf 5839151175) (lf 9372063005305799114848) (lf 5839151175) (lf 5839151175)) (node (lf 140204511707326) (lf 8560262102494514708488) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14161191059) (lf 16643981336) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 1008900880974168108) (lf 12953559213) (lf 12953559213)) (node (lf 123709823844512) (lf 1130507970007253012) (lf 123709823844512) (lf 123709823844512)) (node (lf 3457325) (lf 882786896194338836) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 426024) (lf 4228112407) (lf 4228112407)) (node (lf 11953868501719538221060) (lf 900819987072614454) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908937) (lf 134701180911652) (lf 1908937) (lf 1908937)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 116553870016523) (lf 1335431) (lf 1335431)) (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 8412724213885960978504) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 7453151213295266594824) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 1008916276754251848) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 1026930672914726952) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 1130493675550572552) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 5903633720499123699724) (lf 3211529) (lf 3211529))) (node (node (lf 116558232961156) (lf 116553870114840) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405471) (lf 1008908577555300404) (lf 106115691405471) (lf 106115691405471)) (node (lf 59930162520133) (lf 1130507970141470742) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309887) (lf 7969714098252183502870) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454623) (lf 105564659515436) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 9371954895824997842998) (lf 125908377182341) (lf 125908377182341)) (node (lf 129207851638955) (lf 1103509463195516966) (lf 129207851638955) (lf 129207851638955)) (node (lf 3252619) (lf 972886383511928902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 94564040146955) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 128658162139236) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513254010252492816) (lf 9371954912317672259668) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1693419988130267224) (lf 828750301493461000) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433745) (lf 123154631229530) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 1026943867054456872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006204616) (lf 1103509461182251016) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277077) (lf 6124994653782087483412) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 1053947873035026456) (lf 18143619768341) (lf 18143619768341)) (node (lf 9371810785588751483038) (lf 1117009263874179124) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040927459) (lf 1130514567479771162) (lf 16040927459) (lf 16040927459)) (node (lf 3342663) (lf 891813891624452122) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 737332) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 954865381355978810) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958123) (lf 134703463465030) (lf 1958123) (lf 1958123)) (node (lf 3539325) (lf 1044943972181082182) (lf 3539325) (lf 3539325)))) (node (node (node (lf 581639) (lf 125353386082356) (lf 581639) (lf 581639)) (node (lf 1564847) (lf 1144008871808172072) (lf 1564847) (lf 1564847)) (node (lf 102762974726248130400632852) (lf 1117021358502264918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007709) (lf 972878683709308936) (lf 1007709) (lf 1007709))) (node (node (lf 5435957257) (lf 1053967664244621323) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909018) (lf 8633895976193365557292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523620439) (lf 1130512367516958732) (lf 8523620439) (lf 8523620439)) (node (lf 3326235) (lf 828752501322055700) (lf 3326235) (lf 3326235))) (node (node (lf 10404224882845061103626) (lf 6040502296) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 1144042956669141044) (lf 1597507) (lf 1597507)) (node (lf 1108016365787955398) (lf 137999447359520) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3359063) (lf 7969885240535582031904) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565637) (lf 105565599039546) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 7822320312737077985344) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 1103509464806129726) (lf 974947) (lf 974947)) (lf 136348502523928)))) (node (node (node (node (lf 548875) (lf 15033524320) (lf 548875) (lf 548875)) (node (lf 1333122667058069512) (lf 13422510152) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 15772278987) (lf 8412670170690432434248) (lf 15772278987) (lf 15772278987)) (node (lf 2056371) (lf 134705744511056) (lf 2056371) (lf 2056371))) (node (node (lf 1138699) (lf 1008908580172857402) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 954865381221548072) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 138001460928574) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 102258474024984) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 9150593961442522431532) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 137998642053140) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 8560181044298291658772) (lf 3473717) (lf 3473717))) (node (node (lf 10805829783) (lf 13422362664) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 8412670160794827784246) (lf 14295802051) (lf 14295802051)) (node (lf 1925227) (lf 1044925281758674980) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 1044936279760633894) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 9328869416) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 15704342614) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449747535) (lf 116554273046612) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 8781316786604770230280) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 1008922873824018516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512780695877238806) (lf 116554273030184) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865689) (lf 134702523547656) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 828747003226963980) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 128649974415384) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200686117039) (lf 954873077803057204) (lf 140200686117039) (lf 140200686117039)) (node (lf 59930430971941) (lf 1130514567211335702) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408193) (lf 828753600967917590) (lf 3408193) (lf 3408193))) (node (node (lf 123158188531870) (lf 11543461932) (lf 123158188531870) (lf 123158188531870)) (node (lf 12027628456416746422278) (lf 9371999931821271629878) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1126029114627145898) (lf 138001058709546) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3449251) (lf 118759604551760) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 1053936877918584843) (lf 11074084997) (lf 11074084997)) (node (lf 12684992653) (lf 139653681234026) (lf 12684992653) (lf 12684992653)) (node (lf 5839167571) (lf 9371999948313946046548) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521933496) (lf 8560009900915381501960) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302663) (lf 128652189450330) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651826838) (lf 1144039658134208552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107586587) (lf 1103463281961631756) (lf 6107586587) (lf 6107586587)) (node (lf 3277079) (lf 675621313334919188) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 1008916274136809496) (lf 48930482233367) (lf 48930482233367)) (node (lf 21475369022) (lf 136347495612468) (lf 21475369022) (lf 21475369022)) (node (lf 16040927431) (lf 1130534358689366042) (lf 16040927431) (lf 16040927431)) (node (lf 3260747) (lf 1044919782925271066) (lf 3260747) (lf 3260747))) (node (node (lf 15235080355) (lf 16643981364) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 1008908577555529786) (lf 48933166964745) (lf 48933166964745)) (node (lf 2089199) (lf 16845832272) (lf 2089199) (lf 2089199)) (lf 100064618266635))) (node (node (node (lf 1630343) (lf 139647305891892) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 116553870114856) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 1053965465221333082) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 7305793433487435923464) (lf 2056381) (lf 2056381))) (node (node (lf 1187981) (lf 11543085080) (lf 1187981) (lf 1187981)) (node (lf 105016045559963) (lf 8412553061706957799468) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523538511) (lf 1103509461450686476) (lf 8523538511) (lf 8523538511)) (node (lf 3162407) (lf 8560027921910960783380) (lf 3162407) (lf 3162407))) (node (node (lf 86871821664394) (lf 136347495612440) (lf 86871821664394) (lf 86871821664394)) (node (lf 6644359235) (lf 8264979114614571089974) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365787725990) (lf 1130534359092019232) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3490139) (lf 7453250307880231714852) (lf 3490139) (lf 3490139))) (node (node (lf 125355399856260) (lf 12482986042) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668906181) (lf 9150539929242110165056) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007699) (lf 138001863278660) (lf 1007699) (lf 1007699)) (lf 1105972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644104312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 136352864600136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13624713357) (lf 109957203279944) (lf 13624713357) (lf 13624713357)) (node (lf 9224480056518695862450) (lf 5460866824533992112136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 614411) (lf 1144016568389681163) (lf 614411) (lf 614411)) (node (lf 837769598262853778) (lf 1144016568389681192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106603545) (lf 1130480481410842632) (lf 48934106603545) (lf 48934106603545)) (node (lf 3285391) (lf 7010429357724455305228) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122323) (lf 125351036780568) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216705583) (lf 100061329932340) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789635) (lf 1130488178931875862) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 1071938082557263892) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 15033172008) (lf 12819095703) (lf 12819095703)) (node (lf 15369576645) (lf 1008906378532274230) (lf 15369576645) (lf 15369576645)) (node (lf 109412288176133265261609034) (lf 1130496976098770982) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244399) (lf 8560199070791429079082) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1089541) (lf 128652189450280) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 15301640282) (lf 59926403915789) (lf 59926403915789)) (node (lf 647239) (lf 1117009263874195540) (lf 647239) (lf 647239)) (node (lf 16712130743) (lf 7305586267904576503816) (lf 16712130743) (lf 16712130743))) (node (node (lf 385031) (lf 1144030862041055243) (lf 385031) (lf 385031)) (node (lf 105015777091735) (lf 1117009263874179112) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 1130511267736879112) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326221) (lf 7010501415318493364236) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279848181766) (lf 1053942375476805656) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200551866551) (lf 1026930672914726964) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678058756990325784612) (lf 1130491477735243802) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3547567) (lf 972878684648833046) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 8265006138411358617658) (lf 13893181639) (lf 13893181639)) (node (lf 7315693613) (lf 1130512369530224682) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 891820483728162884) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 105562176487476) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 837764092583575592) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 139646433181782) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 738665111048454152) (lf 1040507) (lf 1040507))) (node (node (lf 1695903) (lf 139647305891930) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 94564040212524) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 1103469879031496716) (lf 6510321755) (lf 6510321755)) (node (lf 3424537) (lf 6051252713483388846100) (lf 3424537) (lf 3424537))) (node (node (lf 48929945329673) (lf 1144024264971190296) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575613) (lf 136347495645236) (lf 12953575613) (lf 12953575613)) (node (lf 15637995687) (lf 1130496975696117792) (lf 15637995687) (lf 15637995687)) (node (lf 3293521) (lf 7305658338692754096160) (lf 3293521) (lf 3293521))) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1008908577555562554) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 138004280049768) (lf 17114718383) (lf 17114718383)) (lf 9060024344))) (node (node (node (lf 40134926082057) (lf 954863185621057590) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433773) (lf 136347495333928) (lf 1433773) (lf 1433773)) (node (lf 119311307415701) (lf 1117018059967332442) (lf 119311307415701) (lf 119311307415701)) (node (lf 137455329837244) (lf 8560172030501967134728) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1204243) (lf 12885426200) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 8412616112101741101100) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321697) (lf 1130491477332590612) (lf 6510321697) (lf 6510321697)) (node (lf 3309863) (lf 8560036929110215540756) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 139646433181720) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 9371783759039157452854) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738601) (lf 138001058660388) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408225) (lf 972878685588357156) (lf 3408225) (lf 3408225))) (node (node (lf 88858040197222780681601030) (lf 139650460008506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044953874296258756) (lf 1116998268757917760) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 679987) (lf 134703462613062) (lf 679987) (lf 679987)) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 9060122664) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 123159530176596) (lf 102815948431523) (lf 102815948431523)) (node (lf 13557596300) (lf 1144024264971305032) (lf 13557596300) (lf 13557596300)) (node (lf 958517) (lf 6124985639985762959368) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 1008911878707740736) (lf 1663115) (lf 1663115)) (node (lf 11363716796102272647188) (lf 1026926274868150312) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882121) (lf 1130488177992351752) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 666609716033650700) (lf 3514795) (lf 3514795))) (node (node (lf 10182981044251920580612) (lf 1008900880973791256) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 96114251527134608588390430) (lf 1144014369366392884) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859747) (lf 1130494776001740822) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 6125039690877872898070) (lf 3473723) (lf 3473723))) (node (node (lf 10625612834976808763408) (lf 17046683688) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907571875973) (lf 1008906378532306998) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176132714901618730) (lf 1130511269750145062) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3482023) (lf 891820490707484740) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 819749693805658123) (lf 4630585349) (lf 4630585349)) (node (lf 1351139264859242508) (lf 125359358771296) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 16040714443) (lf 1053958868151517268) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 7231817306008113594376) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 125351037157387) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841255) (lf 139646433148968) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930377) (lf 134699301863432) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 101164465651724) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 1144016568389681176) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551833759) (lf 116554273030196) (lf 140200551833759) (lf 140200551833759)) (node (lf 1099005867797004484) (lf 138001058578458) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3211591) (lf 1044917583902015510) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 12885426228) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 7822320309438543102010) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648378493627121710) (lf 1130531061228175402) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3416479) (lf 8560199085085080240196) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 5771788299) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 1008900880973791272) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 1144037459110920278) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089211) (lf 855785093397463048) (lf 2089211) (lf 2089211))) (node (node (lf 1140957193) (lf 1053965465221333003) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 1144008871808237612) (lf 16644571321) (lf 16644571321)) (node (lf 1843421) (lf 1130496974353940492) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 720657309608706068) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421438472) (lf 1026937269984591896) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953559225) (lf 1053967664244621364) (lf 12953559225) (lf 12953559225)) (node (lf 16577847495) (lf 1103490771094913056) (lf 16577847495) (lf 16577847495)) (node (lf 3424597) (lf 8560145022098342395936) (lf 3424597) (lf 3424597))) (node (node (lf 55528357437477) (lf 123157516910646) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874249) (lf 9371954898024021098554) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718415) (lf 1130512370872401982) (lf 17114718415) (lf 17114718415)) (lf 9060401176))) (node (node (node (lf 79791760605869320014209030) (lf 1116992772206690358) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417361) (lf 900819985864507432) (lf 1417361) (lf 1417361)) (node (lf 9003002017000365523092) (lf 1144050653250650202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388927) (lf 909801896888844296) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1812127763) (lf 737304) (lf 1812127763) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 9150539918246993887276) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287299617) (lf 1130494775867523092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 101165002522644) (lf 3195179) (lf 3195179))) (node (node (lf 270367) (lf 1144039658134208536) (lf 270367) (lf 270367)) (node (lf 14161633475) (lf 8633941017687197483062) (lf 14161633475) (lf 14161633475)) (node (lf 1908965) (lf 1103489671851704356) (lf 1908965) (lf 1908965)) (node (lf 3375461) (lf 882795692287361060) (lf 3375461) (lf 3375461))) (node (node (lf 10846928735012479320070) (lf 12885639232) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044953874296242312) (lf 1116998268757950528) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007267) (lf 1130531063107223622) (lf 2007267) (lf 2007267)) (lf 14227767307))))))
set_option maxRecDepth 524288 in
private def p31719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e4377c0bf014a1a6635c87b70d611a2e37786f70d161a64352874521911a4e34990f78d7a02fa87ac0bf0d721af434586930d4a1d04864d0c900f943ce05f83af0d7a43c63d38740a1df1bdc3b98744a1db01940338da0a1d706dc11850e9837a07e2873c36d09160eca872c02f0461438e2ca836d09a2102a838c09b20e143863668132a1bf03dc07f90971a7943766a2901d1a8d436e03c8003026533f6041804d009e33f286cd07b1a7d435e0268082a1ab433c05f50cba19602fa869c7a70d9943462458d24a19f1b34866c7a70d79432e35f90110265432600383aea18f024c04a8d3ca18b026483650c38f6e1b2284ec063213943060368082a17f018c01e80e5029a42f603c80bf20df41bc35250b5891604e2851c27100da0ad410246e38f321b8a840c6630cc2072c11841f183e2376c347c6630cbe0d6415a834283e342f46ca868f216a36ac0f88207217d07c60f88dab2182428c34782451b82095c04a80650cc6197c83580bf0d7a1a4c379907305464202860c68f215a35bc85a80e5217f33340258ff8a10342041a150bd8d1e093485150b9869a0a8c1a1508ba1161bba843c181026541d63db86ee8d1f1a3c06590868d1f33c485190ad1ade038413380910cde42e46e08253217a421c0678197032a34d46a7868f029a051c85f468f81fe018c83590750cc2197c84d80bf04ae36ac10282a302661b24365868b0d1e1ba436f81a102d2059c2728215149d42fe68a8ccd00b2408285ec2670cc6197c85e9081068d42f667890a3215a35bc01790971a9e42e46e0866f04a6070c6d5825700ca00cc07090750122198406b8197082634d4704906b01fe1d3e268874ea1771ee436f50b999e2428c8568d6f01c241d413380910466198c330865f048208c46ca802f0066010c84b8d4f01461ac434586dd21020d1c06b8197082634d470490b781fe13440b450b5a146198c32f80c5018e09ec1a350b38cc2407420b8e031be6384c1b483bf215d42c63db873ca15f10ac0338185017e1ae435e868b0d261d4c3a0844509c60eb23a7c169017e1b7c34bc7b90d7500260b486df0dc61a3c34b86bb0e9e02fc0048404a15b0644331865f04ce42ae1ae8346a147428c6ed509b81fe018c84d50a9a0de1ba2853c6630cbe4296133834aa0cf183c301806b00da0b3483350a38cc6197c1338359068e42860628282a13f198c32f819106b60d1a84ec0ff017e426e35c86bb0d7a1a2c34786930dd21b7c36681a102d2138c09a509981d6020a84bc1950e31425602a80aea1271b3c848c7990de9423e0998079211b1b24845c7b70d4941f63318661013a41f2844c6990ded421e331865f210242161338346a107012c041478f8f7e1e3a840c3591bb541fe15b813ca0e3198c838507d84da08b20f8d0751ade41f46a781811a6a41fc6ed41eb83d6007c0f8507f8cc6197c15b835b068541f60bb907b8cc641e604d8170a0ef0fc47f8507582ee198c0bc817b1a9e34d404d9070a0e706f40fb5071821205d2837c7b70d7141b602980aea0d7198421b843320d3380c80e8e08a0cf198c32f80cf01a20d2a832c0c5018e0d2a831c06d04e241860e18204a0bf11dc093505d8afe178a82dc60b0bfa013c0288542a0b301440435057804200cc0f447bb8f7619aa7ecc0f101051c6633186a3813605d21a2c6291fb10d0e1a280d506851a86312839509c211e234dc6a10e310aae173871b0e3a1a8c34d87090f521c5c14d864304120aaa821d0430e3541560e681cf0c2d40d631084bd20691a7e34f87b2a0a7189433b503da07a1c6a828c7ab209f1efc385469d8f5a1a74398834ea09b1a2c3a984468ca318dc31082d30ca1412e3bc869f0e660d4281dc621207507260e48034a0931a8c3965047833a0d4238ac7cb0e2941162c685e28f931f24821c7cb0e11402e14e870d8cd6402c38646458c321912820c13105591e963d285f88ebf1ebc3af46d98d3e1b623adc75b0ed31f2c3b4503f8ed240f63e587a8a0771614326503981ea0a0a81bc621206b163432647678f961d9a819c66305f60bf4149822aa0631ebc386502f850209e406d502d84da08a2815c26b045540a627083a1083914fe311853ea04f1874249844f08c940960e381c52035408e17d901b013a0714136822a848f07141238228a04301a480fc0f30105407604f843d06f2104a17fc663060a0bfa80dc66305fd1c863db8720a033197c1838676a02f032406b81aca02b01bc1dd408580d203c404250138e8640463cc86ce8aa715242a98616a01f03340698034a01b19ac3c1900b8f5e1f020e4c1c70392185a804c06f087a0eea803c64b099540160c781aaa007041c22c500189be10827ffc42908913ff6078818f03593fee0788ff980d2020a7fbc0f100d20fc404241b589be10920d7c1b5018a06ba329c4bf0ca53fd631086529fe7188431986509fe301a4079808687e701a41f980869fdf111439e8fed8f6e1d4a7f5c4d119793fa6335834f0f7a1efc3974fcb8f821a7438687bd0d361eac7e54fe78f961eea7f2c26f04593f8e0e582289fc3186432185351fbf1eac3c0c7bf0f013f7611d866b0e0e1e7c3e14fdb89be19da7ecc6430cfa3f5e3d48fd58f961f227e9c6190c56128c3224fd1822205ba7e7c6190c5a19127e6c45508ae00d27e5c6450bd60a6a320c6190c81) (ReplayFast.packedGroup 6 0x141c18c874b0c1e180c1648d3b041635345b2c64b05bd1d2e15582b91a7d0c668a18507063201cc6a080611a2e2dcc0a682651a6e03d414182330e9606aa4a3c7590e561ada3a5cd17030e197c33086630196420469e90c704b21d2c6a2848b17ea2f4c1878c688e970aac1518661203a351c21980bf0d761af436087b90f4e1dcc37f874d0d9a1e6c10c80150022102c09c856309da17146a745078a0e018415582a30cbe198433190ad04ce34dc1a3894701ca05dc0cb8d17029a01ec35287b70d921d2c09b81330916002c0098d45203a351c219840b09da260a283d14300ee25d218ccd410cbe1984331831883b3352c28381d907ba35223cac3710775141e6a5866d0cbe198433190ad04ce34dc1a381971a2e141c5d741d983b235346a5808919ea450c6a087951a762dcc103810116bf34e4596c05902411e5603082ab04ca251c596879500f6054469f82b91a2d1e5635287b70f2a17846a48d4f04c210bc33d85c0965b039c6a44947807200f466a87e59a721c2e077824d050507662fe86030ae6193416f8d3e82ab0264077824d2129022669f81d91a72055432f86610cc6022464f8069009e020c06380c5140a293c4fa8347061e350223dc7ad0e61022604481550556197c330866316522d9c596892f061e05246a082b71a2d02260aa8d3f05be11ec0448c9e88f707640aa82ab22860b7c23d814902ae345c6a582b90c9634ec1058d4c88f7195432f86610cc6260c49e8947061e44920ecc1550556450c32f86610cc6076469f82df0112327c1038d3b0d1e0ae46a08d1702920c664c1893d061e251a044c1130cda17f4330860d00d224dc23d847f097a014404441d982aa0aac8a1865f0cc2198c5948b67165a24bc69f830f05be350415a82b71a76345c104814b1a9a192c6a541558556450c3308d3f05a6076464f80690e1624bc5b2831916be35341b280f31a6e022c0aa83f51a951c2e0ec8c9f22860c6469c81e100d21984079808320b6291a18cc1d90632327a380c1cb04d608c218ccde5204107661558d3f05a6044c64691430cbe19843319049130624f43f2892f130207643df87ab169a08341058d391a76080413e8de503d107661448061191a0aac15191430caa1c2c38e829b05ce0bac0ec81dd040e0c5c18c82191a761c0415c87a71a2e1b34891504982a60d9469b4de5822619b42fe86610c1a017423f8b99939a24de482811b14450aae32f8661055624dc5cc8315149d33f61328204991f190c645c66b0f561efc3de46fd8f3e1bf263ac0bf20de01ea633c08318c300740b94baf890a13ec62d4bad818a033c86b4b7f80d604040a0469f8d3e1d8a58ec26520c10aae15589378cc2198c4fa471b8cbe198c1ac834285571c6c82482ab126e19841ac8b7e926f1c6c69f819521b11c6e6e2866105562c7464791450cc20aac32f8baf228617f4305865505120b9c38d87cb0e121ea414d829d03ae07845d485410ae62d345d6864b126e052c6f24b4d8c52190a155d0490caa197c330866305160aac0eb8b4d0686323c8848b2c969b2d346e290a7032a34fa5a6c359055645146a083651aba41ec0eb80cf018a25d48a5814d19fa32d23b5c7bf0ed50aae645828b228619541558b4d0c3e0b9c38d87cb0e120a6c0f08c670bfa182c8a6866118ea13b46304b4d991619845aa84ed16990aae31791430caa18641558b5f0c861eac3df871d22552d7e2fe860b0cc215cc2bb854116bd0aae30c828b0555322e14591430caa197c330914f1916186431682ab16cd452e8a58149009e32d28a7c28b0cc2197c5b3861f0cbe450c32a866305ce1c6c3e58709229e371469f90a5832a42928a7c66d0bfa182c32f86610c1a2d9c4c1829b053a075c0f081130236322462785410c9611ea824c65517320a2c82482e6a29b16242a04c678cbe19846458c7b09da319a4bac65f0cc2260c4ba84ed12d9452e0a381491aba3fec65a4b998cc22e8c32f8baf09da2e628a4d0d30e011eb63d787aca28f1b0405f51459a8241c469351438cc2266a8a0d0711a7d1d763df875ca27f187c144829ca27b104c6f0513b846236c2603c0650cc2198c83981f721d634f25b9cd3b1a82183c30186610cc6345c16882a7180e2dca89cc3591a7d301e32f866122720c3418a8c06a273197c3308baf061e2dfa824c34f20921c6a89bc289053544d604d86610cc608bc116802f01aa1c627e5cfcb0cd544ce0c6907aa0e3064c8385131813644b6331912ca25f026c331803b1a0e44b60818172a2570a2c18a82e6a25303b486250df9a7a16546a34feb9fd6327a85ac0631b6e437c0c490b4a21b10dc219910ca24f197c3318197056e0d2a836c0c5019641b2892c61f224941fe035819720fd44961449108a1ff43fc68b81791a35448e09980ff01f233d2890c6f503fd1a5e10c80bf0d2e1bfa88fc6611b7240746db511d837a07fa88dc7a70de544666908d01195a445e0a48132a22b065c15b9110a2271e9c354511180d6050a887c661197a407465d510d9b4640746d0510b80c602fc8678138a12f03dc07f9096a2130a6c82182e6a20f1f2c38d510586e6109284bd0971a75440e3309101a03a37e287fc17b030234da87ec6630cbe183c3018191213e0b341a546b38f721aca7f3c5f90cd63f9c3d050fb8f721bfa866d0cd0de543e603290e8a193)) (q (ReplayFast.packedGroup 6 0x5340bb8cf50d9e1e6437a86c90f6e1a9435881f301ca1f9437780e5018a0354030820704160a0c1198d9f2242097c67f85e11b7e41846c84d9f8126035406586610cc606dc00282310146337a67fcdc120c236523f2c061029a05dc67a86cf0f32455a0f9c14d02ee035403081f319ea1b2436787b70f321a9437a87e5040e44ac3858d73037a095c0ff47e5829a039403086ef80f200140fd41f3829a03940ec817701aa07cc8478257225634f20f9c1d901aa081c3f241d981aa032c330866303e633fc8a6818d212a1bbc0ec88bd887610b421b906b0e97158c6fc46ef8cda025404b8d57223e122c2848dbd09fa22f20ecd095229a06340ca817700c207646d88d5701ca1d2c37780be8e9742546ab866d0cbe198c1308dc10ac614246de8db709fa122c62f8317179d1bbe8a6818d212a355c6cf86ee83b345340c6907120b61d2c0a681d8a0b7416c6cf914d032a05dc06b80cb00c219843318173006203dc20981330d9e1e6435f8743017e096412d8de11bd6158c8738ddea0b706348b346ef8d7a1e9c36686ee9b3f07cc06a80cb0cc2198c82d8cff99fe45646cb4cff83e633fc886914d031a35540a681951b3a428c0b0831902ee018404a8259017e1ae435e87b70f4e1a943a08d9f1b4616546d590e71b42153c6d4807b07be369267fc03b226233fa8b0c061007e0f6c03d4d9f83e644348a680d701960184330901d082636841b3837309160eb41e28d9ea21b1984886515f84c2370282dc2a301aa033c065866320b608128aec3c5075d4536838915b032a349c0f98d1f212a348412c818d1a3603940bb8061012a02fc36087730f361ae43db875321d634d42a885631a6634b469883d1225b13f422550eb8cf6170a0f9c18d032a41c40bb80d500c207cc68d8d2701ca09748ad915d22be02fc66986b90072458286dc0d501961984331907303ee43ac6ab508f80c226043b986f703ee0044002908e9303018435686d121b507d621d906a83e726040fa9071032a183c30181f305a2197c896914d1515433686681fca29b07d483881950c1e180c0f982d1031a19b427684e50a122e5a896c98103ea41c40ca860f0c0607cc1688a829303058418c8195040e082c4c0912d1afa458c6f4512d831a081c10581f520e20654307860303e60b44030912d22ae1e648a6818d22d642a68548d6ca2df197c3318ba5061e2db28a6c18d040e082c8b381f520e20654307860303e60b4489681bd012a09740fa817700c210ec05f914d0d7945b66b1901d1ac145ae36786eea25b19b432f916922da19b432f8d910bc236548b58d8893030634103820b03ea41c40ca860f0c0607cc168834d130244b48b4916f1ae609f489a516f831a19b432f916da0c236fc2f08dc11b7a45ae284867b09fa2e9a8b4cd5720c2354a8b3c0e522cb039c6b3512d84ba07d40c6817700c2455c3cc86cf0e4a0c7c3778d6d0cf642a62f08d6e8ddf05dc06580610cc60534377498183ea06340ca8177019601843318d5d1afa05348308db122ae1e6436786ef930204ca0fac161063206340ca817700c21bbc153912d1aba081c10581f501ca05346be8de920c236c404a9163069a17846f58de3087613f405f90a90349458e8308db101ae0354065866d0cc21c2c2f08deb0b2a3784882d10508251bbe838915f19a600e48ad81951a4e09740c68d1b01ca05dc03080d522ba1bba8b0c7b70d6202928afd07122b60654693825d031a346c072817700c203548ae80bf0d721edc352913119e600ec0a98079040e055468e515d812a0244690912b19a5456e3308433086e34bc80e8d2ca25b06340ca80d5019601843308663054e44bc6ae80e5029a01e435287b70d721b2489682571b62456682d8230a25b06540c68d5d029a03940bb80610cc244b468380f9026a122c6ef901d1bc2025c21980bea25b032c896515784ae06f489050a58cbe198c85241418c1e180c0a9814d1a0a3494080806b027e05040cb82c8a2ab0adc38d51539aba0d6416f5151837a453c18d831f05c619ec6a685e11a9d453e391914d8f4e1bcc0ff5143a286353a830c1c520c1452e0358140a2870b8c6e0513980d6063c09f47478e561d1a892c2552256365c12d9124a25702643308663048a08b2892c5e11b55448e34c80bea21307140f450d98d7602fa86bc36505bd3fb605f844b1fda1ae2853c2690bc5428e07291331aa9425604e8700a10311ec1a9506f81de0a0a830c6610cc60274120822e8e9705243a5505b805e05ca824c1c32145379607f8975829a25d26a5c63f05bd33de88986b499eb03fc0994c8d85c6085a5fac65f0cc62fd2630c06d16392fd60ca9084969b18645a64bd38ba2178a0b8c09b0cc6099414180c502e12ebe04d866318c12dce187834e86330224899831896bf19bc330866304a6098c11847018cc2198c380498181ee05ca38ec7bf0e3925d603080e502f6067c099893da1a61bb23a5c1531a350c66044897520e20c640a9814d226233ca18cd0711a3605240ecd13119ed02260448cf503b201a4026901e83b3327c0ec913903b2022467a8c8d0556450c30786030cbe198433183191a2e0b2c16882d306ca34dc0a68983127a26044978289053a1c4c39b87b5169a083469c80590386141e13e81e88633022467a810122861d2c69d820716bd0766155914303b2) (ReplayFast.packedGroup 6 0x2fc35d87b90dbe035c065866105c6059c0b5801309a2382480e84131c060dcc6f983c5215e384a391c43b070e07640bb80d7019601843308723063234ec5d990c721be02fc80e84130d7a35141b383730f4e350c3a0915c976707640bb80d5019601843308663046244ac83081b719aa34e40488739840e425a391c43b070e05dc0308093017e1af43d387410e461ce435c87b70d620c6c0cb80d5019619843318bfd0cf62ecc2688db9045a44ac11986f519d12ff604980d5019619843318db1045a44ac11986f519c52ece32f8a3c96d719ec2688a3c8e73035c06a80cb00c219843318401082600cc1b38373046236cc8ae911e8e4710ec1c3817700c2024c05f86bf0f321c9435d87b90e9a0c6c0cb860b0c061984391901d0ae11c8e049843b02ee0aa46f084d109df165420442a98caa197c33086630cf60b8c5ee832117c6134426784cd0b2616446d18c91054b0aa41528fe6870f0c6c0c79166863707cc0ec8d170196035c330866301aa0e1c69082310066104c69784d11a3e071468e820722b60c6c049817700c219b4354909704ba349c87e8d1b1a62142427e8ac0870f07cc8ad8d1f0636076468b809302ee018412b83871a6a13bc0fc86f70ee61b0405f86a981ce34c2277c20b0bc234ca1c3c1f31a3e095c8ad81d91a2e024c0bb80d500c2197c33083871a5e13442ca8c7d0cf6349c87e8d1b01ca02fc35d87b90e9a10221c3c31b03b2345c04980d701960184330901d082634b4018802106ce0dcc695803f078a0ebc39e873f0f6e1ee439c868d070e005c22d80fb024633ca18dc0d50196198433181b7037a08c469041f38c1e180c09681f30d522ecc5fe830b054e0b4418d8c0709de037c185812d03b2066407f82a704ba035406580610cc2198c5b582e30e4607dc0db81b904624412391c1770dee1bcc3b987a70da21c8c09c831f09ce13b436481a7173d13be153831b180e03fc049825d061604b40ec817700c2066460081b903ee1bdc37987730f4e1b043688723017e04e4277831e980f09740ec817701aa032c60386f70de61dcc3d386c10d5a1c8c18f867b1a9e07640bb80610bc235246a680e7085a0f7c05f800100f90c6e153825d03b205dc030820704160c6c69c906122a234f218dc207054e09740bb80611ad245a40de82e3229e0c6a6b4c207054e30065b582e318020d944ea4c019b5e41846bb4b6b8cc62dac5b64bfd8d5207cc0ec8c011aba35040498bfd040e082c6e2836521352ff60ec8c011a8207cc6ae86a9176637141b28bfd1bd6198430586030bc235a42b64bfd83b235040498d9f02ee0354030866104be10ec0fc86f70ee61b043a280bf2122037c6f08ce309a244ac5fe85951b6135a680e8de109a22a72600c0d5025a07cc35481d921fa34dc6b4905b180141f613e907ca0b70d646ad4d6d8462355a6b4c1d91a6e03fc0498177040e082c6ad91691ada35a438d4bb383e604b40ec80d51766416c6a090fd1a6d416e07f809317660d3435481f3025a05dc06a865f0cc6416c103820b213643f41a18d5b22d235b46b4c2a322ce095c854843b221612146b4864b22a5426e0bb80c501aa01846cf8d7d1bd20a0c830870b0bc2458c1198db119c637ac12b80df08761a5a82dc0d517660d3435480d7019619b433086631802416c6cf809302ee01846f180e7085a425e05f86bd0f4e1bcc0fc509181ae032c330901d0826377c1b3848b086e0eca3d1c7bf0f4617e282dc2571b6208c4895803308261082600c0ff0d5207cc09680d500c219b432f866321fa0d0c1518c0120b6095c6ab912b0841416e03080ff1802358c219809302ee436c37b87730d82459405f4c0182ee035c06a80cb0cc2198c80e84131ac200cc24582310272355c3678257212241ca5d9c6a9025a183c301830b05a22eca5dec65f0cc62a2c53dc30f14f52ece153916f0cbe2dac18789e496d7197c3318b7709da2daa354c1f3025a076406b80d50196183c301865f0cc2198c69d8d5521fa0b446ce86a916f213446d1901d08263684019848b0462365c1718b6b06262f525bcc65f0cc645bc186831317b91aa60f98d5501aa04b487e8d9d0c1e180c16881d91a76035c06586610cc61aa46cb8231045a00cc2098da309a209f4364c65f0cc62de4600831517691aa60f98d5501aa04b487e8d9d03b234ec32f866305c61aa45de8bb509da2eca354c1f31aaa0d946cd41f38d92416c0f986a905461c6c6cd46a98d92416c0f9909712e907ce0f982a3029a03940bb871b213635dc89086a90f4e1bb40d284fd1b9d426e0ec8d3f01260534072817700c241846d7909b04ae02fc2168433086e440c6e541f383b2379469f835903e544860308207007a01e2882ccdf02aa35ca851c2e306351f963f2822c8d93197c331834d0d920a8c1a1905b83b2066c09681989b3f035406586610cc606dc0de913a8d930d340a680e503b205dc06280d500c207cc69d809319ea1b2436787b70f321ac435286bf221a02fc6cf8d71007a01e41068da90506449411980a319b9367e0ec8d3b01260d3407280c501aa05541418cdd0fcb08cc37ac03901451bbe80e856c83e7053407281d902ee035c065866d0cc207cc37783190dea34e48308d3d04ae423c1058d4d0bc2353c88290de8deb0534072817700c2081c0dc89810ee61bdc0fd46ef80c2))) (q (q (ReplayFast.packedGroup 6 0x7cc84a90c702ee35846968def829a42726a1c1f303b2066434784f30ac6372218ec1f309e634cc84a8cd303b2431c0bb8061032e33cc1718259017e1ae435d87b70f721d4c36f86ff0e9e059c0088217046607640f99095218e05dc03080bf0d7e1e6439284f3018a03542688d1d0cf644ec18e4d3383ea34ae2b1842d1bf1347633090688e9f13cc0f985510ac635846ff874f1bf133ce3308ddf203a13446f04cd389a2447a279c1d903e64254863817700c234cc21b84f31a9e34f46a1825b017d16ee2ca8de089e713cc6698cf3086e34cc0ec81f3212a431c0bb80610b75334e2798cf3086e34cc0ec81f3212a431c0bb8061033207c466980bf04b634ac07f8d2099a73474279ccf309e634cc0f990950cc206446d88deb19a6349c2458de10b2a134462945bb9bde02fc32f8661033216ec0f84def99e613cc0ec81f3212a431c0bb86bb0f721b7c0b480ff2136349a6d9cdb104b637aa695c1f3212a07640bb80d701960184330819903e2096c6ab8d21091613448a78db90d9e104c3cc836706e61d0c1d683c51b65347635e87a70d9a1ae43db86e919e607cc0ec817700c2197c33181990d1e356c68e814d033e42e467a4d1d99e610dc06b80cb0cc21344697841321ea0dcc6954cf389e610dc69981d903e64254863817700c2065c6d88deb04b602fc35d87b90e9a334c8718de099a707640f99095218e10dc0bb806109e634cc6f58db104b602fc06b80cb0cc22c7620990f506e637722ddc25b1a42122c62985bb18ad13ce21b8d33075607640f99095218e05dc0678061061643f405f86bb0d7a1afc3dc87a70f321b7c37f87410ee2350c6f7818f09e6059c706801101f603fc10b8cf304662c748948d1d046a334a279c18f03e642540ec80d701960184330914305c613cc6de8d211b720f2c245841306ce0eb28a9c0d7018a032c3368661015e008402b84130839453633d83209c1b197c3318dc11aee348258ec60f0c16180c58e82cb0ace0d942c282de9a8710dc69981d901ae032c3309131082643d41b98d429bdf454c0ec81f3212a431c21b817700c234cc87e80bf0d761ee436f866d05c644f40b38013229a0ef41e883cf079638447068def0b0a14248ab80fb1a1d455e23b84caa2a707640f99095218e10dc0bb80611a6643f405f86b90f6e1d4c6de8d57079644b28a8c1490269453e030814d026945360ec81f3212a431c21b817700c234cc87e90f2a27b018405f86bd0f4e1d041e28369075d44ee1a6828297ab197c3318bdd17aa13442458d2ea26307cc84a81d9224b0c64886d0df1a9d44162ca840a96d7197c5b544f382ee063c690848b0cf6134427950fd84b2457a87ac6bd0f4e1d041b3806122b9438615182049a6710dc06b81f30aa2076484a90c702ee032c0308d3321c238441e590dd088d438669980d70cc207640f99095218e05dc065806107a2437487090f507620ebc245836706da104c697818f1ac543d686381770e821e9c35e80bf04b2111c6de50e18336018406580d702ee07cc84a81d9218e34cc1e890dd0616033c0cc912d1b7a09646b8820d1b12373c15c8b1ca1bb19843aa87590f4e1cac3a086c3075e02fc1b3836d04b2436e2098db8a0d7431c69e8d4904b23fb627e8fec9a6707cc0ec8d331a821a3c69f4d3383e615442dc817721b637a47088191032e0f2c854906b1a65436e03083d121b643746ae8de3031e349c24583b10e7b413439e50dd83e61a3c0c88d5aa1b70f440bb806121ba065c86d906b81fe41aa86ec0d7019619846f184fd08961d543d38741075e0d9c1b6913ca1b7066c0f981d90332426e3478d24a123444c3aa506b80c20534245813520260ec282dc25905c6004c00a816d0806086a6cfc033040935de245867b17a935c603090f49adb03fc0b34407802a101a6b4c48b221533a63d390e09767053467a43878d7202fa18dc57f03d507ce18d818f03e6355407281d91a76024c5d9817700c2443405f86b90f6e1d4c1c385e11b5236943a7c4fd07be112a0f9cbb301ae0354330831b031e07640bb80cb00c2198c67481f31a6e03943a78d1b046200cc0db8413212e025c6a34d1ba18e34f40de90968e9f1984219843721b907ce6748bb30cc20c6c0c7817700c2024c0f9874f22ca425c219843722d91d3e06a80cb0cc2198c0db81bd1ad907ce0498ce91766035433081770196018430586030cc603940f985730ada0eac80e8d1b036e00440de8231223e10cc3a74d1ba12e10b468bc4331c0907ce072809319d22ecc1c3817700c207cc0dc9097085a30062f08e1083e707cc1c3831b031e3002674c1f3070e16e418d818f03b2081c10590a91802301e2f08d4c98031984336860b0c06198c2f0856d1b221424708901d20c213f47038dbf09a22ff61718bd683e72ecc1c3831b031e065c0f9817700c245146ae8d9f012603945fe9097041617846f44bfd8cc210cc21b8de1203a377a5d9c3870636063c0cb866d17fa09746ae85e11bd214246f1820b17652ff61c3831b031e065c3368d551b3a09646cb85e120c236a46b885091b4a08345d9c4fd132d0e1e18d8197070e1c8e391825f04c23672391cdab04ba37aa1c3c3870636065c0ec817701aa032c03086610cc61c8c6d58d4f1bd641ac0498bb31b8208c40db81c50e7236525d9c1d91a9e024c0bb806120d6) (ReplayFast.packedGroup 6 0x1c941318db90552099c6f042a984ca13441548e08854b134470280e70046382426684cf03ea0614049816b00c2197c331904d0e7236e412d80bf0d761af435f87b90f4e1e6437f86cd0e4a0a9403688991bc20d2c15182c3215a426c5d98d629133382432f866305c619ec44c80db01ea164e702866d0cbe198c2848d6309fa2f7a152c16b0cbe198c15290b91bc10a966d181bd04b632440c280930caa0b8c33d821704360c842da859305491ce603086610cc6027438082311b4606dc0e2825f0e723612826c4d11c0a039c0118e0903ea0614049816b00c2197c3318443075641346dc825b017e1afc3cc8725215e33cc85cc34706b2372a857c4d11c120aa484fc5570bc50aa60c2825b0551413606980cd0046134470481f5030a024c0b580610cbe198433187010462368c01781b7038a097c6c280bf040e1af43d386f303ee0a8c09e834b21360a9c6f04bd58416425a0f9c42900c20db40f945bb80c207ce1e583ae833302fc82686b8804709a40114165833202fa011c16b0cda19842dd8023013e07ca011c65f0b76008c0b284d102d619b43318de11c0a0d1c85689750a12358c448c4fd112125d6817835920cd16ee011816509a219b43318441087e37d46f085bb21362f5424584e5179e42b4284416582d619b43308165013e10fc0f9c4130052427a0b2c16504b225d426881850126018484d8e0501ce10b405f86b90d7a1edc3d387530e821bcc3548df50ac6368c153911c82cb13440c280930cc205940f9809f087e00a4209497580d605ac336866103e609644ba809f087e104c84fc0db1a870dcc077842492eb13440c2809300c23814073842d017e1ae435e87b70f4e1d4c3a086f30d5237d42b1854f1b46381c10590e88d5310b407380610796112c27183b0877719b421041f389a2061404981651aee07cc88f41658cc2198c6dc809d0e0208c40db81c51a85058e89180a28047008c049866102c6027c21f841306ce059412a82751bc61aa467941658cc2058c04f843f0cda104c1b9842500520eea0b1c02309a242bc0b2816b0cbe198c84d8de104ea0d2c1a382a3069a25d46b1909f1b95008e26886610cc60b8c0b18027004600a406880d30462436a857c66300d6058c8578cf304ea05ac32f834709a216ec04f843f0502036a857c4d100d6058c33085bb013e10fc2098367215e095413a8d331bc542be33084d10b76027c21f866d08260dcc212806b077705ac1dd45bb9bc209d48938dca82c713440b180930cc2198c17185bb19a60274380826f046206dc0e28d431aef198c04e866104de08c4019843f0825350e0308e051b463614073842d04ba1ce22ddc2e302c607ce0f9843709a2024c0b5866d0cc2076404f843f08260d9c1b984250b7603b469980db04de36f20ecc0610cc2198c6dc8e05013a1c0413780e703b107ce21b84d1012605ac33686610cc607cc04f843f082600cc1b38373084a16ec6998dbd04de08c2699c0930d53039c1e590ae8b7709541ddc0ef01b507ce03086610cc6358c6dc8e0501ca0274380826f03b308c41e58da3038a09746c280bf040e00f40ccc6bd222601f20b5c1d902d6039c6a48d330d5205ac07383bb220606640c8865f0cc2198c6a18bdb17ba07cc33d85ba83e707cc0b580e707761d2c7094d43833206440b580e71a660b8c6f14d3383e605ac073874fa12a36f2354c3bb02d6039c88184d11c0913ce32f8db11a423704245867b18ad0eee1dd8199031e06440b580e703e642546de8d311bc60b8c709865f0cc635da1ddc199031e06440b580e703e642543548dbd0776198c6f182e309162f321ddc1f3212a05ac0738dbd033206446f182e30332063c0b586a903e615441d580e701be01c43318ced1c22134424583d11c0a2f0420b83fa8333459c0b5c1f303b21984279816b1a8a40742b1913082d713cc0ec81f3212a431c0bb8061033205ac0c781911bde34cc05f86bb0f721b7c37f874d2172158c33090b9203a438c3a783bb01fe05b41718d428e9f34d43a78deaa1c7447c85b8d20a17334b46db8ddf0e9f03fc171816c8777349c697905b220905ae0f9909502d61d3c2798def03e2096c3478dae82d71d3c0f984f31a6606640ec9095218e05dc03080bf02d61a3c0cb81f121c642e46ad8661203a07640f99095218e05dc03080bf0d761ee43a686b90f6e1a940cc8d25029a0eec8828dca8777035c067806106ce001c1dd83bd00f5438e2798dc8a17307cc84ed0951b5d05ae35d87b90e9a1b7c86381770cc205ac0b480131c1a0b8c6ef8deb203a44146f04e0d8d761ee43a68d9f880a447a6b6d01d1a8713bc6f0474f83e613cc69981d9212a431c0bb80610e9e350c3ac81970e5637bc361c6c3017d066627981d903e64254863817701ae035406780cb00c219840cc818f032233cc6f78cd31a660b8c05f86bb0d7e1ee43cc86df0e4a38346cf901d1ada426e2688d2ea0d3134468e4d9fa12a334c17186611c06134433d8df50642104c1518d9e9c1b07640f99095218e13cc0cc81911bde05dc0308d33017e1ae43db87530aa2158c6ff8df907be111a6f7cdef04b2096c6ef85631bd537be84a8db11b6e158c87e4db3877a0eea18ed0fd1b6506660f9909509e6334c0ec831d0332350c0f8825b1a66431c0bb866109a2383480e8d631bde34ba706c4f303b2)) (q (ReplayFast.packedGroup 6 0x198c1a383590e02373a3f2d0cd017d1c0627784410cc6099c0b5865f068e0d643808dc88e73095c839470189de10fc331826702d6197c1a383591b960db40f98023012644ea277c4ef1bc613bc38081f583ea198466d901d1a2d1c060c1809309de1f945ea87230046197c3318d9507561c048948661203a0eac0c1809316d6447c13187388e03060c0498061017e1aec3dc874d0dfe1b7c01187011b3e34725eac16b19b609a40378d831b4a36f412e81bd17a91f960c184ef0046024c030865f0cc2198c06680d918021c8c05f86b90f6e1ac4709867b17ba0b8c6de87e519d9367e82d84049803060c277809300c210fc2208e051b4a37e41b6825d017e1af43d38741075e0f446004ce7813a098c06d46c185c6222a277c02301260184330904d09de10b43608d9d1bbe0614037901d1bc2367c39180bf0d721aec3db87b90d4a1d3420283671b66339a6cfc16b04d217846c18de91b620f7c12b8d908d8313bc826802302d61b043918d9f1c05376e07a80da9b3f024c0c18061017e008c32f86632256367c1718bdd0cf605ac5fe91571bb5367e03786bb0f721d34011809302d636a46cf512b8d761ee436f81830046024c895515781ea4562701c65f0cc6380c33d8bdd11a60b8c6db8da984c6360a360c1830046024c0b580610cbe19843318cdb04d201bc80e85e11b061b048ab8da91b2e0f7c12c82e3017e2f7435c87b7179a1d4c273844aa2af060c011809300c2097405f86bb0f721d346c883df080a381a6c8c0610331347e03080bf0d721edc352807d000a425a360c183012601843608da907be365c68f8259017d360e3308663013a08b46bec27f01b5347e0b586b90f6e1d4c225912d09ea355407a81ac8d8300540c1809300c2097405f90970d76082c10387b91c0e364436f86ff20b641846df44efa09a008c04980610cc2033406c84270d82377c0c2901d088237843918cf1017e1ae435d87b70f721ac43a68405000e347c2778db09a3f198433181a3045a455c6714ce78cc24074030866d000e01f41038d7d02aa1082360c427209a008c04980610cbe1984331818319ce1c8c05f86bb0f721d346c1901d216e1b0468f912985c619ec5ee4d1f8cda1014893911e8d834134030802319ce109c04981830e4602fc85b8d8302d61aec3dc86df0d7e1e643b88661203a347c36087730f361af43d386f3002600540b681ff062a170a85bc6bb0f721bfc36f818301263474380905b22b5347e0c184270126368c6d5867b09e213d427e90b71aaa44a468f515b8d761ee43a684270046024c2028d1ca2b30d940d54d838046197c3318da11c0619ec5ee82e31b6e41846c182071589339e0c1842701b2033404986610cc610fc2208df51b42097405f86b90d761edc3dc86b10dbe1bfc3a68405000e416c6db81a3045a339c8abc233014d2ff633685090046198c6b7870109fa2ff289dc73f22631ee43a68404a257004c0b451298192034c3078603028606cc1b282c8a24f068c210512381a604fc881c183012603dc0b441d98306008c049801306da05b417181d8a1eb02fc8678134a1d30d9c1b690b51c09438e0b0865f0cc605e487f8d5d21b70b0c1a550b9a15a378a85ac6612167027c20950af868e0d646e7509b80da099406d504d8756336c6ff4ced99da068c6de4cdb8c16180c66d4dff8756365630586030ae133fe3a585630bc2112c1ef8dfe854b060c04982a497ab01842f08bd51c21336e2f0856c8e031af43d386f31b8202743808dab06161c8c0b580610cc2198c67f8263040e06e411881f7004e00bc15182a7027a34d249fc2a7211d1a4e2148df8854b03fc153910a8347098c895402380460a94349893f1b2a008c0fa8693054a336c49f8cf10126061412d81a31bc637ae3478dce8347099403080bf0d721edc3748661203a05ac0d18061017e1ae43db87530796111a49fc18501260b8c6f580e71c2619ec32f8663152e01cc49f4deb84b207d403080bf0d821dcc3cd90eb03ea198480e8e031c26379603086a9817e1af43d387410d721edc3a986a89b2b03940738de3215a359a0d1cddf034642b427e8d609a670a8c0ff41a38cbe198c6ef8347215a0d340d18d6099b7008c3018661054a407444cc60b0ae11a4e0b5865f0cc6226434990951b6209c41a5834705460b0c1a690ad192334846f28d568d271a4c13186930046226467882a502d6197c3318c9119b61c8c12f834706b2366a66dc661013e198c11881c5045a08cc80e81f5030a024c03080bf0d721edc3588cda99e307c46f5469391321984152901d004607d40c2809300c237046cb8db104be33c464886931a6533c60118dc11b2e097c66982a5013e198406c841306ce33c2699c6cd02d6197c331834b054642d469091271b5d226644c8263054a027c330889901b2104c1b3825519a633c66998dbc9133008c6488899212a334c66ed0951b7a0f2c0fa8093030a018487e81989923037c0738dbd225633b244cc02306161c8c15281f5030a024c03080bf0d721edc3588c911131336e89586f519da33746738cdb0796081c6b84c918cf6008c0fa8093030a0c2c3918061099d226604f80930cc2198c6e0822d046208cc0e28d95216600f40538cf0899f02fc36082a98ee61e6c2e142a5804613440fa81850126018470280e7054a095405f86bf0f32) (ReplayFast.packedGroup 6 0xf7c6c84b1d927616e47ff844707be13f485449759276212412c809500c210ac1e5893d8316066249dc02302d6039c3a0d07b1a91100e011818b088210fc21380d3019a212412c809502d6018433180bf0d7a1e9c366840311ae1d046a4907102ea34c407b81030916454468748d7804605ac03086631a8a41c40ba8d2d005e03dc0818d09029204cc1518cfc8e83008c0b580610cc6048c6a3907102ea34bc07b81030916454468544039092025412c818b084e018405f86bb0f721a34220843f019a100c46b87411c09100e04a8023063205ac03086631a8a36846fa8175037a100c07b8103002e00ec68448d78046062c21f8427019a05ac33181231a8e368c467d07102ea34bc07b82a71ad12126011816b1092425483d8d3c917b42c435246e9804605ac33086631a8236c404d86e8909322f4134816b1092336c03783ab0a9e360c88f8dbd1b2e36fc04b842904ba0f7c0c58d90909322f413480cd087e1104424888b0e9e062c12e8740917b037c0738cec8e83025c213802300c202fc35e87a70e82048c6a4907121ce34c2445c02302d619843318d450dd236da424c02302d619843318d3b0dd2365a3a7c02302d619843318d471b721ba6872817483e336e48308d848247018404b81f08047008c09180e50dd101ce1d585708047048c07380df0046198c6f18ced05c62a4c09180230cc601cc49d46c996f21b223a5cdf9203a381232ac2e3054e2db20f8c0bf0d7a1e9c3a081f2828302fc1b6819e8247050445e814104ca05ac09181f1030642e487141f1824605041329095012605ac030865f0cc619543a790ad068e0d2c1a682a305861d2c0f88c9104b602fc35e87a70d9a01846b38bb31a611d3e32a812302824254011874b1bc636f470987018cbe198c894468f9c2611046fc4655824605046f581231bc6024c0a090950246195434780610bc236f46f190e91c2209641e890f28cab048c0a090950046018432a8de302461a3e011865f0cc61a3c1718bdd0cf6384a347c1230e9e050232ac093087e38146f18dbd06da096405f819fa2621aea091c185033e1c040a0816b0cbe09943318347215a048c011866d0cc21424417897504fa233c1098848833f024c0308141033e37bc05f86bb0f721d3435c87b70ea64254011866111161a3c32a488b82460504132909500da008c0b586630ac633fc6ef8db709fa0b8c6b0888b1bb5067e0918141212a008c04980610cc2067c18e80bf0d761ee43a6868f1b6233c44688de1013e2c72347c1230282099484a806d004605840b5865f0cc61a3c07a80db1116235c33d91428d1f1afc3cc877102824254011865f0cc62ff433d8bdd09e213be17184fd1aad067e1e581230282099484a806d0046024c0b580610cda067c10a8d5d01ea036c1c5c099013e108210ac1d91fd9067e0a082650246197c2f0909500da008c049816b00c2198c10a80f501b6027c44588d7033e0c5c05f421587960eac011809300c201c433686610cc6142410a81f51aae02fc171819f11162f0c209838b07f5085627e912d118e4372091c14104ca42540b5865f0cc6048c18590ad06961a3c87182a30586085427781f1012601846d7825b017e1af43d386cd1a4a33d40a68d5a89df11046e441a5927a069210ac123028205ac32f82650cc60d2c161830b215a438c3479095042a13bc0f848d186da4412380c1410d1e4272277c3cb0046024c03084ef04b602fc35e87a70e8243441d84215824605040b5865f04ca198c1a582c3215a19b4284830b21c64254011809300c219842778701017e20bc10a8c7d18de139c629482f8cbe198c5ee8bd709ce2f32380c43f024605040b5865f04ca198c1a582c3061642b487180610d7a1e9c36687011ac634bc0a680ff091604d2380c6bb0f721d340118093080913be33685091aae348427e848b18a1048e0c28123028242542e8831d0046024c0308661017e1aec3dc874d09de19566d88ddf1ada33c2277c141212a174418e809300c202fc35f87990ee2048c064802302d642dc84a865f0cc619ec5ee84f105c613d427e81ad1aad048e0a0816b0246060c0c084ef1a4d048e0a090950ba20c74091440586da1012091c3cb0ba20504049816b00c202fc35e87a70e82048c32a84ef89de371232acd2709160ec2091c09300c202fc35d87b90dbe0f2c011865f0cc619541718bdd227a2f0c0b6867b1be603dc07d8d1500b60e54091465599ba0502277c06d057233f4017814483b319b40cd84fd0a1207620facd5d04b2355a0ecc65f0cc2198c5eb8c7318de085418b8db0833f1af43d387410d761ee436f81f30b7607646f04141828210b40fa4141828213bc331826702d6197c85741418282198c277826702d6197c1a390ad004619b4284819f1aaa13f44638974833f0614331826702d6197c1a383590616008c2fe86030caa067c67885e112ea193c46b882f11a2082c30c8344833f1ba40b5865f04ce198c1a582a3068e0d340cf46e982d6197c1338663068e0d648568d5a833f024c030825f017e1ae43db87530dd213f40d287e500ee44b20a0c4ef02d6197c1338663068e0d64856814102f2356a0a0c70109de07c4331826702d6197c1a383591b3605ac32f84ef04ce198c1a38359069a42b4049806104be02fc35c87b71ab61ba40a0819e8e0305ac32f84ef04ce)))) (q (q (q (ReplayFast.packedGroup 6 0x50c011868f1979050e0b5816902ea431c20287b90de2050c347c06b027e104e00e8fd882871104876806b004632a40de8d33028510162688441084e1d3420984051bbd104e213874d0dfe1b7c2688d9e82d709a403581750046104c64f8d491a6e03cc074816b09e7222c06d441382d2104c66d866d0a120eac134806b0046198c2798feb19e6134407982e31c0a358c44880da89e719b4284826900d6008c41782e3196a378c6ae80f309fa231c06d441382d205d40b583190826110e70280e91ac5104e171866d0a12100e268882e8633378c0748d5c833f008c65180e9198105a60358175218e008c6568db91b2e01940cf8dc1086a05a418c86bf0f321dc40118cad1b72370421a8d3d1b6219ec26884f109ea3ff218cc0bf063236f20b4cdb9033e370421a8d9700ca34f40ba90c71aae100c35d87b90dbe370421a84d102d237fc0098e0c880702fc0748dbc811b0144046419f804632b4079806b04d2067c06d802b027d067e6dc8dbd0852365c0328023195a05d48638441033e02fc18cc0e319be0c5e0259098833f36e46db836d1a7a134421490c7033d05d60ba825904ae36720bacb791b6105ae22090ed084e431c05f86b90d761af435f87b70f721e9c3cc87530dbe1bcc392816b02ea0c5c6a48d3709fa112218bc427088243b405f86bb0f721bfc36f86b90f6e1d4c064826905061784119831705c6378c6ae8ddf1bd20f248964317842e00440de816d09a2368a0bac0c900d6008c0ba82a3062e0c6464f4317819201ac0118317196a0c66041801d02790c5e064806b004604f400e910301063faa0bac34d088243b40ba90a3223a34ea0bac44121da44746ce416b8d761ee436f8db11b7234f4268912280e71e64363402382d641ec039817502d6197c331827106960ad40118d3e83332fd48528359059905d6039802302d6183c301865f0cc6099c1a3834b06b2450416640cd80c202fc03086bd0f4e1b348708132814f1b3c69a407380460c640b580610cc2198c18b80731a824514678809b02ea44bc01881031a0e0524053809504b616546f0901d0826377c213893b1bc60f2c0c48c74814f01cc37482631b6101ce18b816b0cda19840538073212a41ec066809f0826350c84d4073814e008c0b586610cc601cc0cc809f203a104c6a2803102e906660398317014e05ac83d802302d63514066806f1b5103360119124814f0c5c01183190cc2029c0c58199212a43f4066868f1b7a16543a540cd81a6425420190710cc603340b58175005e03dc2138cfd054624ec6988dbd091602548854403804635220ccc023014e062c06c80cd062e05ac33086630e4601cc6a4907102ea00bc07b81030462440449d840280e7180c18b860b00e5029e21380d3019a0c5c0b580610cc2198c0738199031613cc84a90fd014e41c40ba802f01ee040c2218401203a447c6968d09012a052405f8cfd0d7a0a8c6744443a13e110a279c19903160c5c39180e7084e0364066816b00c2198433180a720e205d401780f7020608c42018401203a447c6d08d2d1a12025415381492195100e2138023063201842018095017e1af43d386cd0d3216546d18d2f09e6342a34cc0611a6a34542798daa8807109c06c80cd00c201c43a78d971a42025c15380bf219e4462053c0e7084e036406680230632018433086631a8a353c80e90df1a8e41840d1822d012e34e466a8233017e00f434c80a683330c5c20190710cc603340b58175005e0364330823121fa0f2c073842700c2062c0cc818b0cc6036433080cd02d6100c0ba802f046243f4073842700c21d0404a86a88e83198c06c8661019a05ac2018175005e08c487e80e7084e062c838865f1b82348433d848b118a3792367c5951a4113ce1539116833313cc04a819888070f2c0738427004601846a782611bfe4254863893c862f008c0b58975004605ac3a0831711161b3c467842d0805233e011816b00da158c84d902f1a8a09fc0b8440384d20c5c2f084031276008c0b580610c1e180c66d806f1b0640bc0c586c905a241c469d8d4d04ba082c68d46cf875610ac1e586cf19b5222e336838a8d9f008c0c5909500da24ec0b58061213640bc07a827f02e241ac69b4317880624ec011816b0cbe198c0668427087e062c44586cf1a9238148388175012e34c407b848b18ae2f3418b88ce9117008c0c58441084e034c066893b04d205ac03086631116351404a825920e205d405f8d2d01ee040c35e8d090f4e0524366813311ae0a9c6d046cf8046062c21f8427019a100c49d826902d6197c33186cf0e9e351c04a825920e205d469780f70916315c5e688cf862a442a367c8cf212a062c21380cd127605ac0308663163a41c40ba80f7020607cc091874304b21e646908d010d9e122c8a84b1d919e4254011818b084e24ec69e82590245233e011818b087e109c066893b04d205ac3318b1d1b461d3c6a3825d012a233a58ec18b084e0334134816b0cc2198c58e8175005e08c45b5825916f309746cb4b6b9276048a58ec0230316109c49d8d3b04ba048a201c02302d6100c4bad07b1a81100e011816b0e82008c0b589750806158c83d8d44880719843368cdb203a100c424c0990841100e330893b0806336c80e806f04d217844248259012a05ac03080db031610b407a80bf0d721edc3a98b1d1c0e) (ReplayFast.packedGroup 6 0xc660f08fe0842f03cc03482158136198c63341a382c20aac838809b004632a465e8ca3193a019412e809702fa0a9c0a08ccd086a1654656913520c2068c1198ca7192e038402181628283025c03280230cc2198c1348cc1033e10a405f86bd0f4e1bcc0ff81b7037a08c46564009828200240118c9f00da03cc1dd4141842a00240a08023196a03c403683ba842b0504004909500da19bc07a8217042a0c64221908304a5110e07a826500da183c301828308860d9400f801b19fa0b2c0c7909b0116100e2c38bd2842b425401182151999085e0a080f5001201b40118217077632f210bc009028203d40368403042e0eee84183ba89df063c06d431980da013c7ec42178ac6085c0118cbb07760db42b18023197633042f08cc90792019c12c80f504ca425486384ef05061c2c1198ca703760c6464644ef80460d9465844038012050484a80230cda32b42018023212a32b4221c0f52181104e0e181ee880b10a421a8e128807012c028842286331c0c3a383ae842f10c434941f5804632b40cf8cc11976332412c842900ce0db40ecc3c921e505060049095218e01b40118661030a07d465a8de11b623574079843309a20504678831d0b2a232c3548ddf11a21d343dc86bb017e03848418ce2828310cc6ae90950ac6378c18c8ddf03b2019c0a041f5801242540fa8db905c6358c33686630a1238142c984fd17ae13b45e741f5801207d484a8217080a36f210bc66d0a12197c26884051b821b246ab41f580124254209909503ea13bc2b184430806085a0fac25903ea36f426881d889df10c469544038cda142484a84ef080636f2277d09501d2100c6ab44438cda142433180671b6e37e46b082e309fa223210bc175030a425486385fd0c16198c05f86bb0f721bfc2f08541088636f46c484d105c606ec5ec8a9303be085a221c60b0bfa150405f86bb0f721bfc35c87b70ea619b428490950cc6110c2688655152613bc56046558cc6134432a82e30376085c0ef8bd88cab355c6df84fd225a15e463644438cc635cc6a982e309a21b3a209c023195a0b8c36f43e7813a3f92116c069009e021a10ac023195a3fac38041f18d7e02fa0b5c04b00d24262053c04f1ff500263308663014e032c06a8177001235046a38d3b012e019412e816b0d32353c83081a3045a10d469c8cd50466010c0b180e31a9105ae69d825d00ca351c04b817701aa032c3308663180e352421481f120c2068c1188d3919aa06dc104816a83e3351c6a48429180e336c69d8023193e05dc0f880e307ce33520f8c25d00ca008c64f8d1b041205d469c416b81c6425a004c0a703e21b1c0048603004632d406280cf0c160eec025816b0ad100263369127001105d60279020801305d40f882151a4e03fc0538de31bc2008c65a86c7075633cc0048ce307cf012c06280cf0cda104a004c429012605dc0718008842b07c46f08de30852029c2f08de90d8e0eac049866d031e357418c8cf3224e36740328023196a05dc06280cf042a0ef41ea90591bb907c636380a701aa032c011860f0c061984331844307ce32f46d186c105a234bc153868f1b7208c432a81f11c0d1a3e704865f0cc60b8c34746c1814e063c22186c70d821b32202c4d10e021012360c0c5019e1b02366c66d0a12008c32f8ccd1fd6330465186c98cf613f463946c18c16180c04583ed0ad1110e3638093014e05dc06a80cb0c1e180c2f083e71b46381c032825d08860b4469780ff054e07c417181bd03fe1bdc3b986e502cd07c633086631b7207c4116820904fa2ef453e44439c0a05dc06b80cf031e358c221842d017e1ae43db8753225a0ef41ea87951bd90f9e30786030d820b4436380a701ae033c011866d07761b343648feb083a0f9c3ca46cd84fa454a360c0a70cc2035406280cf0196198c0c786cd20c2068c118801f0106024c0118ca9192e328c0cf8ca700ca097421986c08dbf19b428480230cc63fac6608ca30d9f13f45eb46cd814e19b40c78509018a033c36690830841100e17184028d9b008c7f58cad05c620ba363c60319b62262360c043219119560798027003e05ae1f68086814f029c0b4c1a30775050e013801f0105029e053818503163502053c14302d21a640b58655014e378467885950d530eac3308cf31471029e307860305a2197c33182e3014e368c6978e09054e1a3e33d8b76814f0b8c307860305a21984331868f09a22f6c0538595054e36aa347c2e30cc613445b6465582d23652279c9d30626279a0b5c1690d32183c301814305a236c46cb8d211b820a9c6ca83ab02d5104e20e83e7010d05ae32f8cd30cf62e920b4c02304d205a464f806901e6336c22084f282d3050c0b58cdb00de1104134866d082603cc0b444138c1e180c16880230cc632a464e8cb51fd619520b5c269004619b4656806901e6336c22081699092036a0a1c16902861a640b5868f02d2050c34c8d95075619842098de119e633c42ca8a3888271a6417186a908260b8c33086630b2a13445ed46a985c60eac331906913dd10163368509080a384a34cd10d0111104e33d8592880b198c171870117ae13f46b7416b804619843318cb5197a333417185951fd62f6a0a1c16900d6008c134816b01ea050c06d868f193e008c3318feb0d8232d20a1c16b0046050c3478c9e827b104c09e414382d6)) (q (ReplayFast.packedGroup 6 0x31d2646cc8b0c8931f63d6864498eb14442ce4c6f88a2134a633c01d03d10f8e1b883e32029315e85983730369314e1d788bd917a01f23bdc06309161dec809813898a3430c3584c078a3616a2600c03f078a0ebc5fec8bd00f52fd6012816e97ab03cc1f9c05107e52f3e0c382a702652f3644c80ae977b121409c41f58a4607d22afc5590abe185a5d9c0f503552ebe31d8680975b12fc16f437d86fa0dec30b4ba589be10725bcd08b03f10d8e1b1867696ef3fec0c7801d027d2dae2ea8680963b06e4890908b03ed279e07790c492eb01ac0cb80da927b00bc090493b86be19da46bd07f003a3fe2468c5150a7d233e0cb826706b20adc1a048cb8b9216b2463c4d70d2913be03584ee9133093c33b489186920a3480d488d8a3616ba2e5c5cb01b5222e28a85ae90931ad4052482f85120b923f2c29b209e1cbc1a743e587ca40523e5c37120291f1e31086768f8b122c09c407388c6047a00bc073002d1f0e01381e88f83138433b47bfa22601f23dec5f90e111ee61b483ae8f6f0d6c16a47af8a7a0ea23d3c19722211e961b883a88f4319ac1bbc73506a10dd61bb83750c2d1e7e03c908d0dfd1e760808bad027d1e6e080813e859f053437f42c7858e18241674799a1de0eba066c06d01991e5621d90ea82c702440b1479380ca425a3c6c0650fc9048e21881228d17019c345478b82f642fa3c4c09519191e16216912c854b0974152478380ce44723bdc43321cd0d1632b83448ef3198c811408382f6020a3bac17b229d16ee21585ba8deb024437a46538c42194a03ec06100f901e6030807880f7018403d407f80c201fa2cfc6590b3d166e32c859a8b3b19642ce45998cb216622cbc6590b2d14de30d85368a73186c29c41678126059a0fbc06503ed086604a821882db024c0b643af80ce0eba051c09101450eb603383ac8767019c1d943b180ce0ec20fdc06503f507fe03281fe83f301940fc41fd80ca07f209cc063027104d60318134826f018c09b413380c604ca204c0970811029604880a4853f187c14f429d8c3e0a72150c61f054111a630e846888db1874236446b8c3a11aa233c61d08cd0a6e30f829a8437025410d440b812e102a321c6190c850b9632e82e489a7196c26942eb8cba0baa174c65d05d10b9e32e82e68c8f186432344658c3a119233ec6570cf914ee30d853a8a67186c29945358c3614d20b4c65f02d11dce3d787a48daf1ebc36b47378f5e1e0a38cc7bf0e311c163df87048d231e9c34846c58f4e1b121c3c7b7070d1a263db86888e6b1cdc39a47138e6e1c4a36dc7370db51dc63bd87788edf1dec3b747638ef61d8a3acc79f0f251d263cf87488ea31e7c3c245f98f9617e23a7c7cb0f191cae395879c8e9b1cac3c5474b8e561dd23a0c72b0eb11cee3b9879a8e731dcc3c447278f321dc2346c7b90d191c963dc873a8cd71f1c335471b8f8a19aa38cc7bd0cd51c1e3e1866a8d2b1f0433545f98f4217e200bc695002d1a4634880168d1b1a3400b46898d12005a380c0650e711bfe07f8063210d08560bc82148def01b467e46f38c3e44da374c63520691b7e04e902a8dbb02748164247813a091a2a0c6230a81081603682048b5719842d54231813a08c2114c09d045108ae04e822a8d9f02747f1422f813a08ba343c65f0d0d1a0e32f868285f7198c17d46818cbe1a02342c65f0d091936310864c8b5f19842d7414580d60512045c069011502be04c80ae827f01ac09f45458c4615122a1c6230a851206312848088fb189423e44798c4a11e223fc62508fd16b633085ac8b6319842d845a98cc216a2043c069010d193e310864e8603198c18042fd8cc60bf217cc66305f11b3604d8fd082df026c0b74173813605ca044c4010111008e011910e8d9318d481d46c786f24022360c04f1fe11afe0288ff68d7b008c66646bb8046331235cc02319811aa60118cbc8d33008c65d4693804632da347c023195919560118ca88bfb008c65345938046328a222c0231939101e0118c988777008c64b431f8046327a18bc02319690aae0118cc8842b024c07d816683eb148401a41a38f3e1c1a09ec06b031e04f20ccc753089105a62e48686817f1dcc39340898012183c301808920e20662044c0090cbe198c05f834320fa05a4044866109a228e20b4c009017e1c6c69f80bf0012134438d865f0cc60d0c6d7827d13de084c4d740bf82d202fc33684210012419c18b41718e561d420b4c217017f198c00482670cbe0d641a380c5019e0eec15180bf00463fac3308a38817f05a405f41418f6e1b7205fc6630012099c32f8359068e0314856915521fe032c05f8283019e420c337817504a502fe0118ca9195a095c2ca81411999020e07c8147026500260049133034600240418023196a2ebc036901e810700240d1806d017e33f4017871902c20aac0b8801f018a020a0b8c1a3212a008c65e8cad03ea165466640bf834601b400480bf01e6085205fc1a30012008c65e81f5199a008c84a8cad0b2a10d412c9071193a018c651817d012e067c05f86bb0f721bfc3a6831f02e208cc2038218863f1afc3cc872504b2008c651817d05460d3433d831e83eb008c651817d012e42542b185e103e9068e00491330345085e0118cb0834700240d18023042e32d2221c4ff0889068e00490710c1e180c16882170345) (ReplayFast.packedGroup 6 0x1a471283df1e1e3bcc0358ecd031210b4073805f1e12431a779c06d00de3bcc12f85e11e213c260378091012e3a6c20b8f08a0834104786469f8d3e191a872c7130541438e78690e320823bfa871d0e300d23c341e590411c41438e786806f20823bf2870c62b0c8942e6321905105393c36845806f2172438478683dd1e1543861e783cb1e2542e6037806921723892414c48b1051433e03790cf21bb43741e790df87963eba86ecfa721b70f747d250d5837a1e4a868c25721f12c761038b1ca19f01bc0348e631cce0f1c73250cd8c661932864c0290032189431183a8a18f0e1c0cc50c181a601b40348029216a022604486a89b3b13646ce4dbd9b7a44fa820c477208138be2f5829c9c3f024404b8e17082e389a0e0c06900da387c12f85e11c5d06fe0e081bf0bf142fe32085f90f5142e671583c71c5142de3a190f1202243dc0058134a15f14442d98534a153144c2a050a58cee0d7c16f493f84ba24fa851c3d11e2915be82782a08ad715bc302856aa13b3e941e28fa08f5f00a400c87ae9fef14f47fb5099a18604ca84bc06f00d63c8c0a48edca1230d6c0d950018c7240025fac0cf17e9422e01280190241421e3d59083a09e0a6a408c1e10de51fae3128677060e205c3f787eb0c8e0e843d588110f02078c2db853aa0ff1cbc1a94c53802a0014629507d80de01ac0348e3d079238da404c5b71011388e0378e2307960f5c7824e2380de01a471283bf1c453e7e1e583d71f3d41ee31b82d30c9d41de08d846ca0e716343ed506b889e11923f2c2870fc930061b48c008f7b1ef414d50699b660a6a833c635206d4186733814f1c65416e0a38e32a0b341640a681531d91416676d81491e4104e60ff90930271413671c81471c5141060128019024d40ee0a48f34a05b033c06181aca057198c18284d50ced1f361a787350f99408e0a681531d9d212e120828290771ff43e9481f903e20ec0ee81e110953b6603680691dc63b641058e1aa03f1614327500980de01ac0348f331cc605347ac500180de01b42e7856e9fff01bc0368ffd8a2615b27fbc019004e07ba7f5cff9003e08127f2c6ab0e860f2c1d6800700f51a2e34581f89fc708c4115828d1fbf0c1417d4fd9832604fa7e8ca2d093628fa3dfc1b904be07e2075c7bf0ea9012e02580ea9c27014483b4e1184e2436a706c63b0d05382682a820482db13440b64e07831609848a64e05830203fc09c4e0380c606248a340ed81da02ba6ffc3810c2d1c0e12b81fe81d703ac043421984321c0c39585be9b5736ac2df4df9833a32c43234df5835214223acc7070eb2165a6f9cc572001345e1818d1690cf10042cb48359396240c08d8a208ffb1fbc08d87fc903f207c41a81dd10cd207e0f181df103d37be33183030ced34062e786390d011d860268ff08a730e143b084690be617dc29c8db305391d863b087650ea21c4c6804ded870a37ae28885328bd317a42f58d909bd318ec19686849a73064469c4de58c52190267ac38519e9378e2898cec9bc30c4c1a84ddf82260a7a6eecb7900f920166e788049bb70c2c6b1c6390d09203e26d861d05160c546b1480983be14ea402c805101e138c4044dcf89be0e2a6e5c5b90d0d37262dc867c9b83046c6dfc29d1b7b1c4c3da86448037026400d809d005a07bc1294db98aee3f826dbc4b908f136ce3a8870e9b630a1c14e4daf886a133a6d5c73b228d36a630c83150689369631186769b471eac82786f29b43144429a4d9f8952367622884669b3718c48204d97889e125c2334d9188ce362614e8d858e261d926c1c01b005a07a22a3c5470c2d35f600d802d03dd32b665685989ae7197438c48cb813e02744654d638cba358a6b7c62d1add1a6e34d82ac9adb1c4c6b64d6f855a191434dc69b0f6933de01c807b19ee1bd2666cccd0d2933f667e84649adb1ed43214d69a2c2359e84681329ac716d410987bb220e0b920e8c1d103a6185a344c06503721a226b0c0f506ca0a0a219c09708660e1a6aec25d031643da6adc19505ea1a8a6abc0f50322036a6aac263048207141144d539eb23e640c8826706ba0d026a7cfdf0c85353628885389a9334e406d809b2035351630c8c8b1f9d2ff65fe83ac9a873a840a88e889a8303b474f48bd88560f2c45e83b09a7f01640934d3b830203fc0b34073a122111a023c04700e534e604e826d01b534de13882049a6b03e407f8e8a9a67018c87a4d3180ba34be29e81ee9a5b017401a4d2b8a3a349e31e86169a4b064c08481449a4305ec86a81369a3b065417a826d0681346e81887309a2f0c8c14682f89a2b113c24884669a1f15dc320412b89ba11e2092c12b003a0492685c39509013426308853e9a0f1cdc3c84d01853e17d429c4cff850e1c4c14d4cfd8ec61c6a63ac5b318e933d63ae87810a6617cc23242e9861e0ba2679c6610ced33b62c5853e99d30e6c2404ce38e0e1d642ce4cdf8742150a66ec22305fd336e28a85a899ab146401a4cd38ec61ecc322476d8126025c63784510eda33363af8466999318a43224cc584da0d1a660c7ab0c8932f60ce8500997709dc6be4cb7860a19da637c4d918dd32d62eb80da996311ec1a84cad8eb21c1a654c2230b55329e33585e50c89328e28a8540993f322c3204c9d84460be264cc30b192f17243414c9185120baa63ac097012a))) (q (q (ReplayFast.packedGroup 6 0x91e13682468d9f09ac3674e1f86e611fa6cbc093012a32426afc60905f1354e0f1823c9a7712e42824d2f83860812694c28d0591326e08d8d96865b0cb470646fb8f021bea629c02f003a07ba5facc5303f52f3631e82cd175f184c2b648998c2a0b32414d08d00f51a2e629868a8e0706f4381480ba0b2399a3d7c63d0a26159a3b8d01b04821de2221c3dd08851bb6120853d038a07b20b1c0e3085e058a36fc34b06920c0c80d46b383961b7a024c04907aa14c41c446a7868e2ebc1a045a98a4210442d446898d121a9c4d081e113651a9e0ee81df13951a264c2899903c6261a177c245035b015c0574141892e12742518c44823f022c7f880c901f7008480a403980d6047c177803901f60f3c1e58f3c81f701ac0348e3b078e38e201cc06b00d20bbc2228141023e0ef43b886a7007203ec64d88291c7241f4779900681f70f2c06780c300d606b479240398d4e01ac03482ef088a047c01c83bd0d6600ec1e283cb07a22f34376867717ea13841de806d00d620a47988f3f1d523c6c20a87af0122085407d8f3b0d123caa376c6ed083620a2376c3bd078a2f3469446b385de01ac03487710d651a9e0a08771205a01ac03482ef023e00e43538e310d67202c71c46a7a05a19d4339806b00d21114089806d00760f2c1e888291e7e3cc47fb8f2b1e4a408c07291210d4e1acc44c86ed1d5208cc0514d2980d601a42228676979b01ac8648d288ee301ac1778069179a38e41de8141088a047c41490c909be1dc483e4bcd823e0bbc26f806b02820f2c1e88f3f0c960bbc08f806b077a20a48648069088a42940a0482980d620a41e283cb1e712126270847e8f9f136422884648ee3192c85246898d620db434447338d3a191a123c2ed048d1bae0f485428d8b0a8c68e41c18b860d640e046a389be14321f0c7710e65050601c814100d2047c03582ef1c660f2c81d42ef823e122c400414180d205040358e3307c2047a0a0c14101be047c1e58069042e030c0378019213a373475f841b1799050608f83d1079601bc0368141213a3e2c7d891211fee3dd20a0c11f07a20f2c7d886a702820bbc01c811f07961acc01d8417014a3afa177c039023e0f2c0358f3501f201b47c590cf0d4e1a9401d83bd00be3eac04b836d0d121a8c7ba8f930f5e11d437584208343062424581348283047c1e283cb1f41047e03781a10d8a047c7cf8fa4823f068403786c5023e3ea41ef8fa4823f00e4035806f0d8a3ccc0d0814900da3e2400c80271f4a039c08f86a5224234bc7b9411f8d8a068401c806b00de3ccc0a480f9023e21247d280e71abe062421687cf0616140c6e3819b00d21a64861814102660a8c6a982e10cee0bbc69d8f469abf1b140d0803900d601bc799814901f2047c7d280e7031210b43e780cf01860d740d847cf80d601bc799806d1f12017c1638f9904ba0a9c3e790ca9093068403790dd0d8b047c1b28354823f068401c806f1c3e3d6408f806f1abe01a434c88990836388a08fc06f00763acc06f884900de3acc06f806b1e4603e40368f570226425c01d83bd22261b1403c9121023e082c7a9845b1ed21ebc711cf6107ae3d9270fc1a10072054c3e9480b89fa202a3e1c0190f851bb606880c312760a0a375c0c30032092405746a3812a06f4346421581c202920e0c67906910686034806f1cc607040d084df0a1a08541b08355819e030c0d542ef819e009417786a2834301a403781c1007201ac71b8e630342051c724806900de140c65c8699019e030c1aa8676834301a403781c11cc6033c06181a1042a0d561b081aa834301a40378e79038213d473180391c9203a40d0821580d201bc65c86991fb50686034806f00d638dc0bd80f900da397406880cf00be068437686eb21a642ec0418bcf054639ac1aa834105c20bbc10a8e408383070401c4e1b8a7e2306308847e8fd70e843a441c180d201bc0358e371cf207048168e488383051c27e87e28073070401c908b0fd520a603580691c6a0efc71c47eb80d2388c71447df82423b720e0c7df07ae0704037908b1e151f7e0e0803900de422c78247498a2614fa219c7b10c8d07060e0807707960f1401c806b10523ce20e0c039078a07041f0c48b0fbd0706035908b1d9500e678680250032417c76681c10072428c21940399d9a3c3487181c11c3e122c1c1848f0ae6192c01c83e10e921ec432388c08073438c76681c10fd6387c0c484df086e0ef48648069080e226449d8e9f0072037c70d4e1f80d63b3a3f5c1c100d2101c766843721c60ef48648f0d00d610cc1e88f151d9e06243f58e9f0836226606880c31276226414147eb80d2101c1de90c90072037c3f5893b1c3701b477a80d10186017c14185e104663c5c12f81628fd711d4803443380d238a20e0cecd086e438c78683bd00d20f2c1e48e2d08660e840e084f5200d07060348e1f038201ac70c8189019e030c02f90c701d2456470d44339d9a0f2c87183c900d23c340358e19091610dc3f580691c5a0704325806b1c32062402f8f091c3603a4224875308660e1c7138091082e385a784c48f03361f7c460815f0db61ed432347eb9e1a00a400c83bd075211d48718ecd079201a41e58e2d0c96101c1c1848f019e030c27a84fd1c361fac0d94ecd80de41047858ecd09ea13f48168edc9de711d433b4ecd80de) (ReplayFast.packedGroup 6 0x24bc6af889101ae065485990251f1522460b788909abf0be417e82931d5207ba497c3050e360cec65d816f16d6182480d471b9abe1a120b0c04104fa0c140b08509196e1c6c30082ff1dea06aa3b7c5b30e311c6e0c6819105f905860b0830500821c6c0ca876e8e370c1438d82f882c30c1402081610edf406c38dc601196d058633183050f8e010413e816102de00c414a90b305f223dc185871b0ede30ec62384ed18611dbe2068a268e37100430e892f0cb21c6c7f4834f0b661cbc51b876b18dd1c6e32c861d140616cc38d876f18de27fa7d4c623196d3e9632c85110b663e6680685349ec30a1c84347598cb214442d987589ea7365c3fa4ef5818a3bd27a3c4e10c4a32de3318cb69c3f027c01a81211c3d3cc606b8348849309242124ef582de032401890b29d5300740108e4182de035c8594e3982060482658c6190c362d82594c30d196122a601c88a8913700e444d4ad189c20e54090847e949f0e8c21243e187c20d4a526c11305390a7e143829e81a7046c14e40298052034a391d0810c8918be24d8c32862f15dc568426d85be35d20d8c62f062619f2094c62d0c85034e06990b2808306c4094804104da1c8c20082110c3e39040e98eb3203a292c4f9856b0ae616145248835062d1c8e13681d31d6640741088723149a293c4fa8b290ae615aa594c27d140a1e1e1878b4d207a20ba391c58503a6178a353c7630f0d0c5e89f9051169909b60e9868704da08c401990b301ae09f435341d3887e09bc71c412983622ca4020c2631dea162c75486231d6640741198231003e00bc01981d3038a04a485985430192035c21f8415082e021c121827d0cee0d1c20386b90d7a43b439183170776062c02081629deb3bd411880d921660e041b9853e9d533aa4118826d1e1309bc3434ea98cbe188c0e981c50a8610547544ef583a607142a04b2984221004594861d1e6138e61188033216538be1cb8de299c7129c6464c7d8c8a1eac827875d1c7131ee2fb846698c7123c6c84b678cae3bd25adc7190d2a1eac8188e2f0c852d562c085130eb52d1676684668e9316043a4475b8c6a159a206c4e509ce30ba17bc11b121108762548ce28363084420082f7087e06c426f85e30b0a340410e857f1f510c662b787aa843b08742bf8f091e8d08765aa8b5b09ca2d9a0d8c43f081a035c06480d304fa0c1433188f7036206ac28441b1848a109433183050f8e09f41088401036208744058f931b4a187c1c183191c82288451f82950eb63f7c1858a4b149218a42538c7d069d1d6e0b0875b0922129c631475b946e11443ad8c6e8633280c5038a09131a16cc2888629063124be5278a4d0c523d82405cb4513911d6e3ad8464843b0914212827d043e4074108809f080200d40b783a500b60e640288fa9043a084433183050f8e19dc30085fb0bfe3f7c2b88349056a0b0c260880a91ef3d4c5b544f9823623da17bc27d0cc6084404f8401216600a41bf838106e60bdc12282411976315c2a18f990ce224bc27c861f1f560c2c179833b0c2e189c7d28c7a990b139451b4c7b940a293c1a787310e5a1eb47ea867d0b72178c2b9864318f632127d5c21108023f7c30486851f533e4c30f8fa49f27293c7c98a40925f42cc1bf83810cc640747d482f3125d3ea610f821d1fbe3f8c30482050b0a15b27ccd0b306e609142124c7b89ca31ea7acc66306763d627a3cf47168b271c27289d089f327244e384e313890bde859803106e60e041bf86630802058417b816f031a09141208c570a862d1427c8543084a19c430b8f990c3e08446808fa59c823e7e51f8a3709ca292a18cc57706313e6651186271ec32934523899b0aee3d8227cc031004204a41b9838106fe100421286710c2e189c4e389c31392273c4e5898718de13e481f8d0e968b42cc1c0837f0c4224be31a861690172d1430e892f1c82202a7c9c4e514713e2e01081ee90172d64405892c9ec328e45268c6f207e190a7acc6851ea717ec33b4f319e6227327a3ce4116b1324664890430de53cfe2c485409e770e148134f319c82272a795c399084931f663e87309e371d943898db0925f2d6c405892e996332c47e74f17874a3c460f385429e1b162c1cb83fa9e13186430e8b469e0b063406d4ef58e321eac5a64d2180c63482779c11b1201216601c88588ff700e43fd4edd88da3b366c282a0968b2d0c5a28ecb8c36390275fc19d11e13ace0e5826b04613aa612186769cd718cc3424e5d894a129c2488c1c99c71294248894c901712a44054b2996862d14594861b19c5390632c8ce38b66338a71cc4670bee0a72671c51119c538d632b8e278c523232645cc8b0c8d13e627c8e2709f63d8a58fc6290c5a2c7a594c65d0cb22ca2713c46309f63b7a6fcc4b51bf1110e07384429c47039c7f24e1181e2022a6aec0651ab922f607388bc8ef706243bd412381ce048a6f6c2651fd5367e26c8d9e82db06140b64db78b6637b25dec1891779355e1338d568f1309643c4478581d21e123c1c25b0f050d1630c83449b2b13746db46ed80ba1bb2177c0ef05dd085602082149a9b16cc6a64d77832e38426a3c1091fb1345626d8d148edb13643b648d781e6235a041c06301051bd606f86f49a7b024c33080971a8e407404a8d3d212a35dc6ca41738cc605cc018866120f2035c85981950011)) (q (ReplayFast.packedGroup 6 0x191a014c0290081316e62d84a312f531062db8c40989b291c2db89b4988f137425d8504805300a431284e1188e42cc019803100420dfc70f4c479bde32dc7c54a5f83c6078452f4c4183c6045a61ec1e303c229925a8c6110c0e2d425ffc9c909ae271a5fdc62509c237ba5f8c61919192a662ba8a9881db03b45224b51840215c2585ca3709ae28fa583c619193d2b862bb899e9587044c6d84ac1874224be289892e8e471b1c2b546eb896212d447c432583ba2b1a13cc5b30b6a26ca076c49b1465010607680411445045e30f8cfe808309e40208029203a027c08b85850bc6429c21f90b300660e04570411784f2010480e8f8b216600cc1bf8381022e161431a875b0ada174c10242798dd6010208bc6210cc60a3431b861680831c8c02080ed022e09f46fa8ac304fa37d40768029203a027c13c843f216600cc018838115820c0c06a832504de05bc17e4ac18456345c57089b715812b861158d1705021bdc57086090ad92b0630f86590ae62b02570c30301b608ac19382f884f309f46fa80ed0bc609e42b989b70c3e19645708ac1958218b432187ab0f022c1c2da8718960f2bec52c85b316a12b8668b8c7d045600bc0198e40822f010408b80ed167e2d2413e8df509ca2d0256dc1e3219d2b0630f8b8f21ce2b82020cd01008126de5608a1c91ef1a74321404180821c8e80e85130afe3f6429f843f072242ca020c0ed0802010447b85b30a221c8c5f88bef0c52137c282848f0c8a1eac3c785970b72401c263472381da289402084df0a1214140cd848f0e4603b451348f781da2882020c0ed11ee01044db8ac3988231142718c36936f287420089b71583135c50f47e586261f924dbc5b30c3e19643ac86950f5a26dc623908b169926de30f86950f5a16e44db8ef5169926de2718c388c5f16cc6a78dea808303b447b8659187a31346258c4309ae18bc2da804115f518be314862f1a5523de07689c28e3716dc38c4117822e1c6a076cd0101d9045e0148663013e0c1408b88f71eb232ea38dc30306521a1c38d843f0bae40cc8594891a01a37aa076c89101da26da54ec11b08cd03b60768a3909b20102448c0ed1f251296252838508c903b644880ec936f37d487248918c4240742c285e3214e10fc859863500660dfc1c08891040a15b2375c621196e045e26a804081db045c0768623136e1bac8598f8b1493137c6f749b78c461dce26f8cb681db045c54e8ac109be142428280ed091e10fc2f18773136e136451d8573033637943da873506a637d44ff49b78ae6187456189b721ce2922561c573033618746f287b50e6a0d4c6fa89a721ce280a3b9c7730ae6187452590e713712b0654e811709be14142478b07139e274456d86590c3a389a54ec11708022b0458584df0a1214140cd848f153a16e4020866909b228dc51d85110c52165c3c887ad1a1e265254ec48f04fa178c2b980410cd2136454e8c7717fe2b0c28881e106a614d439b8730953b37943d587b50f021cd41a98bfb153a2d4628881e10a692c2e0208b0789b2271a560c0410ee7136451e4117a03a045c6dc86eb216610fc7ec46e5850e1e8c660445d83be3f820b3c5771589045e6dc811702ce1174372876989ca290a372c45109b2196430e862909ca1b942d98511204e1a548438fe708c61cdc3b446e5961a16d47d4908688bb117433484db18e22c1c636862903c61444560445d9476196430e86290dca16cc28890270d2a421c22e87370ee6118c3b4c2991a991b965848c6d0b6a129c843416782ce13944e44167a0762b6c32c861d16a2338c5ab4117880227445858a5121d2196430e82e1149616cc3ac8ecb204e1eec12d81170ed231bc21d818502ce0aa43724b0ba1d2196430e8c7318fe31e458584a70b66078c7e550ed8bd60a6a875c4d909b628d26dcd0eb0082136451a4ac19b722b02875c4db008143a626c84db18e517a608d85e8a06700cc1154df58606027c26f8df51bde142406c80d70c020d7481982f902de00bc11540eda16603b462b50e59f164392873c1e31f49409e32c861d204d37d6859802109be315c6fa80aea1cb137c8598c5701da1422871c43f0bc503b601080eca1bb137c28250cf83ba2aca6f6c0f31bd9432639c874494cf078453350a389b6277a56dc5b30b6a2b6a66ac5450a820e9466a509d86160d3a84bc1e114b142563178c42a11715dc55850878cae18a4695507d9f563f9282fc28d20a318f41664f1b9e363452821c4c30c99410624a84ab183133f630e8cfca07f046c47c503d83c63d867b08fce8e4718a4391503b89b62722816cd8919351b6e3b286db02bd409e2d9869520621eb43af82a1053a17dc2f5846b0a62190a6dbc5751b6d18ce3198680a04b12fc81b50078b0e178a7fbc48f0d913f96143829a9bff0dfc6ff4fe3a1ca19aa7ecc57f1d5215ac3d78c609f57075c7544fa9892a129c62c46eb806600843754f8b81b203241414cff99fe19aa63ec303051a0c8c17d46eb87020dcc37545e98bd231f277ac5730bc5338e3148ce29d53144c2bf85409abf0cdc31d86848eb716143ad4d2b8c3e3232448c663051a34aa0b0c3f700a20ff2020c041112210540b080d721660e044974161808200a40b0905c925f15fc29f48919f5201020b0c09f087e32ea020c04104fa00a4182809f02c21064129827718a6) (q (ReplayFast.packedGroup 6 0x3cda3f0c4e302621f8240dc7e30c722004273881a914f1f8c46184e709ca22e2447c06f00da122c7c4487b8292051c72748658cba0a242fc4831a09e197414485f90e32135452647e39062033c061806d00d6009400c888f11c200e4453858d117621ec83d863710ca40d43f181b3115e049c08d8ed911ba236476348dd80de01a4245814d1c492366035806911b23b4a43dc88f11c200e445386e9111e238401c88a7117621ec3f181310b1a01b40358069004a00644578865024e046c7698ec711b3082c70c488f80de01a401c888f114e15dc78688d8913f1eac3ae906a911f0344037806d004e00e445385870ad640042dc85c711c623745a683450f560c2c3c790eb10f636a4189888f113e0c0c7ff860905f209f41154fff80da01bc2b585b90ada3ffc30988d905f2084486550eb80de01b4035863d2252184c1684c9d860a3272460c8c10a8543961c183fa9bc70e6c6f145978b66165a865c5b321c91cde2708736936f43ac4db41d38b4a074a6f5c5b31bd52f7632b8bdc97c7195c5f14cb18c3e32c23cac2610f2936be04b8daea16f018c8654e2380c642da5fec3d7007e01ea3bac14d1c460f2c80887750026000c5fe51418c361c6a89ec4df0a11362664d82891b1144ee2638dd08baf18e42eb513789be32d632f86768bab175465a51358baa036a198c331065e036a899cf011cce052479b51318b561b3c2b844238132027c211512f8a2e0e4c29f482f842620ba896d0ad001144ae2b08616a25318f42b6505b8a3207942a04c099d6615a45f4c5c70ba608c25d8cbb118110af615e861695ff2bfc24a84ab17d1416682c8e4720b638825f1c65d0cb22f8a5eec65b0cba2f72893c39308aa11fa892c5c70b55448e04d809d203538ae04f8e2aa1cf0c3c17350a184c609a42d550338a2a3aa42e38d550b553f9e13182289dc301447f84ed180ba14fa726c0d52141071e30981c72065319e0178c669c570dcc01a472998aa3b84715814d1da117062e0872b0e5138ee005838698e303e409a4c5598aa38ec0a98f2698ab051c0a48e4c97cb42d400447698ed231542738c7097632f941868bb09eb30c3c1a8490f85c6243a5bacf9b0cf63ed234dc6290d36332253ec63d151a185a469cb7511a529ee59d8f61171525ce4b98a7b14f91bae3758f589faf07743794da3859a2eee0868616958b2ae43e78ac49703031c0628346951b0a3c148803492e70c4c18a8a8c929318a47eb48d397760c545c0440d881a25ca461c8e311a6138c46149439286252261dc4ab178130be18782e492e730c42768c3a8933439c4b984ed12d1087610e849892ef25dc609c4e312e12fde02d812696eb0c4c1878b7497932f1c2768bc8820b0414083861697df06441a34bed9b462d323e4c7c90361259e16f8fe692c719fc30b494992922fba4a1c963092a258c257894292b7256c24a84af12cd25864b08495095e25b24b1cbed094625024adc95b094630ba249c963092612b424b8c1c92932fdc24b8948960b12ac25b89589237246c24a84af1239246e57c84a31235258661a84a312c12bd658284ab092a2bd2582caf9093e2bca57fcbe7093e2fb24b1cc3712c61284609449392aa124c4b7492395fe2c1424b8922a23f0ff40b08ff898e7078c639511d818e03141a445978a22165a88cc1311e6d445e31e8568a21f195c32c8c4ea21b0c4c1a7510585aa193a84bc1e3212d1a9e35387cea2070f7c65251018c6e409287fc6352049175e2eb868286330c6429a4737872a1072231c5b30cb2186c0f1869520621cdc23150fd8c5a1172565c577159541a61c7847e88bb14442d9845c886710cc29a4d4da0d2353287cc49b096a259a22ec57708b943d62e785e288671d4421950f38aee2a02372c62d0dc9118e6a68463054143be2e7900695fb16dc2d98afca03f067472681491e4d11ee1a8847b1fa531ee31a901e8d4f1a9c6a647bd850e1ef2069c28701a5299e0f18a6715bd1d7e254811b0d2a3b2c3af8c7aa1d3136c08d8fe28f931f247f250e789ca139c4b350e58a2216626d0c1e11b41224632c8890921b077c4864da19fca36cc6d0508b83c641a46d046fb8df6083a843d0471a360a726ffc43f1bfe42ca7d2c61b1f49362608d8d88a107014c093507f84e638226cfc2871b3d40ce29f805d03d1126624c8c0b093a252a4a7d0331832125c4a74fd78c8a3f5c33e5041821a452a71ac6191c6940ee0ce8c76a067124c25689688933126425989589b3f046c6c48d9ea05b046c81650278baa178a806c1c51c4d17a625785e89a4f06741a94ca78c46144c6934c8d994e1c4c14d85f10bd6323261fc65b0cb230fa805c0390fb5397614a82f8988b311472e86eb12c6050461b4c45988a41048054c459862311424f8c0ca01730a42498c5c9fcf04fc1634fcb89362cc258bc62d0c562c5a495cf931256128c5a54f93896a126c4944c8b8c32322a17ec09b013a0bf27accf59094612dc60c4f59929e127c4b4429585260a5401a4ecb8c3e402a720c30b0d09329e3da8ca69c4f098c1154b978c5618b45cb4e1f86521a12526c44d0bee29326fac62b093e34aa6dcc2850535353e3e6867c9a1f077414d4cff8ada15a4671c44120292936526847e998307845314c9f83ba3f9263bc71920fd31ce5a68c6d9fc21eac2fa9082863317ac83440418632) (ReplayFast.packedGroup 6 0x1d043c2505d84fa09b280fd01f20a709f4126826d8c4209b280fc38316b1402631281531a7e2b22802c2df1ab12d1e12f820b1a3d2ade55b862502492ade55b862104fa0b7c3118c531aea2b245a0c6230c4a20d447881e111d92ade55b827d0c420b7c564827f0292054c69190051ab12ce62b1909e9553188c3108c2b1552078459c4ac98c420b7c68144918922289255bc01d04fe09f480f44918c42189455b8ac90922126c5a34ac9956e18848048b40956f188c3108ab71682125464081e115912ade31186210c4a124424d8ab6a06b125460d501f9ff21e92804c49516b93e3e21d878a8f4b188416f8cae80af015c3d24f798ce2188c312805d08420dcc1d44f6d8c6a1a362e3868c9cb7396c7bc8f8f040e39a272dce5b041608247284e5b9eda083472d500184d622e217fc2ff032a0be27ffc2f713a13e267c488ec96df0c3c1898b6e9fe7136c4c84f89932e06744c64f6781e6022a7abc4df0f8d3cfe2e385e29e7b14443dec62d0f793c9e25c850c9e470e6c6848d949e3f13841d084229e3b0c0c89147598c361d62788c6090c26159a76cc09d01360a3417f4baf8c122eba763ce8f0a623a62761c09f013a16ba756c2ff0505076603380e303b122963a388a49a1712f46854ea7848602c214bc03300620a5a62ac51318a9230627083a1118136862d98da09cd70c1412282672036065406d4a658cd215dc5324e3189b6288270cc9ef09b227aa445c09d013e222a6d4c3a71e2135be28c81e519bd312e6638c4b1c1d35b61e58d809a77188431284c698970f2c6fe4b598ce210920fdc1b9040e07ea55bcc4b03c22ada586ca4b03c2267a56cc62d1ada3f9252fca7316b2077c56c432594be0c945864c438bea0a6a56dcadb0c4618946218a5895b7188c3128ada9887078457d4b418c4618946218ab103c22d02569c5b715a534661118d16944b189447e8a25169f12bc50d4a258c422892318c1c50c6122462d98890944b2d3c31086251a3230da3d2c6230c4a1e924e7ca250236273a68cc11b12dd25de257896a893312644bb897c9a2b18f41684ca983c22fb2639c5c90bc531b628d80b098ab09ac2b84c5183be42ba1bfc37f21652d86082803495df189456ac2c9059a065c6d1813e95a7078c18c4a778b0a43d2532c1e10631295e27083a108f1248e2e7905c923718e42ec856891c718a42db8c7291c32bbc56a81e114ad23665f28373001122ee18a828b05c922e628d9124915f171c60348a788721a2a452c17d01d21b0a450c4e10901227e25d864c913b2b3453b81e314c921fe0ee81df16c121e643c8b1b03ba2b9243cc1e103be2b4a438c03d00f521ae8308159029a3cda42bc4dd20a521460e8822886af0d5c33b481b82e60c7a173c28b05cd205e04a80931d59200621784391d8506960bd87fd034a04ca3fec1471d291fde027853f03dd1fbe50c8a1109ca283a3f3c5131e7d09ae0e5826b04091f8602681268fbf44448a580c5003a021a3a6c7bf0df21d342be47dd93fa067447e47db941229140ce89088fb310ec2e242af80c6019415743198fb2179c18c47d998da190a372c61f0dc91f1621484468e6308040f4472d89ba34ea36dc6db08d91c5e48d89228daf1384212468d8a3615a2318c05d1c55122625f864c890f125444f8cc886df137c1b142ad832242aa0b2c06102c90856078850c837f06243e241b3842a314404141158a2a16aa058c5c90b55017e40088a710361f8c037806b00be02c408a90cd1fe61a140d988bb036600e43f188a109fa06fc0989072837f01ac79e41b3819e030c84841158fc606fc08a81b2837f126c45c41b38162017c151806b05b63cda058c05f114e02c43f781b30262206c342830b0fc6138c3188039050e0ab438b904f114a12f43fe8db083671f8c01c87db097a1f743ec883b1e35056e6c28d14816302c408ac05f0fc21f8a058c8a7091e04543f3805f0fb20a1c05841158fde205c02f8287114e04c424780b1903639046b7405f914e1f8c271805f1bd221e202fc7d30fc6017c0ce87f680bf017c3f184e31139017e06180cf03661f4c0378069004a006402f848b1c9205243ef405f8186033c0d98871114e1f4c428806b00d23c84718805f04160b7c3258f2880bf030c06781b300de01ac7918487091201a47188d190fc6229c3e9885110ae21c430f849d007221ac82387310e5a1b5c0df815b0232045402f807d0d4a41d40fd405f8c3e01ac68c81bf00d238c40378f2301a2017c05980b101be07dc75386f10e161a3478e836f053217e2435c8a71036390242bc06b10ae067443f886b1e4121fe0ce848b201221ae435835290e301bc036806b1e3e122c7ab486b90b2127403780690e5e1cc43ae87ad1fa621ac25e864b10b6136c872906a90a31f8c24e80cf018621c443f88511bd2215c0d9819d114121c640d88af1c3e37a443848af8fc6127406780c300d601a401280190366048439448a180de01ac470487f8fc61274457881b019e030c037806b00d2236443f81b318aa2374450819d11c33c9c2458f6691bb18ac6de487f80d601a46f4868510fe0d6c3158c551b79236601c881b1cd60c2c46c88dd0ca240dc43a48dda06e226a46cc2890fc6033c061806b00d20d3484381b3203d230e28d8ca89177121424184fb1e4522e624e87e6915f01bc0358fa70916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59239fc1911f1e3a321bfc5ab06fd1c9624585631d35051612d81451d4914c655b8e9289ff0f441058bf489df09ac749438981e63fe47448ea3006e013c0288ec70a8a3a647518e9f07aa0214079808b09de0fac74d842b06d20ebc39f8725071113be74f8e8d1d4213fc0a7850b12f109de102802f229504f635f820d1d1e3a5415c8c60814f03d4277409d80da0b0430b8375021a3f3422c4085814e027474d8bb1010a3a8a053c09d1d362ec475180a71d1e1e5c74f409d809203c474a808b07d637b41b282bb206e0b7a024ce9117623a8c07880491d4a05d40458ff91d1e0ef402882091d8e1d32042c08516f63a82042cbb11d4603c404580a71d3e0fac747809d1d3501265d88ea301e202140458e9f07d6012474d40859d2204f4042836506ba14c2042c13d05463a840348bb11d46201413480f1207208cc74f80491d3611040428d571aa213bc7498e97031a3a240de8e8b090a09da09ecea100d22ec4751880504d204f47448485175640e41198e9f00923a6c22080851aae35447498e97031a06f415382771d1514c65bb82c6813b14c45bd8b40810b11040788069013a34e41378e9701b613bc12e818d1d120a9c69a80850da2422445e81b903ee08246b24085977a3a841f580850042338a45ec0a71d1d1ce60c38063054e04e487b910b0023446c00881fe8273002c0068138828b032406280c7018205142becd511c2d05162b18e9b0aa23a8c06e803d07a2083403e86a51d3e0514215842f1d36110e2b18ea4828b03d47468e9f01ba031401e809519a2333c2218e9b117a15f412c825b1d2e3a942ad8561028a1ab62458e88828b0b0c0a2810b177515f6030878b070e3a240bc817d1d163a5c1618d24888703d47468e9f019200f42ab8ea307be1afc0eb86a50d5a1abc83a87390e82370c74885571d4608341ef857d08863b1c1f18ea09b8706ec12b820703f136b60a68bb89b33122c5dc4d7f885a3fb26bece9520923a3a6b6c58f046135962f08ea29aa301a407980da9a7f025412c90f69a5b081c74a82b91d2133de1ba8d2c99c33a5415c8e8899af17847524c719a8e3a2a5f4c3bf1d3201441de8ff097b70d6474a4bb9828a3a225dbd0150192021a5d8c0f10b0e022a5d5c3651d292df61b48e988a630da45a3842b0a620eb23cbc20d0092385a35fc0e700f90eb63cb83ae80933a545bd8ea10d7e3a640ba8e8f06d22d1c21583651766063c744848b075a1cfc392804896f715cc07883ab091e2dec1fb808a96f701447fd4b4787960f1c1df8e1716833a8435f8e9896730ae474a4797a19215f2179c3bd07920bca10cc25b043116f65a085a51d4a10ec131828304822ce42de8e8f1d2206e42c7825f0b7e1e5c88d81ff05460b5474a4b4184c60a0c59c85bd0c22181c1bf843f087a15c259cc223005116f674f8b390b792ade1358aa9856a3a522dec26303962fa4752842f1d66163c141824319a2333c74d8677082a3a641b483bf075e1d14878873b0eaa16fc059844685e71b1c74d401580ca1b0c3c98171002a102a123c2f30cf2091c3b8858f0bb616f47524a25812a4352477c2a311af3a4c68e8e8a914f0f2c45348d3885e3a7a452c58f0b7d223e5a38001001a3772400c0970852347a3ccc42b1d3d1e0e0bb91108a9b1534751820902ea3a3a2a6cf67077a2f5474c83ed1d3620041b4879917aa3a64079809504be01943c1843906d20a8c09e8e8d1d2a235c74b808b077a0ebc4528e9e8a8f15342a347e18fc239d41e58fc08fc30efc1e28e8281f3196407c47c5896e12c44ae470b91f6240425389068deb2eac602830d17c11ade35b8b7d062a2ee235bc313061e2dc235acf5b1c8e0544790449191a62ec217fcb7b062a2eda13bc78922923812136c30505fd058e47789ab0236268207cc65b0cba2f6a075c0e701d61f1201dc27d00761e94310827d05be03e43388d5902c6374435f81a182d610920b1c1631a0603e46ac8ab7144a44e42428d2282c72adc0b1419980a2109207cc0f9007609f40cc87a481f3066c55b827d01f218943f086710c420b7c0ba8ac91ba214342488d74833319c40b58e130849058e31287e081f300ec13e87a481bf097c0b1403b8c4209f416f80df048a026401d8ab70c42189413e826d21062b246d691391a4603e424884c51ba103e60a48dcd01ce018427a842d0332062407c809521860e1c63881a104b2095c12d888f1b8e370c6ec84411aad09b606f803b156e189413e90831ab22b240a98b4081bf09f406f8cd701ce09b46708cd701ce09b401d803d0c42189413e823305be037c05186b521e2444c03e820d040e37546cc85e1167237642c38dc7085e2aa41d884a3227509b6310827d0e1618841de862504fa0f7416f913a8077414c82e826d20a609f406f8cd720a641743118d7d00762adc338827f04ee09f4119842501ce18843128cf70dea1adc16f8bf715921d040a484471a46109c2774ce1846633da66bc27d0c421c2e16f8dcc81bf188416f8ce0807709dc13e803b01ca037c6a8870b19ad00ee80f803b077a34fc1268d7f1b0e015c6b64d3f877a19c41368d87079610843638d8084db0ef43388f79084900ee55b827704fa08cc01d8d871aca1c2c8048cf719d500ee13e905304da188413e90050c4a2adc13e8233201234fc67b8ccf007601ec835c6af20c3) (ReplayFast.packedGroup 6 0x3360248e8d1d3e02fc0078e91019a024c000800b1d16064c0ca8e891d2e05344148bce819b01247468e9f017e003c748817703223a8c1058d1f04ba3a5c066906b00fd064666b8e9f017e04dc74d800f1d2201940bb80d703fa097c87b911317fa3a640b2c37107c9012674f80bf001e3a440bb8049031e06340c88e171d123a2c69a8e97012609741538d1f216e082c0fe80e799ae3a8a05fc0e701d202fa0a1c0851d1904de74f800f1d2201940bb81431d12065c0c9818f1d2e3a2c746825d012603a409b8e17079635fa09bc1371d3e050c74481931d16024c0bb800f1d2201940c78e8d01d2065c74b825d077a35fa0a1c48b1d3e050c74684fd085603a40b283bd1fde0ec20b2ce9f02863a3421580e90eea3d9c70b41439d3e10ac0078e91009206340c88e171d163a5c073848b054904de062808a819b06440cb8e8d029a3a22065c3e31d3102fe74680851c2d003e00780d504ee3a52007c0cb1d1203140428e8d071204dc007407595523a5a007c075001e3a947448557017e3a6a065c00f1d4a3a2470b81fd01960332007ce89001e031406a8165040a0fbc2b1855105463a6c0e68e17029a3a340c68d35028606fa0e6cea31ff2022c0278051077a3a6476383691d3e10ac1d64165818a007c7fc8e1702ca032c744416583863a3c01e81cb1d26025400781771d1a064474b82590bc23a8c74f83df01ce10b40b241438da61d1c2b185511d363a8c21b83d10f15033674681911d2e0634745800f01aa033410283ef05463a9437f81cf0da1033674681911d2e0634745800f039a072c1f48e928197385c00780e5029a033475283ef03863a3c01e80790d4a430c0a180cb1ac9050e0bb81950e4a34d409a40cd9c2e0534072800f02ee234c0a1837f0002000c01e90b71d1e096c06688bd1d250dfe0a6800f028603940bb837f00f2002c6b3437f83fa0184007817701ca050c3cf90bd1d1609840ca8e9686f7035c06283eb01f703ec0434075818a03547f5400f818a03541bd800f1fd601d4670437b80ea3a2406280d506f6385c7fc801f167208121bdc0751d1203540fe8ea51d2a0dec15c8d2e80eb0dfc15180751c2e003c0fe814d00ee3a94746818d1a6a158c74d81bf091610dc369874707610dfe06280d5040a007c0e1837f1ff2385c0fe837b1d490dfe06a8205003e03147fc800e80eb021474680c500ea15442ab8ea51d3602fc09bc14f01160fd475040bf818a0fcc74c82a3010a3a3474f843906d203a41df837f075e3a5c3a18195202234d40df4075825a0e22007c0bf1d46385c03081770aa2155c7528e9b0872003c74481970326063c74b8e8b1d1a098433d809301ca133a007c0bf1d46154475285571d3610e470b800f017e3a8c74a80750b0a0b5a03ace9506ca0d644c08e8c801f3a6c2458ea502ee0a8c09b86d30e8e1e2c1d98075001e004c85b826104b614c474b40bf9c2e03546688ccf041a3a3c74a8d2f05720ad415882a305763a2474b80cb1d1a06346b08e8b1a6a090437f88b91d261b2c36882e3217602fc0b68e071d3a37fc75243ef81aa154475185631d3608141518177018a0fbc2418e1707a210dc59c8e8909161e2c809813689073a8c7fc8e13009e1514763891687df3a842b18e9b090624521f4c301121d0dee747820d1ac907f60fe8ea11a8605640c78e8c83fb07f42b28e8c83fb035c46981fd1d4605347448e950c960dec74d80e502ee01840cb8e9704c2064c745809303e21c9c8a3873b21ee43c433d87d90b1e0fa41de83ef16fa0eba1f4ce8b02ee035c26484c709ea13c42688e9d21660dcc22a884886f70fa41f190150992131c1bd84dd08fd15964698061031a06447458e971682098433d856483fb3a5446980d503fa3a4439f8e8904ef0ae413b41fd8416097c0bb81fd1d12063c74680e50f2e223a0fec25f029a3a340c88e97054e07f437c872b0f291cfe0a68e8d00c61cfc5a0c0e71d3d1e2e24583b08e7f064474b82610cf610ec0c68e8b0acb024c0bb84ce82870a8c06280d5040a09ac0e18e931d1e025412d85650e7e050c70b4565854609ac749825b012a035410281c31d1e007c0628ff91c2e032c3c58ea3087215924c0c0cb1d46385c0728e9702ee03540308981054634bc1358e8f1d26155c2a88e9b1d4a10e469f911310e20f2c74f498181963a8c70b80e51d2e1784752837f0acb155c74d437f82ee098421c848b1c46348407fc00f076503360658ea31c2e03940e185571d3615447528439180234c474c40cb81963a9470b856301fe3a6a065ce1701ca0334745843b168205dc06a80cf019601846688ccf06fe08347478e95038634bc07f82a305760ac474d855d0c2e044467b8e9922c235a471d86a486ff10ec1bf82a318c23a3c3c5826b012a3a4a1bfce9701ca05dc4c081cf8e761e5207fc0e5091610dc3ba8e9e819b2d040bb8e17012603fc74d843907a235c4066820d03863a3a07fc0931682035c2dc8e1719a2333c07f81cf0386072c747820d0aca1e2c82a843506fe3a7207fcb411c2e234c066c0ff012605dc06a80cc9683035c06280d5019e385c059825b04c23a4c74b81cb1a72065c0ca8e8d1d123a2c0a688bd1d1e00f4106879f156f0a8c10248bd98c20cd46aa479787be3a7a275c25f0416109c21e85c31d3e3a741ef80e7100213ac225474d81ce)) (q (ReplayFast.packedGroup 6 0x2ce00a80d902123a2c012802b02f2060c7468d571d2d005601580b3002a048a0b6c5531d4500560b88ea511a604247458179034a3a4403281091d16024c03a802b004a003c05980db01ba451c39d80151d3a05c47528031114a42ca00ac0150cf205c4752802b004a003c05980db01ba0694748806502123a2c03a8daf02f2048e0538e8c802b05c47528435024600ac012800f0166036c06e80151d2e069474881091d1601d407b816c82e3333c668800f0212042c08680151d2e09dc0b88e9d0abe07c474d41718b4216940b8861684ef02cc086810b00623344667855f1d3607c40ffd0b31d3907c6091802b004a003c05980db01ba005474b81a51d2204247458075086207c40bc8e8d010a35045a3868b1c2d07c6049878d05461e9a0b6c065012606143c681f105461b8c0b6834a824700ac05981a51d2204340858cd1199e09ec751812303fb154c74d41238056009400780b301b6037400a8e97034a3a4403281091d16024c03a803103fa3a9421c8d511aae385c7468e9f02f23a548a38123056e0d6439d8e9d223a19e42e2858f216507f601581a51d2202cc13d8ea3021a042c6688ccf0a8d07b62d090b282e319fc16286de8167005474b81090216032412a80b31d2a233c1ac8eac8167005474b80b31d2a0adc3c140b3884e0694748806502123a2c049807503e2451c36186e30e7605c40598ea503da22940178029046107b60848e8b012601d421381a51d2201940f886e30d8605c405980f7005e3a740f6823102db0b840b641ed9d4a109c049807500ca451c39d88a48167109c07b802f088210fc74d8e9d09a205b41b680b2802b0694748806502123a2c049810b00ea03dc017830b030607b412a82770dc600542138441087e1b0c74d8e9d02e213440b6836d05c607fc205401583da09540848e8b03060c2c0d28e91012604340858075005600bc6688ccf0abe151c74d8ea304f60a9474981fd0b1e169474e843709a20052152c18300ea00c40de82e3144a434421886f11d3a43ec859858f043509ee007820b0af909de0f6825502123a2c0c181a51d220194049810d021601d46688ccf03e23a7c215855f1d3507b60f68255817e3a7a0ffc58f03fa3a4a0f6c00f03da18f488841ed9d4a04247458183061606947488065021a042c03a801d005e334466786170a36144c0fe8e93060206f417181ff0f1208cc4698a2503da3a3c0ef86830cf62f820ffc09300ea43ec86c8439086a3a6c80e8e9c83fb08c47ef822a834b2ce40d240b388160b846b6407584aa00bc059820503fa3a9403a8e9b016602f407b8cd1199e0a8c1488551016e3a8c0868e89037e1b4c3a3878b07923a7a0fec0b304aa00bc102826103fe3a5a03ac0b303fa01d40598261088507fe55480b283fb02cc12a81a5805e08120a1c77b1d1102de2ad912a816b3f7c359830081670954012802b005e003c74882571d2602cc05a8cbb045502d674882571d26097c75285a51d3a163c12e8e97016a0bd474582e1017a03dc268816d0dce05c420440b59d22003c01582550166097474b802501b6095c749825f1d4a00bc11886dd04f6176466240b39d223a7c12b8e9304ba3a5c12f8ea50166095407b802f001e33446678143016a0d2c156834704620a8c1488e8d069a0d642d184fd1b460b140d28e88816b097c752843f1d3a110474d836d004a3a7c12b8e9304ba3a5c05e80b7016a03dc018801d00560b8414a82f505da3a2c268816d0dc21b9c87881710816163c3b88e8f03721a4401e8e1717d20eba0a1c25f1d4a10fc74e84411d360db474f82571d26097474b80bd017202dc05a825501ee00bc33c85db045608c412082e105ea3a3c74581b909a205b437086e70d221d2c01e84f11c2e13f40a141cf83161e0c15b8e968383097c10581f90df21d0439584ea805b00bc0078bb9085e02fc0318189005a3a440e585571d263a8c04a825b228e0e1c39d87530b7e165474e82f3088d00b60c480bf036e00b4013800f04be070404a80971d263a7413181c5087a3a3c6a880db1c2e03d41038e8d03f2053483a86a52241070612f8063085e02fc0db800f21ee451c88d873b03fe0a9c74a8e9704ce0702009c18700c602fc35290b1025a002c009838704ba3a440fe81cf1c2d07f62a8838882ef061c03180bf029a06440e686a5222642c486181330016004c0bb41cf8ac616ec74d41cd817e01ec1e583df1d36155c7514191830e018c05f8001000e000c09986d321a61d1c0bbc5bb1d36158c752814f885e098487b41379d2e061c744818318e104d6007813e81f73a6c1b4842b077a0ebc87887550f090336148810d0579032e13a8069001e03cc1ac8805226a0d22024c049031605fc74b8e8d17b6003c5d940498872096c04a8067017e1b0c3a383cb001e33446b8878b1d1204fc8888291021a34b46538c531d1d003e0248e17001e0ef409b8e9b01ae031407d4049801e3a7c09b8e9b01ae0f741eb80cb1d41003e74f842d1d3e05dc0248e8d019a385c0078e97032e06547448d35029e06447508485026a41843694191819a385c09b837b1d35053e09b8e9b029e3a841f58f66801f3a7c05f80cd1c2e06440248e8d001e3a44032817704ba35fa0c8ce9f017e04dc74d800f1d22035c04b8093016a3a747458379032606547448e970e72121480a83eb1d41) (ReplayFast.packedGroup 6 0x3a9402481cf03123a22024c595012a36aa015c0851c2e00ac74a82071d1e3a7c05f801500de000c7518061001e339c02486ed087a11041b283591d323a747528e8d1d2e0f5c04b825f02fa35fa015ce9f017e0054037800f1d2a01f4673802b084e10f42208e8f1d3a3a940dc80970f7e097c84480eb0f2501f674a8e9f017e005403780031d46021470b8061001e3a4c04a825721a2446c84480b300fa036c213914701d7073c7018e8880fb3a4c04f807d1d3902ce7498095017e021470b806104d2099c7528e97026e053a03ec5490a9e16c47528595106d00ae74f801500de000c75180851c2e003c67386ed087a3a6474e803f0055005674d80851c2e3a7c05f83cb0856005409a8e9c80e70a9c5dc4015802a003c04f909b1d223a7c74d80031d46021470b85e11d4a097c07f82071d1e01cc13e87c3205d01ce0018ea30bc23a9474f80851c2e097c07f82071d1e01f4024c2631095005674d80031d46021470b8cd1199e109c0398675016603ec2f08ea51d3e0434748854b01d6155409c8e9d00923a4c2de80150c2d04e60428e17079602fc09ac73d03e504360428e1704be03fc1038e8f048201f207fc0851c2e02fc45340fb84fa02ca075c26b18c2094a068c1091d1902ce0018ea30bc23a940428e171d3e0f2c05f8f8b084e0184000800f01663a4418d8e8f1d2a0d941ac8e8d1d2e03fc0be826b1b5a3a4c43891131a7d02ce0428e170796109c12f8e9506ca0d647468e970f0a19ec154875680e73a6c6688ccf016601cc7c540b380063a8c0428e1719a2333c2f08ea51d3e19dc121807d80923a4a039c93b1d2900b61e586be80570f5c0754003810a385c001806f00da3a44105806b0ae62ebc015863d059a01ac74480851c2e003c05987d680573a54001802b01a2003c1ac8d01069100ae0428e1700da3a44105806f1d36095474b825d0f3203ea001c805010a385c000800f19a2333c001820b041a3a447478e95213631840e182bb084e0ac412a8cf71d3200ac74d8c01021a455c746402b887a107a001c0031d4a2014007802d1d2200ac67380db1d260954133809521a23a5c88d88d31ab900b60018ea5100a15cc007909b005a3a6c7888e9f010a385c1e888050002334466780bf00fa3a3c63081c30c7a33dc74c8123007e1d1c35786be805b109c00083b91d3e01cc01b900f040200b2039c0851c2e3a7c1ef80bf00e61afa03ec0851c2e0f4401e84270002003c03e86a521620ec43c58ce11b3100ae12f80851c2e109c12a80fb1d3610f474f8e9d07be20040e08185031606f4745802b1d2d03ee1e8868a80072014007826901b6003c4028e9f010a385c21f8e9d08823a6c0f987470d5e1d1484490f1012e109c1ef80bf04d2177c07d8e910ac2000c09e807b1d123a54059d1570165000e0428e17000233446678003007e00f474c8e8f18c2070c67b82a30582050a07dc0851c2e0004007820b1aba13fc03f8e97054636b41a4835d1d1902160078069100a021475280f304d2174406d405180a23fe2042c5b90bc63d9c5ea8e991d3e021474683ed01f5048e21583bf0f7104360a68ce082133a5407fc2a305720ad474481771d2d032e28a854280eb000409a401585623a52000c0011d361e6400a402b9d2606e417a8d551d1d00560008e9b01ee0054744802b037e1b4c3a38189091601d412a80ff221500ae01581091d2100ae00a8e8901960a9c0158e968197000474d80151d120624245807501ee095409c910a805700ac065800f05463a541ac83490c660b72065c0011d36005474480f704c6099c7498e97054e04340df402b802a3a240c480011d36122c03a80f7001e0954015910b01960a9c7468e9706ba2eca015c031012a025c749802b1d39032e12a80151d1206240008e9b091601d407b8d33221605343fe82a3054e385c0658e96805710fc2d290b2800300547448189002a3a24000816d1d223a541538e970246385c08782a300c601d4018801d004a00ac0078cd1199e099c1ac8e9f06920d0405f86790c720a540b8820b1d4615242a786171d4a04447458093099d05c601880151d1200041538e9700ea043c0918e1704ce0a8c0078e9506b20d0474f80bf0692018c5128e931a3a3a2c04987931a3e451c0dc83bd0e763a3c123901482db0424000412380020a8c00a8e89005e05b40918e9682db05b4012802b001e0edc079826701b505b6018801d176d048e15386f71d21043e2168e9e81670534746400180020054744842703123a7c05f80f700ea10f474e80972216121475090b700c61b0c3a091470e7642242208ea5019200741db80871c2e053474a8e8d01663a8c2ab864b1d221324263870303f6140c22b8e931d1e1bb423f40b387be112c27385c280033a7c21680151d12018c03a800104ca099c1318e911d2e3a4c0c380950166095487b410da1261c0a000c0151d1201d407b80250056003c6688ccf01b6354406e80f51d3e385c746814d02f604cc85b9011012600043558e8b00f6043c08883df02d90426132802f156d02ce88d8702802b005405982691d4902ce059801502123a2c049810d021601d46688ccf04c609947498e9102461bc4868854d1c2e082c75181fd1d22019421c825521b1048e0848e8b002a099c74b82631d260b8c1328e91037a036403a803121f6086c2c7859503fd))) (q (q (ReplayFast.packedGroup 6 0x18b43148b9c84df1da463f426989b61292133c5771951097e2c28f6c84af1384834425589c2342a123c51b123508be048881684570a446d1421d8c3e323210dc5b5211507fe2db8d5283fb0cbc78441fb836e124a054c0a91e5507e660b8c2509ce30820e4c6c70841016602c81c883ef181c44c418b831619ec26741f38ba20edc7ec404980921f841e783c7078239ca024c04903e60f641e98e7883e73edc1ee8e6e809301247dc41f1920a067450241c5861a07120e7c63516aa3ff485482731a5d073610081d4838b0a2c6cd41c18c322d9a0dfc4a3223101260248fc4837b176460341b9872e33b20dbc1b7093e2c120dbc1b7094612bc60541b7929612544a641a5843a253c606895d094230c20c8c4e108f1060e04a86968303187466641778c5a05c630c8c8e82db07840ab41658cba0a2c3d141578c3e1c1c33587510e26055a0acc5b703c61e048278157988614d20a8c50f0bce37242d5414f9c6a33243da84f70e6a3d620a5c61f21d1051626d861f0ebd050e0198cfe8283128c451413d823627ea09cc63916d504de1cb8544826b0df480a4133a166107a097c5c90659043e2c58ca2821b0974103874c82132aac2bb8c2c81ff16bc20b825281f71da464340eb806608a4117826f0b5102ce0f080b30541039e2538b0681bb088c182825281a313843e340c18b8e230a05fc5cd0b9502f62f68fe08177171c80340b98c5628a2059cdb30a6d027e212842106e642ca042c6b31a2901fe0188021024101f608d89c880f7287408d89c680f3050403c84af096a30c203cc14118ba05042548c3680eb3cd477f81491cc901ce89980731d92055c719407382a2052c71040618c0e185416540498fc20f5c73d403f8c6e00de6a382ca805b21ac35a402b872a228200ac61119d9004e3868c9e80230c54145813109461a6a007c213117500362bb8abc801715d429d40079596320a002c6130c0a0b22001c10302dd000600082a3001a3a44002800318c23a3c0a284ee8003003474880050006003c74b80011d2605146be4001801e3a5c0068e91001601d474480851c2e001c746814d0006037400081cb1ab63a2c3cf8037007a3a3c12081e8801f000c74f800d1d22002c03a8e89010a385c0038e8d029a001405e80b901ba09840c88ea500f21a940099098801b3a5403a8e89010a385c0038e8d029a000c06e800d1d1e44843578741000a097c7528e9f0bc23a8c1ef8784801b001412e8e9706b2095c749825f1d4a000c74f800b00ea3a240428e17000e3a340a680dd018e003c6aa8241038a0bd41158e8b0bc21724751834907be0a8c03f908d059d002e00280030192031c060800b1d22097c13d80e68017001c7468005017a021470b800b1d2e3a7c084807c8017001405e800a800f03d40014005821e00440028e91000e002e55480751d12000c06e80851c2e418c747820d1d4603d42ab8e9f1d1a3a6c3568774800f0014748801100ea3a240428e17000e053474a8e8d056a1eda003c0110016000404a8093009100160028e8f0372001c5bc80051d1e021470b803d000e01d4744800301ba032403c8d43029a3a346a0802b005a01cc74c4005800e01d474480030186021470b8001007e05347468d41001a1a940158e99000a422400a8095012e3a4c3188e9c802b000c03a8e8901ba380a002c007000601d474480851c2e00fc0a68e8d1a820034352802b1d3201740fc80851c2e00ac74c80030186030400081b7000a00d401683711d35003600880851c2e01d4744803f1d2a0534746835b000e000c06e8061000241d40068387002a060438080499d16356c749400d812a024c0068e931d161b140fb403f800e004403a8e89000603740428e1701ea3a340bd908f1d2a0a8c1ac800b012a024c46b400b80ea3a2400180f51d1a05ec74f80dd0192021470b8061070e42f4352803f00fe012404f8e98800f004403a8e890006037406480c70182021470b806104f6081c7518e8f1d2a03d41ac8e9f1d1a05340bd800b070e43dc35290f117fa01ec74c80070b76059474d400b80ea3a2400180f51d1a05ec0428e17029a025404988ef001501ee00180dd0192021470b8bfd00f63a641ee809f87963a84039c3e31d35004603a8e89000603740428e1700c23a5c0c380f51d1a05340398e91054e0042039c0731d2e01f60428e1718c23a3c01e800300ea3a2407a8e8d029a3a7c0c380dd00c209ac7498d3f22260732039c0731d223a7c00180851c2e03d40684073854601d47448e97030e000c06e80851c2e01840398011927e2c741058e8f1d46002c87b8011216d002e0018e9f00ea3a2406e80851c2e02540058e9302661bb48088e990d562ff2039c0751d12000c0428e17029a03d4746404987ba056403f402b807e0f5c35f401585460004007812f1771000e0018ea3002a00ac2ab8e9080573a7c00a806f001e01f4015842f08523a9474e8269013e036a015c0031d46335c0158e9304ae3a7c05f80851c2e0184059809521ee446c38182a300fa00540378001001e012474e809f01b6099c0398e96809300ac74982571d3e02fc0428e1700c20124059c07d00563a4c0de8e95002a01bc0018ea3001e02ec09b826706b2036c2f08283013e3a941198e9d0b2a086203ec02b1d26095c0428e171d2a3a7c05f801500c2109c21e84411d3a) (ReplayFast.packedGroup 6 0x1254551429f835e3d6c1678f890aee15ec14f8c26821304242bd850e8a3300ec726450f8aea2b3a282c57b0aea12ac55944ff896e307a27bc4f7124e128c59e44f7892a12bc49444f38ba20edc2b544ef894612544af445189b228da18ac6f31a362dca188cd4705a10b6632b865919110b167188a3e857b0b1450541bd942e00460de82bd13d223e40088a0c82cb11440b242bd80da286213dd035181d06f60368b8b171206f45b441f983f213942768c18804b12bc01241ef84d61c8a0decb1504ce29fa0d5c1ef141506461888c06821b325c312865f09c20d5a036ca77142e01b4086830303550436507810d1bd201b2086c27b021a284c03a89d7135228444e084d718810436509806d05b204346f482bd037a2e1c0c88b330516078c14d8709220e358c185882f1845064631284dd2032172431c851b032222ba0dec62509ba40644d4410d80da37a450982bd0c4a01b426e90191352275c0de861900ea2704506810d142a114c79e41bd857a1374312806d203226a44eb85c90c3201d44e08a0d021a114c0de42d997862c8c15e8bc10c4a01b426e90191426114c18a8de905b10c5657581e30c3201d42e4812f16d206f63de850f03790b6630c807517822bac5e18b23178a2da422981e31e7909ee32f82bd00da0c1c1dc41ab83560af2036c06d11f106ae32f83b880db01b450b84ef142501b60d58cb1142e284c4fc806d035e09ec50883150c760b64278c4c91eb50c5603a83150b66049c50a8c991bf106ae03a8a171426283431584a317e216dc2d989a903562852277c9c114ca263a0dec1bd0c720642275c4e10c4a185c6ff846f0839133e0ee81df166d1296144821a893b30ac4a884a31835124e1c18449949a1b9218ac71906290a5e14b813486ab0a042248686857b0d54505401980320af204dc0190135016600c8058817f006405f4485803233da241c0191cd511ee00c8a7c8897006472e433180320cc2224c0190ba9111e00c8e2a88870064546429580320a5221ec01919a910e600c8ce6886f00646a444298032355a1c3c01919750df600c902e81b7006406d4035803200d21b1c0191f990d5653b88f903de285c2f489c086a33b3464d43118d8e15c2162c4db14210a7e0ce895083eb146c89841ef89b2283a0d5c65f00763f6c28d8ea683231b1c898416582ca149c3e7414180322dac65d41278ae643d208ccfbf09a23d32086c9c103c6284a067c5150161030e00c81f480eb196c507406d870e0df2035c57318e501a6825850080bf006404c9083006a3f341c78190805b080488b40279b0a0a7a00cc7e900321fea012c11b1b79006602f802d04fa137c01690c100da01a40128019004e07a4090807500d6396c25c835f1076369440f8cf91fb501d600c80250242009c0f4802d2182162c40f8075107633e449d8ee680eb00b4860862506c610a2039c4bf0ca100b6016807316ca0d54351805e80e7017c01687fb175a01aa037c287205901ae037806907f900e62628f5a805b1f4c06780c300d601a40128019005a116c09381ab20b100b601c83bd03de01bc036806b00d2009400c8141005a216c09387d100e64164247819b00ea22b47e987ab0f6a413c39a835106160b1c43b8db11ec204c418881191e6638cc797842b021900b60168038828300e463d88b5005b00b425c805e805b033c061806b00d206ac016403990b2050463d88a920160b14089803900da01ac034802d091e228c31588dd1b7e220c143905f10e9050663d88a9007207bc0cd900b086e21d40a090811f9d10de035806d058e0c2c01c847b11450b16035806920b2402a0f7c89b0b0e0b1403780690032009c78681ee858b0b1403680691cb6209221ac44f217d10c626e8504858b10c416287e2886313d402f42c585be226c034858d097e0b12214c4dd1e4d107e27684e51455104e30986090c1e18542b6907f1e21102e1d084e11c3510262dc87c887eb19a476e41c38a32070c2a043f39bd6341c2cb43ef864a297a1f4ca3507cb28ac1ecc4ed1489026e04d8f0487a742a41d4404f809e1b02051c0a308910f0604880971d6109ce31582728147251c05142bd9f9a11fa03cc0790e15013e15e83c10386013a15ec58b0579013e02781ef0a261fda1e0c1c3009e0e5c0f742bd809e104a110c523044216aa154c2bd055227da1dcc6250f810ece19483b186060be21d7c069009a2d821d6ca6714f2077c0f08ade87130e241d68939092a24ca1d6c497095e2e6a1c4c931171a128c5c943878dd630a424e895486ff137c21080ef03590456111811486fb1bac4b78c1d096631720d6c421035a10721bdc24b1d510cf619e85d686f3090c45c437394ae184466f436d940e290c0ce89068697172434043418cb61974592432f8c36224204fc675013d0aee15d87aa865b12ac323431b8c322d6a18ac72f1c82411a180ca45094e289a179cae1149509a62ba869f04d10bb60f0899485cf289c2558a1885c73ffc51342cf859e15dc2bd8bea859f2a6454f42c580de0ff444d427180c209c40fb42bd89e60aa61548a09062a275215dc75d1b390ad64e78906855b0c3417342a9861e0c344f242a79dc621ec79442a592f216cc4bd429180963b842124283815a04820f8c1f1148109ee47c89f9033a284213bc6b70de9074630986090c1e18540e88c0884e7)) (q (ReplayFast.packedGroup 6 0x105c2e88c5683ef268c2da89d31346084c67e85f3195907561c890b306fd07467b089cd14a629e4535880f14e50426093827b02120744100827d03ee0752100c109040200142ba857714fe09cc32287b50e6a15d488689f8840309f40e8c005040207445c48af7154e2cdc2678f6083ef07dc16741d184020014139857b03a2245a100c57503f315dc4c741f799920c4c34e41d5800a2a1c2bd8b8883a315ec2ba850503a229d455982871b8107460028a7f0aea2a1a0cbc3a10a89062e1c8853e809f144c7fe837119fd00160278923000905861c98160830f0e8429f4167a03a0fda0b0c513074e04020aec5150371013e0028e2f000a2b04027408584fa178c311892f1d5217441bd83911fb602145f2404f809e18fc09dc4c721b904b632e8bca820b334c232404f809e38bc00240b79cce3c040a98f5a813f1b047708544813b0e846848a56810715141c8843c809f18fc0028083125e3aa402e85130c7a188c402857307420e442608c4519fe110c100804f0d76329c04e81af06690216331866d216a4214210824d1c99020e4978ea900ba144c31e8573072233fc100850680b718ec19f8684800f178c003837e805b13bc4bb8c32800f16e44334005800a04940034005800a001c2b985e30ba200b4195827d100a138402d906d0849016e27086250c7a016c239838f11b2110c49d80b7059100b6402837c800f00144028573214e178c14085d101b6001c26f81a70a11001e00285731e7e09f401b80051bd207e40028573214e0a0440285e30ba2036c195827d03d63cfc003863f005902062d98a62805b18f44028573098a447c1da856301e20e64221802d05a204ec01a40718a4e2fc2003c63d0ae6001c45088490bc6183430886151e7e13aa016c51f005900de1468323006d001e00380051bd201c421881f880e315cc0028f3f04fa11d41c785e30502174485981ac809b0dbc284403798fa345c6a38084805b080401683e703a9001e0038005065620142b98bd306f9001e01580070c4a18f401b87371092401c30686150b8e37fa01bc6250c7a20142b9838d073a11bc221861717a62362003c611072a2122002c63f053e001477a85cf0a4e174c2e885b905be189431e88050ae6001c185872d006e0134100855b057e0204041836300e20582041c805016e393410b816b02ea2d7a040c625100a15cc1a380db0cc6185c1b1839d01020fea026c037100a0a7c002863f1dea17442e9872d000e0c2c2e785270b720b7c2b98bcd12ea01c407983fc806f201431e829f000a18fc77a85d10ba61cb4003830b0b9e149c2dc82df0ae60ed42b18559006e2e044ba82cd03ee110c0268071891e19144a487b50a8e1f6c1bb40378cc60a345774007900a18f414f80050c7e3bd439685c705be041401b85630402173c29385b90ae6001c1b18061073a058409683fb091e01c432280830f661ed436c8735013e12643ed815c800f18f414f80050c7e3bd42e8872d020a171c16f80370ac6156c2e785270b72061c165860f0316123c32280830f6a1cd404f800709c6059c63c418b8c4a20142b983f702c20e3423d41878c4a0b0405b866d11b2085c3ce847e820b18fc14f80051dea171c2e882df0c7a15cc1648baf076a0412026c39d009a0ffa082d0b30e6d0406312836308f50136026847c813f13b42738bd716e62fe2006c00d013e15dc84a409f955a126c558400d9f521254253800c800b027c14f863d0c7e15cc26280050ba20edc27981010acd03c61ff816b0265020e291854912920c3c5e88577152100166808527013e18fc2628079053e18f42b982df1ba219146e987a90f6a1d9c39a80051172171c3468fb50406020c30a828d05820afc4288f371f36091403182611d82024407840059a02149c04f863f00f219143da87350f521d9c26282df1f5e10b46e8829f100a15cc0028083051a074416082bf1f2a3cdc7cd809504b2018c0c380f10ac60ff40b08fa702d6110c760836703b103c67cd8faf085a3ed45ba818b0a8e03a41a940838ae604041008dd31ba218f415188050106158c1fe83f702c205ac7fc8375013a3b0407883af1e6e3d6c0d98f00810718f46e98dd10ae6040430b844d04023ebc1de82a3100a159c1d583b5091a0b0c2148f371eb61e143aa90d301063c0408283af17ee0ffa080c55d07fa05848104005813e18fc26282df00f23ebc6e98dd11a020a7c1de863d054615cc7c680050ad208ac2e98ad5051a07447ca87030df21d043c28f5b17de0b1c0c78966800b3e3431e86130a3a00141668d47032e3d24859813f1f5a314c08084d1101612647bb8f01023608245574335a0061ca424c433386660cd2246cd010a4e18f41658b75025a12342914335866a036a04fcef50b8e174c2e8854d09be180430785090cee40e4127809e8a4f18a4293454d89be201477a85d10ba618fc16f863d0a12153405382ca8a9b20142148508806f0a3401b4549953615dc5f94547954215dc602453194da15dc59545278c56148e6328577157d0a7e291863f05be1324375829e8a470b3c31f90dd091e0b7c77a85b90b9e04244a4830f0a4e0a3429145278b9e042424785b912920c2c2e985d10c7a201416580a72279148e4f684ed13dd07e608481f90af615d46428ac68a1f0a346948037806e02d213dc5050a1e15dc13d450f954a) (q (ReplayFast.packedGroup 6 0x18fc16e81af03a23d6c09d8f5c843b00e400680b79376278405b8988837300e44ea40b78a2216cc0f08432807300e400681b9016e095c006862d0c821ed439a910d1246274205bc23b043a18fc16e8257045623c412b863f098e02dc4e2422b84ae188c31686410f521c5426e8cb70455095e31686410f56413c83e424d83ae230209ec4f9027a250211dc62d0c821eac827898d137e327c4d3421d835e18fc16e8ea903ae08ec56c821c84773aa40eb862d0c821eac8278fe5137d08760e384f0838b162c6eb86231d52092c7ed41b99c5e00e209bc58b026d04ee2c584c88263137442b824d0262374a01cc62d001a19043d5904f037200e409d88351b62272a09dc9cb0c5a19043d5904f1fca1a2431686410c4a1ea438a813b09ba32dc0e2413b8c5a19043da873503aa0d4a098ce13042d00e6006862d0c821eac3c090af037204c4344863f05ba003431686410f561e04857813b007237ac1c185b30cb2322c26a81b502d6085c127803b0ced00e60d781c7007104ee0f0813b132104c631686410f561e046f590af0b66413c32c8625043a04c426e823b196e1a2211dc62d0c821ea438a823a826318fc16e81af038e2ca44788689038e27140988f21229634943d3810b1fbe2c942718b268373280c006862d0c821eac8278781215e06e44df81e11b6204f448841b9801a095c26a81b9137d095e00685b30cb2322a126c8570c1a085c23f8d950ec104ee2d98fcf0f5219643168287027634aa0dfc38508d1063e81f89c0816f02dc3ef81be816f06fc8888b7f031e02da10ec17709aa08720e8c1d113a908ee11581b9038b240c5168a03038a27ca115c9c5137e23c40e289bc843b3d841c1852b0891084e30f8864817b179405e418b8a2e062a104c0930781080e22a82568403187c418403f85a600fa0ecc09103b1039e26d80e683f3026424140bd8cca02f20f6c38103d907de17e844a83e307c42d981d59406240c0ce8a3e83a3277c0ce88f2838f3afc4e441b98c8e1eac82787810cb214442498dea810b16cc6f58085070613542404167896e127c4b6413b8c321444317845f0bf104ce0a48f40824f0cec19c8436810b322c0b8862b0c5a2e5c25a893280e3196c32c8a38801f0e5427086a10056115c1418424801b0034038800f010a19d4127839508490216002807104fa049c0998343001a003c6f180850c7e0b5c6e283b8826701c4182866307720036093800d1c5e003a006c071026604ec3318305001a00ec7ed400d800a18fc16e800d098a06bc7ad8f890aee059a0dbc387048209b20b3c125106a3c0209dc2f3000a09cc2b980850bc616e431f89490cfa1f344a1413384fa01c2084c601082504168138137072e06e40aa8517026503c685189d8810b001413b80f10aee151c042830d151503c600289730aee09da042ca970aee2f82040c279189901d657e8afb0b6a3122038c00f1c5e01c403a8085130901d600780750aee0204078848f1f9e1eac827810481e315cc0b390dd0589020600289e080eb01d44cc800f0102123c81e8986810315cc86e8167038e3fcc5584075800a2622038c07100ea0204042c577136502060408a6080eb16d42db8a4680e301c403a862d001e15cc87a813b17e2123c86e8167001901d60028ae50aee2952038c071001e18642b990f502761a548188075091e43740b3808501e215dc082cc9f139503c60788c41133103c630c853114f204145394085810a03c40844167872a059c39b4075800a38d45f8862d00ea2a2a078c00501e215dc4f040f194d2118c5434075800a15dc43c821d163501c6038857321ea04ec00790070ba20a046a2848f21ba447c1da800d072a03c2038c0850ae643d409d800f200e16e4002863f0c321eec3a78075071215cc87a813b00e101d65fd8737080201d209dc6570cb20c5c16c4109800a43cc5c74085800a2ea42bb8a8880eb1d642cd821316e1003e2b9800f0fd601d40424105862613ec3d0408583f2284a03ac57300ea15d42bd899880eb1fac007c109000a248c75481d7001e021403a810517ce30545c187e5165d04162bd820080eb00140ea81d1199215ec3d5904f00e902160848573001e3aa40eb8923000a021425584950bc62bfc5c28c1f08122cc2042c1090ae604ec75481d7125e0e0c4918085000a06dc2bd82bd14f618a466481050f5617dc827829b138106de00281b715163d8453c41b7838e18a466481050f5617dc827829b130d04ee0db813a83ab2d247b08b9483a329bc7b08a80838f136c4cb413b82123aa40eb80050276275c7b089c0827718fc0848ea90ae6415c2f1813b000a003c31f82d70982338c7d383c91f5d003e0848ea903ae248c31180050c32074413e81c7182a2e0c6088af3001e01d65c18fe5165d003e2da80750e121c4c883866b001e13546f78bbe838f0424754892f00ba15cc0e381d103aa123c25390dd142107562b981091d5224bc2f185d10b7207440eb83831246075400282bd03ee3d8459884871675074613e81d08403127c55641d1821208040e8857b02123aa4491800503ae2ae45408ab514b22a3c00785b504261c7c0d1823a83a309f408481d104033aa4497805d0ae6071e1818c672212071c3bc83b1064e05ba0fbcbe30c3207dc4f141d18af612ac0028109124624bc75481d7131215cc0e8837f0bc6) (ReplayFast.packedGroup 6 0x413c270861b149a1e8c14389e483fb069c09884e10c4a40641aa41a782622fec0d381fc827718b44f2413184fa04c405e813b03fb02f44dd89a121fa261a098c131043607f405e800b13ca144431685b30a4a2c347f0421b8606198c7ed85fb1c3d07f600580bd02622c5c28885b30cb227444e18329138a125419c8641050a1eac1d9878f0422372c2cc413184fa04c209dc5b30cb204ec3168287043626c407389aa826304c40d3c0bd034e0a1c6d0821b1309069e4d184a513a504c605e86590a222c5c4de89bb138627141458338821b0c0430d89f7144e27940988a3c817b09f405e81a7021a2b4c5738cc115b104360fe8639021907f6005834914ce2b620d3c0bd17f627340d38355021a17241a08bff0c0e181431385ab03fa08a400f802f15a20c5c32087ab228226821aac00b13a1069e402800b034e27421a4cad315d1069e89e81a706ba0d5205ec36f0692149434480bc801709f40058b4d0f561e042928689215e273456989b486ef0ddc4ef437b935e135c4d8437789ae2772005c27d00162d3418cc7ab0cae186c292836f0e322ffc3448318801709f426f8b4d0f561e0432b861b0a4a0dbc38c80bb0a3622e41bb90a105020044114801f015e10941c1868900150dde330830307720d261a481b886df14942db89a313421a2456c42fd870a0bf215dc2bb1bc9050631d805b119605021b5d09d19390c7e19b831e86cf146c23d4191917209ac0c84351842230ba18dc1c105c60c6c2f285f121710d2656982c2867f046c1a841cd8a3e073215ec625057907b621f81ec84df1484137405f80a6017a0ecc42b03b109a6253826883f303bc0fc433b82c616dc41a43398c32125421a429f98b6126c25a896c817b02f414f8170866b1b1c0fa4045808a125461d4311851a0c4417d432b8656128c24f8956865713fc4b843278cae1964634421388a6084a18fc5c91c19073614781cc82d30ca40b44317862e12c47e540a381c6028a07fc305044603fa18bcb4b093e2cd2186c44f13250bfe850906e85fb12ac3e742f38ae6328c00642d9898a447a0c8c5c90c7243bc28d8190859f17742ed80da802f005c25a84a3145504162c58104859b15cc468800c859316e41f942c78cb619745da42c5a04641320e2c63f038a127214fc5e7053d0b0e4d584d9135d0a9e1538b6f05fd01a60ce806885830e5436b425785f20d240cac2f9032a406a11dc257047638b215fce6d1ebe054c78142bd89c233ca157c0d91e6103ae29080eb04dd0a9e5ef8c03061a2e9a14fc61b1f3109be20885ae81f71da407d826f09c631aa149c66d11b21092141c3c51f0105ee2da8b0682f305e40bd831f20e21112099cf1902663a1a13dc2651c1109e62688e8084ef3dac1e58f6884af0a9c0a9814d1da5093601883a8847721ec71e41ef8b8e22bc0f788b883eb171c0fa41fb83f63e9c86f8e6684570904806421d9caa395c1df8e52841f1ae434983bf0d3107460e8820f07be0f54730420f9cd20f5c7d141fb83f639941e38e6283f70f3c86d41d19f6239941ed8fa080ab230478f83a109c2449c2128055003235bc05780c9216640a20e2c4b7093e25aa0dcc9c709b2270a0bbc99509b226420b2c451144104ee56989a282631d740b240fd8be611aa05bc8c1074235bc0f38018808f011c255849f1679011e5988495165d01165df849f178d00e631686430f56413c6d88113049a2b6200ac4d913fd000e1828293043e406c1368002801f003c00a803912da25840b3849b12a61cb44bd40158072128c517800f801e23cc01c800f0946276a007c62d001a190c3d5904f002a003c32c80390c7e1c5c2da8177008a11846d884f6808b005401c800d001e18fc38b804709ee18b432187ab209e327c4894015801e00e402280b7001a03f40068659091e0e6c09885b502ee135400a84788263247424d872d123d03f6247813115b2075c1b940b780720114006862d002e137432187ab209e123c05b849f11f200ac0898db111e1021647d849511f9005e480849b11f9003e01c800d008e021400784f70c5a190c3d5904f0c7e2b646d881d7002e20d409b81fa802f18b432187ab209e36c456c87a90e2a0a1c1578016801f123c07e800f0263249424f892881fb18b400686430f561e0426e848f050e42e40898481070637ac1d0848f0c7e28b424f800f09390216023863f0072003438584e10109011e01c804509462d3a022c045007212dc251848f01fa011c50640fd801a137405bc62d0c861eac8278a2d0c5e0e0c24081131b622712023c58b1e45011601c84b5095e287c01c862d001a190c3d5904f016e13840984017808a190c3d5878f0cb218642888c750c5e076c3d180fd06d6005c0234085925618b432187ab209e1e0432c848f1b62044c24086eb010a0e6c7e84131896a12dc2518c19091e33a4561892a816f12d4251862d0c861eac82787810cb2123c4958c591b62044c04240398072278c01c800d0c5a19043d5904f139a3f946d8899b03ae078408989371182291a01cc03911e600340dc8039016e26244d189bb01e3191c3da87350f621bf41a981dd041e054c02040b78072003409880b7137600e407886690bd22762078c00d0072196431f82dd191603c40e2898913ae01dc26386a31c22399a098c63f05ba087409d837b026104ee10e8039001a))))) (q (q (q (ReplayFast.packedGroup 6 0xc006895b12c2196c03c802d0b6613dc0b8816d010a18ac2578aac80f318fc004807880bf23e42518a0c805700240e240038006123c86e4003855226dc26a848f001a28ac315849f1392284435083950056041c089864321721eac144904f13e20a840eb842506e6017c5858003024d0ece89f89f08763138c51e43af8eee32f20dec38503790eb637989f0875719341aa8ff48753314447643a78bd6063e002864281fb063c24040b383c20a8405980fd0e210e964c8811b130d0e7628a8186866b16240cb840b04fa319c596424b89be0cd2085c10b049502de78f80b6806f00cc01b439b8b021512098c30f02610e667e98a0c872700145a6416f98a605ba03ec07d143d0e4645785c70a361d6c82286c68183030481942bf939a19643b742b7a13a325a0c5c23b056e0afa041c18b01050e362278b44816f138405b42218b8e088212fd00104bd009e08d802720ed0e26785848b1d9d0e1e7668468870304f44df437d8cb6322a1a2c39b0b062342170d0250b1a0d5432940898b020222153c2df054d0ace019800a84970acc8a541559c92051e0a38e36809b3b442a04009a27a15fc86e85e3214e140c7548623049640e4026815500121092125c24b00863692004d0ad001210fc46c429390f229a452a81e3150d09de1d68acf162607745b14203804235d20ddc203037509d603c8f0084b7014c71c4253817607ba124cf8b1c9a10e2122c58904e9081e2c881d3861e0d12009c61f0025048e21581228377248449681dd122d03ee07d800b1f3d063e0928121020e11e20afc6d502bd06166898d110ced060e0028ad282f3054c58e40df9c5e0172044c6350c9901960c78a0a80c73bbc71682071ded010e30580430316150429f83971dc2198403190e32165018e00480892092085a021c66d00c6010c29e82488087198c33080631d66182c119854317aa206c2fe865500ca09141dd80890086074c35c86bd030a037a031c60b0cde197c331823304ee094c2a1841717aa44b400480890d1e1aa42fe819f02f20c2c6bb85e10376101467884450b2a096c031818284ef19b429e8155084905e60bc8592844b0b7c194421989d2086207ec76301f9083e30f8d72837b046c1fa8538836720d400582b4817b2964816890a803f007c49e409b84ee026c1e883c91c95026e7b283df1c9100ce63e8d17044a0a3478e8d1906460c0c330812f006222bc2d2808705020df404d819300660ee489e89b70d12049400281eb0cc20a8c0d980bd1dd20b8c19d81c08367364c7aa8f2d1de219dc0d984191d7500ce68b8303064622bc2d2812f1a3200c40f58211007e19840108033017a06f442b80fa837b049415a8ef0806735e47b88d7b0cee13541b28fdb006502f6170858f0546027e130843b1c0e19ec2e04087881e22ba019cf511ef613f45ae8b0f017a3202018c8af0cc20c0c6d28415125d008644e802110fe30f456e4021959a21fc5884011804200cc04380110dee02243308021006200cc80e8447041d00460108087006600442b986f70c16180c33086ef011100460088021010e198c04f81bd0b0a0aaa043c65f0cc6012c04380c920ca0a4a04fca170b12027c15540119382198c4f486610cc60044006865f14323eac5f6437f99be061c0eb857317d903fe28a80ff01950dee827875d053a17dc54e436f800a238a1b5c63d0a26062c3f5853f074a33fc39883d286cf04e402d833d01b5079e0f381e500690d5616a863705bd09de13b8e4e86a3397c7c3820b1f390a5657d90cf168509d631a910484db001400541518afe07ba098c5f506a2054208ac3050cc6188c28a811504463c5c13781f7052a09d466e826d02621b344b14297852e40521a4c61f1fc50936006864282473fbc0914215803a0932045c2150115052676f8e4b02923c92194c60706510d160028344868f3bfc77d83bf1df90d062c3856c843f087c0e64083a0b600d40f3808284e318446d4836280c309c4030405d8c7a24bc2bf8ea9009e017439840bf817e178a0a5c1e302950ce632b865d15e10abe0f08fa484070abc48581e1123100fe1468323007e31f203fc07f04050cd6064840f03590ca6308861515a904b632b812c86333df47bf83cb04390c5e146833719390b3e270841c855f078c48642a989ae43e2153c63b066e143a145c335115d09ce36082aa848f19841b34199809606640434243815a0e640da4061868e01820fcc5a90b56089c01a41a798da09ac123412783c60dea05ec61b0b6e078c7ee400b8016003c2e38ef501790376182822301ba02b4055826f01320a540fb8195024e0b3c20785ac821b0c1411180dd04de0264056829503ee0abc0fc40bd9a0202f408681a70016003c31284e1060a33ca0d3c00b034e090c5228a0900160aa46fc89088487086c5a687b50e6a002c153834f1401043600580bd001e0304086422981ba0dac0568294821b069c4db8bdd04e6190c0b887ab021a0fa410dc4e709ca28a20fec0ad0751069e005800f017a04ee33088b90076090c7ed41318446095a05ec0bd0016064400740bd826204ec05e83190c8504ee314862d06922c7a098c9b915a6274205ec4df0016003c28d90a120721422005c00b001a15cc79f400b801604c431284e1034e406409d81a7026213843129019001602f40fe85110cb218bc1c186430f56) (ReplayFast.packedGroup 6 0x2c642a8fe510e502be38e904f012602542f582eb0536215204fc035013e077c3f681831582204a04fc06b0cc2077c018834d10ae0024184809f0176284c45f849f21c1027e03581df00160e4c0c7831f012318ac46240358fe204bc38e870500d6024404a8d97006a027c42081ff060e14541d88cde813f00d4097871d00d602bc0eb809f060e0e84065409f825e00d4057871d1b2e027a057c71d1b2e077c22d876b209e024c04b82a105363f9408985f50bee17ac439832f000a0c1c7f086690759027e0f08822806b413c01a81d7053617dc05b87050122025404f8239108d027e3b587050126025c048809509a619a411e87ec806b04bc03580b7006a0e8c06587050122025440981ff0fd900d6097806b006a10441c782ce806b04bc05b871d1b2e01ac2c78093012e02440588287015e00d4061800105323ae475585a505ea3aec04f8eb681871384047806b015e089c00c8093012e065420b8ed505323d0a01ac0af13ce023c0358227006a040c3308031069a077c31f80930122082475785a702020b72057c28700d6023c07f80c7015e08bc08180c3006a337c0e6816e818f01ac0478093012e02547a285af0206030a057c06b011e103c20b80cb02de073401a8103015e41b406380ee82df06940ef40ff850e13840ef808f118203fc0b78417003207340d2c00b10f905be04b80951ede0a6477c40ff8122025475a8299000102c609787a91faa413c035808f053a044c46080ff0c22115c1b181f9044e16e40e6806b0062077c005887d036202c447440ff825e413c14e811309c211fc07f82ef02dd06560ca806a82df01ac049809102de3abc0cac2f1057905be047806b0c4a091c018834d03be18fc16e40ff825e1384827829d022611fc07f809501223af4018834d1a96077a07fc06b082e223205bc031025e1ed439a904f00d6023c111826f045201ac18280b70446075c14d828519ba06540b740b781fe075c1508113016d04be09787fe82e7075c3828091012a08e20b4c7050122025411c8842825304a43828091012a079c3f641378ed6413c0358319105a069464f831f0fe504be04b80930ed631bc40341298ed6024c04b88b118de2322035c06b03be003440a812f18e901ae035812911d6239c00488df09ca2332035c1df001a01ac097c7910f5a09b2035c1df00620d3400781290126025c03585e70be617d40c787ab209e1dac0978ac100123aa44db81d709a60a6c431412f91d2232427688be80d7077c018834d001e04a404b80950b3a167c2da85b900d623a4426812f0f560e4a097c1730062024c04b80950e3a1dac1748893060a232463784e51162215c46d406b83be00c41a6800f0c7a144c754857f0ad21ebc115806a82530a0c3d5871d03be00c41a6800f1ac60cdc491830680d7077c0068097012a40742ab8f968063077c0188373025e00340358397025221f2035c1df025e003403580310ff2002c10e83931bd223aa097c06b0ff200c40ef8093012a05a400582b3072604bc09b416986e600c40ef839702d223a45a6857304a505a61b9806b0ff2024c04a8869192205a4449406b80d60dcc0ef837d001621f43168031049901ae1b981df06fa002c1d988e910fa18b4018806b0c850ece1be81df00622d342b9825300190df601887f903be0e4c1cb837d1bd221b21cbc1df00620e4c1b987f91bd223a21bec1e103c61fe413e881c86e7248c0048031125e0dcc1cb81ee86e7235447284e3118907be0ef86290726077c321857303de0032191c1e1192104de4368c91112d00c63fc8031026d0aa61b987f0826f04dc3d5429f90fa3f9443441378f1e1dac38e8137034a0c1c63a829f05510c1e4348d97112506963b5871d0126025c18c81a51b2e0df214fc2bd0f1e31d438e870501220254183829f03cf07fc3f841a58ed61c744428d97063104de0ef8093012e198c181813718ea0acc4668c6f077222ca09bc3030cc6024c04b88c918de0ee4458403183ce00c4181866307721eac3b5904f063241f43f94031864631f468b828d00620c0c331862303be18fc04b8091001237bc13e86b3076604dc1dc8d4705a200a430281a50996150c20d8ec4876708ac68b41e783ce1fd21d8c8410ed6413c3828093012e024404a81d7047a0a6c33485f7075b134c44441e78f561c740f3437d98de222218cc093012e0c621b9c71d1ea50cbe05b8884863321746378862858b00cc4e642a9939a365c44a429f83be213c15988411b2e20f2141c1df001a09b60018646843b42bc6838c7483bf077c403880d09c6200a0efc819188e077a0f3cd970fe1077e40387f10ffe1f5408d876d092e200a077c08f01b603bc11741c783ba209a0b9c1731a79060e0c1826d15a5060e13681830b6e2ffc1be89c683073e4c0058183139107161d989c882930b140a441bb863208741eb828282e3071c4df4167856a3b6a095c3ad1391049e0dd883502c6077c1d2411f9a06341433b41078cae004a042c3ed023d01e61f484e70761017e47989d9023626ea015c1e1005500b608d88fc802300445f2402b83ba2c0a00bc45708aa079c1b94003800600b400b8fd11bc61baa00bc003002e00aa001c00302ce017c14f80178e5a00b2001c0170b6619640168003091e00340e0832f02e20e0c313812b08aa01e4396832a80f32dac8598ba4805b)) (q (ReplayFast.packedGroup 6 0x28344c780ff03560cfa07fc04103ae07843f38a1280db010403687ee81df16cc0a240ed8b6e052a036c04300d901ae3258f84808301ac5098a17001601ac5098a17008201b43f740cf816e1eac82780050de61e1c0e981db0431010602088f880d7248c035409b8a2a15040eb8009188a3d82048c5150afe061a032c1890916019200ac639002a02442ec80cf19b638bc04d86c718a9026e00b801481230054047c0170121005602e809b012202dc3da8735002a023c50140158136024405b87ab002a26dc30c82bf013603b400a800d136e288c157899081db026c04880b70f561d743c0801521de01b44db8f3b1b6e28ba04dc01521de01b403889b70136001405b87ab0f021d7407680ef01fe0e1417e84650be60bb429b40ff816e1ed439a805d0c720adc4fd40ef802a18e44e489c3016e1ed439a87ab0e3a017413485f718da325c18f821106160b9415b8b2081db026c02e8a03016e1ed439a80df8c720ada04dc00b13c2017400a90ef00da01c431c862d0c8a1ed439a82b70016280a038c4ab0f89016e6b1830b0e65005602e86190c72016c04d8005016e1eac3da8735001200544fd82b701b601d461f8718802b002404d805b016e1eac00286190c72005404080db00e21c6206dc2c303722b4c0b24015816e1ed439a87ab00ba186415b831f002a0b1c501871b134d02d600589e0812b04e404a836680b7373c04d833d0c722dac0a0805b012a036a04dc6390696024602e800e811316d468789cc81070fbc095405d8c72173c40281390d060a0419840439c5e017419a804280bb026c364404591da01144c74043848a010c2c48083038601743a48ea9073e07a2041c245008601743a48513011101e603c83e9043628ca021c043010615fc3028e2f0012410a041ce2f0afe09f41d581870135010e2bf804301a20e842a284e101bd013e2bf905b0dee09f4027800f12460d0c2488e2f0a2615fc13e82d704fe020c1a8899c809f3404182857f04fa144c2a0853f1c5e024402786090c7a02d41b8901501b2090412b40b5860a448c2b585d1036d02462bf804d0a7e0c1482d80911a6e09ac17c81f706e20422048c57f0a8214fc331905b04fa00243118ed9051a18f400b8ca702c2121408880b5209231ec048408983e618d404483e30681037e128842481bb0a6c143828913a502c64db80b0819b196c46340b183c602c2065c5b3041d026e00484c281273b2c2fb8180811b0cf406d8de91f15020e116808d0a8501160a4823b01360f7c1e481471c49005e02286630c46144c31e828d0c2e005c06f8ed9010609c200bc017008a198c31185130c7a0a3430b844d016e1eac3ae8009125e357c4db838300f211942068a328107079410f406b941a28642768a0e802f38bc31f80931c5e000c445848f008a198c31185130c7a0a3430b801700b901167d580831c5e01ac05b87ab209e1bcc022875d053617dc70c8923125e27dc1c184651791020e717805d00d602dc3d5904f0a26337c0eb8f1f0c4618f40f28271010619b46dc86168107144c66f81e503ae38bc03580b70f56413c0028271010615fc13940838a26188c31e81610c2e18541428ddf08fd01ae56089230afe38bc00489c9019618fc2608c450a26188c002836b1f663854041806b019a3d9c09988f081972184273886e818f02dc3d580050c321c640e0865b1479030e4e88ad3149502de05b80050c8e2d3400180bb065502de0618005016e191a061c0050c8e030c87786ea818700143238b4d01d902de31d8b6b091e000c4658c9708521a8a018c031218d0196018910a8083270402081e1131d010600289c115a6010431284df016e1eac1cc40418a4a01b4002804116762cbc023806505762cca020c00500820e4c3d580650add0106292806d182a0b9c08d8040816f413c37989e9196e26a2058c5b702ad02be51e80af21de01b2057ca0f02ba0412055c11b06f5027e2628274813b056c1504097833a287a04ac0ab1be5024e0048c44812304940d7836d02cd01ae04e8124806b0d6c0d74031812e01ac0ef80350f5600c40c7862b000a22fc569885e80d7077c01a87ab0062063c3158097108a077c01a87ab0062063c315806b012602540488317110e20ac45f832310bd02460ef80350f560244018409783be00d43d58031031e18ac1c98923118900c604b8821006a1eac39781df00623f3c247809f1bc2066c27d850b012e20ca04fc09703be00d43d5862d0c8615cc0358c731071025e01a87ab00d6077c04b809f0c5a3f3c32185770af602bc47488ab00120d1418040af806200d404f872f2219027e04b80350f5601ac44080bb03dd025e0c8806a811f376c1a74035812e00d403581df0552023c18b8091872602440c7408f811e075c04b82a900d600c41a680dd0219023e04f80af012e413c0358031069a077c047811500160a7a057c097006a413c03581df062e0e4c0c790ed10d9027e01a81df013e1c748278031012602c41568d9710a5027e057818e812f00d43b58093012e027c06180b7025205a46378173026e031a061c09f0186210c0e3885c81871fb404b80930ed631bc061809f026d030e0eb809f006a030c09480c780d6077c179810f018e0cb445540c7969a077a061c1d703be210c45b885d03c62d3417988b0816f00d482781df107a3f9414d83a7107d) (ReplayFast.packedGroup 6 0x42941ac819f00460c74032844480a7007410b90510a9611ea014c05300fe0b0439b90b30192431400e84e100a60b0439b807f2166032406b8099011a0e5403680790dd211fc303860d005201841ab90a50595018616f806080a722e4029807b003a13841ca847f04aa198401986cf214a0ca203dc4e1072a11fc12a842300f60064054824880f7007433081cb0449014e00e839509c2107421182c10822014c12382c1072a05ac238858707fd01e630a844300a62122014c0290e6d01b63cd813f08ae11fa02cd097052901560e88040809f0164033863f009e003402a8041001201c449783830c8e1eac3ae904f0f5a01c430c80250f9e287c066806d00f216d404489cd050e2e4203cc01509ca2c02036c025002a1394562405982a2019a02ac0670afe0074033912f00da065c6c18c67073a01e4308860b0c0a016402a4079830e019a036c0670c7e024402740678016019c007c00f13c1019e033800b00ba292a033c00b00af00942768a2c8097192c155404789660102012c02511fd00e61c28040806f1ed439a8b72804b00940258046804b271c01c8041008e1cb400e8037001600e4057836f135e02e450e85e9004a135465b8e18806f00e40208047147600dc170403f803a32da01cc03f008e271c51d80b9096e19143d5875d0072021450e8dbf0bee019c2344039932a007402384dd007e28ec05c803713fe12dc32287ab209e271c2bd80f1007226bc00b8a37102232dc4f74039938e00e402b4067870a012e0048a36807f1b2402384bb091e271c4ca8a1d00ce012a01ec01d205500de0368a3500f200dc01e803f147602dc3d5904f00ba28f403d836f01363f5c4ca409b80122f6203dc27d135d01e600e8a48806f09f401e803700f2273479f863d0b0e0a2a03cc03f1476017451e827d15ae01b44e4862900122d4c22e8a70806f09f401b803c80e700743b9406d84fa00f401b806d09ea00fc51d805d147a01cc03c8b0915da099c52e4079807a00fc51d805d147a0dbc51b407395ae060c5a9406d807a00fc00b8a3a80a302ac3bb403f807e00f46f48078807f00f403980410d9212ec01f907b05a6014447f812500ee01ec036408582362872036ce21010a2f541a3405182ee23b455d8a71155e362454940398072277201ec03d1476014402bc00b146d014601e8a3b00ba28f4314865700a209f40048e2f0082015c006806d001a0ddc5cf8ae3174612c40bd405780ba09f47178a3d007a145402b8bfb07420dfc166803916d9015e02b857313ba01b656c89af03ba265202bc09b13b9014601e8b5700162d4c13e8ad716322b0459f80091392017451e86570c5a38bc02880e70b6a05444e64051808215ec538403d938e28a447f80570d9200f4020848f00a2010c5d08a8300cf07840de40518086014202bc6c9008e12ec50e40518236113c069806f0e2211443b181be808f28a40238d011479012e0218a36808f139c51a403d8d9212fc1de80af0cf201e201dc63f00760c7c153403b816a003e151800b140600ec151800b149600f42b982a3034e003a01ec2a3001e18b432187b50e6a037c151800b149600ee189862d11ee15cc2f185b9062618b46a74031943e3bcc4e4401d807a00c400e86230c42189401d81eb00a232940108af5098e330a01ec01d007a1b1c3388057039100f6018801d0082188c3108625008e37dc1ef83dd1bfa37ec260803b0bc213d40f58e011b0201b4217803d0145011e00e80410c4218941e580be8063188c11981eb003a00c40798104806308cc023806d0096007431085e1008217fc2fd8625192a32fc665842f195e02842b88cb904ca019c1e3906f1ac2330c1ac8ca1098232cc074817f09ea0984018406d803a0104338806d19d60f2c0e48ce480db007433880a700da007402086210c4a37dc05fc3cf098e382a053c01d0082188431283cb07ba02842638dfa81430074338806d8d8e015e02b841c8097007402080a11c1e33bc0258c4b198e015c03640a1803a01043118621014e22e4006802119b2361c0259102808f02fc11980a1014e098c00e86710c46188431280471ac214344db8c451926362c11b8c8b0041011e084801d008218946ba8dd109562b6c02340bf803a34ea053c01d0bfe17ec2b98f3f1c4e1acc0a140a18ce2007405080bf0392029c0208ee101ca0f2c6dd82351b0d03966558235194902fe0508b58814f360411a8db4803b0074338838a803b161c00e40518ce203cc0b5805108490076310801d21ae03fc086401d814e043407a801d1baa02fc006401d814e043407a86210bf6180416f82db06b200146b5801d05a2040c84d401d8c420b7c1ac8de705b60a8c33886230ce60ae409f879b1b4e0074629818504ba40846c68cc701ca05e2053c625021a00543388519014e142403c40ff9baa001407f40a781ae03542fd860106ca0d7405382cb01fd043631086230c4a00ec0f58021024a0ad467c410381ea19c43108625076e142416c40f5850203d407980c50c42188c31282df0f4a3754081890711da00540028577041a23c449a897f0fca2512081c62105be35643d2815302061e6c56441038206348a084c6230c4207ac10140ff8ce2188c33986210c4a049407f41058ce20662081ccaf029a356207fc1b3023d01b61eb8df080832704020863500da161444f8a0b11f2))) (q (q (ReplayFast.packedGroup 6 0x7600286c9097a193c04483610cea41ec1818087003a01dc06b86c7004a41e40064089800a1b2425e80670771021e5bf904108fd0076033801d00ef00dc03b805d1f8501de03b8041805200cc73c40378082014c01b80631cdd01060578e77008239f202ecfc700ba3a1203bce731e723d8c0a688ed041608347c88c611efd019e1558693006e1ae202bc0670555003602b8077010e00a40068e42810f3ef42688f4a80ef014c01b808880af01dc08c8057010d02be02b805b1f7502b60f0833e8157014c1d740a9823602ac0af40a78a5a3b72051c0a3182625f2051c4ed014502962c28004812f27ec04b88fa814713944b440a18d92001204fc58d0009026e021800481331394519400b988e00166808025000a13b400540958c3e19ac38986f3022e05f438381a306923f7411f811d04b2038405283210e421ac2048c6c706e201fa047c03b02d9021e7a784d11f9102067148f15009e3c2a006c4d11cfd002639a8d268007000c0068009001f0d7c63d400980da000c00780090cda000c0258e110a11012e0068085106a1b2410b803b0095003e87f800c8007311c13e800909ba003c03c81a9035a1b1c001407989ba1422001c081001e311c13e800909ba0a4400181eb0bfa01e2040c27d0522000c0f58f731ca2016c7ba407784f23912038c05300c60552033c69900c61ae2020c3bf0081018e1e4804080bb0f14020405b8796010202bc3d70081014e1ef8040809f0f44020404d879a010201ec077008100ee2bc8040806f0f54020403387860102014c3db008100862568040803f1284020401b877e038c0914017817a296a00ac1eb00c61a2470e820b1dc9000e0018020801b000c15a400b80062942002ca310007000c005806680070034002828f051a000c09d8fe71171001600180bb0c7a001400180870cc218f403d80150a360184005801709be146c31e85c703ea16a4019845905fe085421240178006021c330863d00f6146c761801500c2115c2e381f517f607e417f8036802b000c09d800d8c7a00160058003000a0d2c7cf400b8006146c754857f1172013406091088007000c00b800b0007000c00280571495000e047800300ba0034002805b1405002e717804e800b007c30c800b000a02dc3d5875d00760104029801b0cc60c14014803d002a01b4038802505fa02042d98a22810333d48878718807b006c7a3801e8053007c01e801b80a600ec020801b001602dc3d5904f0f52009407c80810de6024404a80290a5237d204ac0910036002c05b87ab0102014c0658a2e8123006c00580b70f56413c04086f303c2009402987810f52001433484d509ae024401485330706108c0bb800b016e1eac3c080050a660e0c00d801f00a61ea41008a2b0c52025451940918a22266a040c01b010207844c540818016001405b87ab00a61e0485789f480ff10840fe841c80a7014c040801f027601fa040c63f00a60b7c01d801f09c20a440408661008207ec1bc88570991020636388ae8077003c00f803b04fa01fe00a801b00fe0b8c10d8ef3143d01fe092863f05be027a01dc03b0276007a00cc01911e900ee007801b001602dc3d58781000a007c31f807f09be090c01f827d05be02046f58383204200ec10b806c8103413c5cc856f227e078454a407f803e09f4007863f002a26dc00d800b000a0b7c18d81af024a14942d981f117323b6a00dc01f0036002c0a0809880a709f400f403b849e06d200dc01f0016001405b87ab0f0227346f583830b66006c3d680250132025401d401b803e149400d8675084500ee30c80cd139100de2708a4e803f00dc00f800b016e1eac3c0800500ba149401d85b70306056416281eb139a137c075824b0122003c020901505221a2429d8383037500ee01b89b50a4a1a244d0801f0566002c05b87ab209e1bcc4d240378016001405b87ab0f0242bc2928688805318ac109401f803e13d40c189a1003e00a40058037001e0104258803b0612138402984f5030600144d389b90f0e033c103814e806f007c27a818300762692014c01f09ea060c01d89a5003e13d40c180151372002c05b801f09ea060c01b89a6803f00ec014830909be01fc292801f010101fe01d800b016e1eac04d80a103c601fc30c83390e321c7401289a50512269c4dc84cd21cd01fe01d830900fd028601d830900fe0266012809913a1026e01d8309001602dc3d48fd50f561c748278781000a42bc29a85f50536273403f89bd137e04c44e840298a4a00ec0058029016d00ee292803b013600944d684ed1371026e0058005016e1eac0ac8525004a030c04cc4ed1389024600280db018d023667186331f3d022671f84d11ce102161d288ec809301241fc8040803b007414b4083803a09ea03fc01d226d01ee00e813480f3007449d406d803a3f6a032c01d06e9018600e8616803327ac08d89bc801f1ba4717801900c2002c032805d001d019600c872d01f50186396802521de018451884e714a1018662e84ed190d014e00e8cb480531eac827808280470ac45d7401f803a33ca00cc029058202b41ca84e1083a108c03f80790032198428d82210201006607e84b9097a05ac80e90b307f6036406b8427087e405c036801908e2096c00f805318fa0b7a00cc47f16a2006200fc01d08020a8c238801f024208c407b805305be) (ReplayFast.packedGroup 6 0x2e642da8659010a08cc02e80370136009c41a8127007a00d437d8c50806f26dc81d807c801f0154024800f006e0102006c00d0049017630e861f1385013e27183d88083013c020805c809f39cc7e1804f1f6d00060008096810f00041c04005a0ce0012041c00102e102061c8800480eb00041aa4071800204f2037c00103e101b600081d480d74404002406980021f72030c4890009017e0008f8a80b30014000910480a34094002404d897e0012023c64d0009011631a8004808712f40024033800227ea017c0011319007e0008a0280230004502400f8c960012004c00500221634002801121fe34040048001035e1f6c76f400980020014004801f00220154007844f008600bc4db82d506aa40dc24784670eca1c4c27381c500660a3418285e304fe011417c82fb0622100c21c81930ac60e22022c001000a007c021802f001226dc008805506aa40dc247800f089e119c273803304fe1d9438981c505aa201488a83330012178c2208388806707ac1f78eec805f0014000801100aa0d54244402d8a5e029a004c01f00220154680802d133e0024000800513fa2ab447682d506aa440481b89b7157a123c0288cbc805b001400880431a023c5400f8d0d005a00bc24784bf136e287c62f8c59001207840538092805f00148338010805b000427a81af00021f7476f4027a1fe001200fc00504aa0046002805500223c5432586c88023004478380291ece38a2008c57300220dc467185e2802315cc7858081009a00cc7898e131e0d003e0028009001e287c0088991004e00044fd85b703c226ac039831513d5004600880270009006e0028573091200ea008c0051436003c50f800900aa00ac880899103c2006c01d84d511f6007c01e80110d8201ac045402b80020b5200dc0050cae05b487f803a801f0004007801d09ea26dc4fd89d90626006a013c043144100767fb80048037139c0348958801f000427a800f012e000427a89b713f60f84280400f800a18dc24788fb206e011a004c9c30002003c27a89b70012139c4fe400991e212a465e80090ef9005e00089fc802b00040d7400f939200140078637204a270c02288f10042261c01e8f67002300140088054802700044df40119d0a192c741400f80020b5402a40039a0230e2000c00500220154169800f0002097c5114001800a004400780431442004c00e8003050e00046a6400f800a004c680801d00060004008800f21fe26dc364848f004e1262001c00300270014021827d0d11000e002805505a6004402f8001001e43fc4db801d0d92123c76e89d88003000c00d800109ce00ba001c00504fa010c0008059000600bc32b8011001e43fc4db801700aa0b4c00e8c33171a2be429680128003001400d827d0086015400a82d31bda05d41ac8365001e1b241f5816b0022049400b801d00c200b401580011dd23bb47728eeb00063b5c0be825d06d2076200dc00504fa010c00a8175001e1b241f5816b21fe0044092801d00620c940008eed00363baa030c00504fa010c6808011001e43fc4db801700aa0b4c00e806d0cae018402f833b0026058a030c00504fa010c02a82d3003a027478d8292805f34040088a26802b0e0c0178014805b00b400e402f800a0154169826b06be1b24017864906b23184041844d0c2a0e6c17c8061000a004400790ff136e0154169801d0d92123c680827d00de0374388876308ce2a7417b88fd09ce00c2037c0050022003c87f89b7002e00740f081dd00e101b600e801105c609dc04e4061800a004400790ff136e0154169801d0c3e340413e9001025a016403a870d01b900560028011001e43fc02a8125002e1b243258061143e3404021827d002a0b8c273808680c3001402a8011001e43fc4db8125002e0b4c364864b003a3404021827d002a0cec0b1805f020e0bda007c00f0009000e002805503d6004409286c90c9600746c78eef000620d40588162802f005c0028055005e018200bc00500aa010c47682d3003a004400b8ab3158e02245434017802226dc042827d00da005c03740899b3e0092037c011010a09f403689b700dd005e476801d0022021404480ed002d01b60028011136e010c680801d1572425c03686570691016600e801100b101be002805505a600744768a8500de2af2044c0050cce17c42f7801d18c61b2200bc00500aa0b4c00e8011002e0a1c52a40878022286a03bc039016501c600e892116063624470406d94b216dc559406186be3d5a00ec0050096003e00886c90986137c148801d001e01b2025c0051a0243fc4054045800a261c01d8043139500d6002803b008620d2017c00500221b2432f8025005e12fc0928035080e107c1714035800a19b4364802f07e20682017cf67003b00140088125008600440258406802309f400286c900aa192c32482d3003a11d423784bd006a042c8a591110f4e00bc06a80c501ae004410287cb00c215ac0f681ac806b001436484bd00aa0b4c6238045006a405c1b0801101a101160028d01003a1b2425e80551dc2192c1698477188e01c40228bd307c501c600284bd1dc211dc0388371004a028c11d803b00860232038c0051dc2073c0f5868900e2240c01d8f831cb2016c7c24071807a08ec0a480711c39015663d8004803b00142c280050d9212f47b380050d9212f400e864900a9)) (q (ReplayFast.packedGroup 5 0x4006809f0102009c00f8005091e002401080070236003c009c02d0029001e00580070007002c000800d1a02009c00f800312fa008400e8c5e8007002c000800d01023404013801f000600644c18013003b02b44cf40198016026c008800d0c363404013801f0cb216cc38c872f003a349c00c401d80160034013801f000216cc6808005091e00740074003800200340408d0112e2000c634832701dd005e0058007800a123c003400d8136002c68080271f3d001e005804d000e026c00f8081000223f427382a50046003a003c00b000e139c00b400b81360032001c00b0005008e00580308043002c50f401f801626da00ec00b05c5006e0058c348033002c4b2401780162562009c00b189d00360058013002e28fc4db80a5001200440008a21003a20d4481812500da02a477180290019005e004913c8027002489e800b0102340400089b70026288c88785b3011e2642009c0810002004c4cd800b007226dc050848f0cb216cc1868cfc802b002c092806f1dc5004e00589b70076005415789368023002c0008033003e00bc0f08045014a011c040848f002600e400886a70049004e0058033004e005c4db8071071900360ce846d0db61d740554001930e000404d89ca8003012c01d801911e200f40058045014a23c402c80091a02004c7b389d1024a0034716830f0001006600584c301410006005800100e60062000c00b0002058a00ac03b00ed003e04985ef0be23642005cd01004a002c007807907c9003e01284f5009e0262006c18b00a9002e00580148013029400a809b0142011400580610a06384400486c7001e0244006818d20f20284281803f001f0284004800f00be0f8a007c04500c200243638e1100ce00340c6907900c20164146805f00f5002602a804500c202840058e11001e049404d805700b2008c004838300ca140c0428001106a00d40b1807f080202042f182c917310026004801b00c6014c712401b9c5a016c7874007809a010c50f400180aa006c0038001046601d404d8051005626440108999130e1a2401c830d070d00ae02a8233013607ac03a801b00a2001c0008125007a1a247b38e1c8037000409289b7002a026c015823301061a2400d402b846607ac3448ed6800f000409288ed11e2077400389b70136006e00a823303d633ec76b806d0b6e0d22003c055005601ac02a88fb11da23c4000807501360774150870f0ea2240c00d803910110006043808500ba02045cc86590b6a00dc47881dd000e26dc0188fe90e321cbc1a98001012a139c0344007800e026c41a4007804e00d45cc85b504660ea4288877f0e9e029400340378102) (q (ReplayFast.packedGroup 1 0x3430d8081004e007c0ce84e7003616cc63b40018016026c00780030cae0004006809f0102009c00f8005091e002400381450236004a007c09b0016) (ReplayFast.packedGroup 0 0x6005c005809b0002003c00880030cae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31719 : (runProg 6 (evenMask 217) (s31719,get4 s31719 0) p31719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h47 h64 h76 h78 h84 h88 h90 h102 h104 h107 h109 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u51 := (R u115 Z2613 115)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s31719 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4086 u14 14) u78 78) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u115 Z958 115),(R (R Z4984 u14 14) u78 78),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1871,(R Z5631 u109 109),Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z6650,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z180,Z4367,Z180,Z180⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5092 u84 84),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2188,Z5841,Z2188,Z2188⟩,⟨(R (R Z3258 u111 111) u128 128),Z6872,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4744 u14 14) u76 76) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1499,Z5276,Z1499,Z1499⟩,⟨(R Z2480 u64 64),Z6124,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3521,(R Z7133 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R Z4899 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5441,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2694 115),Z6374,(R u115 Z2694 115),(R u115 Z2694 115)⟩,⟨Z3776,(R Z7547 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4131 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,(R (R Z5015 u14 14) u78 78),Z1056,Z1056⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z5680 u109 109),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,Z4462,Z247,Z247⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5126 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2251,Z5970,Z2251,Z2251⟩,⟨Z3339,Z6897,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4778 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1579,(R Z5327 u90 90),Z1579,Z1579⟩,⟨(R u121 Z2550 121),Z6188,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3606,(R Z7192 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4921 u14 14) u78 78) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u102 Z1755 102),(R Z5482 u109 109),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2757,Z6424,Z2757,Z2757⟩,⟨Z3833,(R (R Z7743 u28 28) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4199,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1103 88),(R (R Z5038 u14 14) u78 78),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u71 Z2022 71),(R Z5766 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3092 u64 64),Z6772,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4614 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1381,(R (R Z5165 u84 84) u109 109),Z1381,Z1381⟩,⟨(R Z2289 u107 107),(R Z6012 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3388,(R Z6997 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4828 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1600,(R Z5375 u90 90),Z1600,Z1600⟩,⟨(R Z2608 u118 118),Z6260,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3645,Z7288,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,(R Z5523 u107 107),Z1820,Z1820⟩,⟨(R Z2849 u56 56),Z6492,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3876,(R Z7808 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4280 u90 90) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5067 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2149,(R Z5803 u107 107),Z2149,Z2149⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,Z5212,Z1447,Z1447⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6062 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3445,Z7078,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4864 u76 76),Z599,Z599⟩,⟨Z1644,(R Z5406 u90 90),Z1644,Z1644⟩,⟨(R u115 Z2657 115),Z6324,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3712,Z7461,Z3712,Z3712⟩⟩,⟨⟨Z879,(R (R Z4960 u14 14) u78 78),Z879,Z879⟩,⟨Z1844,Z5576,Z1844,Z1844⟩,⟨(R u120 (R u88 Z2911 88) 120),Z6580,(R u120 (R u88 Z2911 88) 120),(R u120 (R u88 Z2911 88) 120)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4092 u14 14) u78 78) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z974,(R (R Z4990 u14 14) u78 78),Z974,Z974⟩,⟨(R Z1895 u38 38),Z5652,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4391 u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1242 57),(R Z5098 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2206 47),Z5859,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4750 u14 14) u76 76) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5286 u109 109),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6144,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3563,Z7152,Z3563,Z3563⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R Z1735 u38 38),Z5448,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2703 120),(R Z6384 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3799,(R Z7590 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4154 u84 84) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R (R (R (R Z5021 u14 14) u78 78) u107 107) u109 109),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z5691,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),(R Z6743 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u102 Z286 102),Z4506,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1359,(R Z5136 u84 84),Z1359,Z1359⟩,⟨Z2255,Z5980,Z2255,Z2255⟩,⟨Z3353,(R Z6912 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1583,(R Z5336 u90 90),Z1583,Z1583⟩,⟨Z2567,Z6202,Z2567,Z2567⟩,⟨Z3612,Z7200,Z3612,Z3612⟩⟩,⟨⟨Z804,(R (R Z4925 u14 14) u78 78),Z804,Z804⟩,⟨Z1762,Z5495,Z1762,Z1762⟩,⟨(R Z2766 u118 118),Z6444,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3858,(R Z7752 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4224 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5045 u14 14) u78 78),Z1108,Z1108⟩,⟨(R (R Z2054 u38 38) u56 56),Z5775,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3107,Z6786,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),(R Z4627 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,(R Z5176 u84 84),Z1389,Z1389⟩,⟨(R (R Z2293 u76 76) u107 107),Z6024,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3422,(R Z7043 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4836 u76 76),Z548,Z548⟩,⟨Z1604,(R Z5381 u90 90),Z1604,Z1604⟩,⟨(R u115 Z2642 115),(R Z6276 u104 104),(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3656,(R Z7358 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5543 u109 109),Z1824,Z1824⟩,⟨(R u120 Z2853 120),(R Z6544 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3880,(R Z7835 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5073 u84 84) u90 90),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2160,(R Z5813 u107 107),Z2160,Z2160⟩,⟨(R u62 Z3191 62),(R Z6846 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4691,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1471 u30 30),Z5221,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u47 Z2409 47),Z6080,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3469,Z7086,Z3469,Z3469⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4869 u76 76) u107 107),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1663 1),Z5419,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2661 115),Z6336,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3733,Z7472,Z3733,Z3733⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4967 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1852,(R Z5589 u107 107),Z1852,Z1852⟩,⟨(R u57 Z2940 57),Z6596,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4098 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z4995 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u102 Z1903 102),Z5668,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2961 121),(R Z6684 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4396,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5106 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z5930,Z2243,Z2243⟩,⟨Z3321,Z6888,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4755 u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1559,Z5301,Z1559,Z1559⟩,⟨(R u57 Z2512 57),Z6162,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7157,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1744 102),Z5469,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2723,Z6396,Z2723,Z2723⟩,⟨Z3805,(R Z7607 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4162 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R (R (R Z5027 u14 14) u78 78) u107 107),Z1075,Z1075⟩,⟨(R u7 Z1990 7),(R Z5754 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z6749,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4567,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1369,(R Z5150 u84 84),Z1369,Z1369⟩,⟨Z2259,(R Z5992 u28 28),Z2259,Z2259⟩,⟨Z3372,Z6926,Z3372,Z3372⟩⟩,⟨⟨Z503,(R Z4803 u76 76),Z503,Z503⟩,⟨Z1589,(R (R Z5354 u90 90) u107 107),Z1589,Z1589⟩,⟨Z2576,(R Z6216 u104 104),Z2576,Z2576⟩,⟨Z3616,(R Z7222 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4930 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1790 u51 51),Z5508,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2771,Z6460,Z2771,Z2771⟩,⟨Z3862,(R (R Z7761 u28 28) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4254 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R (R Z5056 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R (R Z5789 u107 107) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),(R Z6796 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4644 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1393,(R Z5189 u84 84),Z1393,Z1393⟩,⟨(R u47 Z2310 47),Z6032,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3428,Z7049,Z3428,Z3428⟩⟩,⟨⟨Z555,(R Z4843 u76 76),Z555,Z555⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5390 u90 90) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u115 Z2646 115),Z6294,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3670,Z7402,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z5553 u107 107),Z1828,Z1828⟩,⟨(R u120 (R u115 Z2857 115) 120),(R Z6554 u28 28),(R u120 (R u115 Z2857 115) 120),(R u120 (R u115 Z2857 115) 120)⟩,Z3935⟩⟩,⟨⟨⟨Z141,Z4314,Z141,Z141⟩,⟨(R u71 Z1172 71),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R Z5821 u109 109),Z2166,Z2166⟩,⟨(R u126 Z3205 126),Z6857,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1481,Z5234,Z1481,Z1481⟩,⟨(R u47 Z2425 47),Z6100,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3500,Z7094,Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4875 u76 76) u107 107),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),Z5425,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2665 115),Z6352,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3754,(R Z7522 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4972 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1859,Z5616,Z1859,Z1859⟩,⟨(R u57 Z2944 57),Z6622,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4115 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R (R Z5001 u14 14) u78 78),Z1046,Z1046⟩,⟨(R u102 Z1959 102),(R Z5673 u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6731,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4420,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1296,(R Z5115 u84 84),Z1296,Z1296⟩,⟨Z2247,Z5960,Z2247,Z2247⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩,⟨⟨Z454,(R (R Z4768 u76 76) u90 90),Z454,Z454⟩,⟨Z1569,(R (R Z5319 u90 90) u109 109),Z1569,Z1569⟩,⟨(R u121 Z2542 121),Z6175,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z7168,Z3579,Z3579⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4915 u14 14) u78 78) u84 84),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u102 Z1751 102),(R Z5477 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2741,(R Z6410 u28 28),Z2741,Z2741⟩,⟨Z3823,(R Z7734 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4187 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z5032 u14 14) u78 78) u109 109),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1996 7),(R Z5760 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u115 Z3055 115) 121),(R Z6759 u104 104),(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4590 u107 107) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1375,(R Z5156 u84 84),Z1375,Z1375⟩,⟨Z2279,Z6002,Z2279,Z2279⟩,⟨Z3382,Z6953,Z3382,Z3382⟩⟩,⟨⟨Z519,(R Z4811 u76 76),Z519,Z519⟩,⟨Z1594,(R Z5361 u90 90),Z1594,Z1594⟩,⟨Z2585,Z6240,Z2585,Z2585⟩,⟨Z3632,(R Z7267 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4936 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u115 Z1803 115),Z5515,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2825,Z6472,Z2825,Z2825⟩,⟨Z3868,Z7799,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4266 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z5063 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5796 u107 107),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6804,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4650,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5201 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2354 62),Z6046,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,Z7069,Z3437,Z3437⟩⟩,⟨⟨Z564,(R (R Z4859 u76 76) u107 107),Z564,Z564⟩,⟨(R u88 Z1637 88),(R Z5397 u90 90),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u115 Z2651 115),(R Z6310 u28 28),(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3696,(R Z7446 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z866,(R (R Z4956 u14 14) u78 78),Z866,Z866⟩,⟨Z1833,(R Z5560 u109 109),Z1833,Z1833⟩,⟨(R u115 Z2862 115),(R Z6566 u28 28),(R u115 Z2862 115),(R u115 Z2862 115)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4338 u109 109),Z162,Z162⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R Z5087 u84 84) u90 90),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2183,(R Z5827 u109 109),Z2183,Z2183⟩,⟨Z3211,(R Z6864 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4739 u14 14) u76 76) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1495,(R Z5268 u107 107),Z1495,Z1495⟩,⟨(R u47 Z2459 47),Z6114,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3506,Z7112,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R Z4883 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5435 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2682,Z6366,Z2682,Z2682⟩,⟨Z3762,(R Z7529 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R Z940 u51 51),(R (R Z4979 u14 14) u78 78),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R Z1866 u104 104),(R Z5625 u109 109),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2948 57),(R Z6636 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4071 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4087 u14 14) u78 78) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u115 Z961 115),(R (R Z4985 u14 14) u78 78),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1888,Z5637,Z1888,Z1888⟩,⟨(R u121 Z2954 121),Z6652,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4374,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5094 u84 84) u109 109),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u47 Z2194 47),Z5842,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z3259 u128 128),(R Z6874 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),(R Z5279 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2493,(R Z6130 u28 28),Z2493,Z2493⟩,⟨Z3525,Z7143,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),(R Z4900 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z5444,Z1712,Z1712⟩,⟨(R u115 Z2695 115),Z6376,(R u115 Z2695 115),(R u115 Z2695 115)⟩,⟨Z3778,Z7550,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4135 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1058,(R (R Z5017 u14 14) u78 78),Z1058,Z1058⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5683 u109 109),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6740,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4478 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1341,(R Z5128 u84 84),Z1341,Z1341⟩,⟨Z2252,Z5972,Z2252,Z2252⟩,⟨Z3341,Z6899,Z3341,Z3341⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4782 u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1580,(R Z5328 u90 90),Z1580,Z1580⟩,⟨(R u121 Z2551 121),(R Z6194 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,Z7195,Z3609,Z3609⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4922 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u102 Z1756 102),(R Z5484 u109 109),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2758,Z6428,Z2758,Z2758⟩,⟨Z3835,(R Z7746 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4215,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1104 88),(R (R Z5040 u14 14) u78 78),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5768,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6774 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4618 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1384,(R (R Z5170 u84 84) u109 109),Z1384,Z1384⟩,⟨(R (R Z2290 u76 76) u107 107),Z6014,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3390,(R Z7017 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4829 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1601,(R Z5376 u90 90),Z1601,Z1601⟩,⟨(R Z2611 u118 118),Z6264,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3647,Z7314,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z5524 u109 109),Z1821,Z1821⟩,⟨(R (R Z2850 u51 51) u56 56),(R Z6534 u28 28),(R (R Z2850 u51 51) u56 56),(R (R Z2850 u51 51) u56 56)⟩,⟨Z3877,(R Z7810 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4283 u90 90) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5069 u84 84),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2151,(R Z5805 u107 107),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4670,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,(R Z5214 u109 109),Z1461,Z1461⟩,⟨(R u47 Z2402 47),Z6068,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3446,Z7080,Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z4866 u76 76),Z615,Z615⟩,⟨(R u88 Z1646 88),(R Z5407 u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u115 Z2658 115),Z6328,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3713,(R Z7463 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z882,(R (R Z4962 u14 14) u78 78),Z882,Z882⟩,⟨Z1846,Z5583,Z1846,Z1846⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6584 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4094 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,(R (R Z4992 u14 14) u78 78),Z980,Z980⟩,⟨Z1897,(R Z5663 u107 107),Z1897,Z1897⟩,⟨(R u121 Z2958 121),(R Z6674 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4392 u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5101 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2207 47),Z5871,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3318,Z6885,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4751 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R Z5291 u109 109),Z1553,Z1553⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6148,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3564,(R Z7153 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u102 Z1739 102),Z5453,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u120 Z2704 120),Z6386,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3800,(R (R Z7592 u28 28) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4155 u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,(R (R (R Z5022 u14 14) u78 78) u107 107),Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z5696,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6744,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z289 102),Z4511,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1363 u28 28),(R Z5137 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z5982,Z2256,Z2256⟩,⟨Z3355,Z6918,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4792 u76 76) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1585,(R Z5346 u90 90),Z1585,Z1585⟩,⟨Z2570,Z6204,Z2570,Z2570⟩,⟨Z3613,(R Z7210 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4927 u14 14) u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R Z2767 u118 118),Z6448,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3859,(R (R Z7754 u28 28) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4230,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1113 88),(R (R Z5046 u14 14) u78 78),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R Z2055 u56 56),Z5777,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3117,(R Z6788 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z324 71),(R Z4633 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,(R Z5177 u84 84),Z1390,Z1390⟩,⟨(R Z2294 u76 76),Z6026,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3424,Z7045,Z3424,Z3424⟩⟩,⟨⟨Z550,(R Z4839 u76 76),Z550,Z550⟩,⟨Z1605,(R (R Z5383 u90 90) u107 107),Z1605,Z1605⟩,⟨(R u115 Z2643 115),Z6280,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3661,(R Z7372 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z5550,Z1825,Z1825⟩,⟨(R u120 Z2854 120),(R Z6548 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R Z5816 u107 107),Z2161,Z2161⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6849,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4719,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1472 u30 30),Z5223,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 Z2411 47),(R Z6082 u104 104),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3470,Z7088,Z3470,Z3470⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4870 u76 76) u107 107),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u1 Z1668 1),(R Z5422 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u115 Z2662 115),Z6342,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3735,(R Z7481 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4969 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1853,Z5592,Z1853,Z1853⟩,⟨(R u57 Z2941 57),Z6600,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4054 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4099 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R (R Z4996 u14 14) u78 78),Z1032,Z1032⟩,⟨(R Z1923 u109 109),Z5670,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2962 121),(R Z6688 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4399,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5107 u84 84) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2244,Z5939,Z2244,Z2244⟩,⟨Z3322,Z6889,Z3322,Z3322⟩⟩,⟨⟨Z440,(R (R Z4758 u76 76) u84 84),Z440,Z440⟩,⟨Z1560,Z5302,Z1560,Z1560⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6164,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3570,(R Z7163 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5471,Z1746,Z1746⟩,⟨Z2732,Z6398,Z2732,Z2732⟩,⟨Z3806,(R (R Z7647 u28 28) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4163 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R (R Z5028 u14 14) u78 78) u107 107),Z1076,Z1076⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z5755 u107 107),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u121 Z3045 121),(R Z6754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4575,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1370,(R Z5151 u84 84),Z1370,Z1370⟩,⟨Z2260,Z5994,Z2260,Z2260⟩,⟨Z3373,Z6939,Z3373,Z3373⟩⟩,⟨⟨Z514,(R (R Z4804 u76 76) u107 107),Z514,Z514⟩,⟨Z1590,(R (R Z5355 u90 90) u109 109),Z1590,Z1590⟩,⟨Z2581,Z6228,Z2581,Z2581⟩,⟨Z3618,(R Z7250 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4931 u14 14) u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1791 u51 51),(R Z5512 u107 107),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u62 Z2777 62),Z6464,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,(R Z7764 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4255 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),(R (R Z5057 u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z5792 u107 107) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u128 128),Z6798,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4646 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1427,(R Z5193 u90 90),Z1427,Z1427⟩,⟨Z2320,Z6036,Z2320,Z2320⟩,⟨Z3430,Z7051,Z3430,Z3430⟩⟩,⟨⟨Z557,(R Z4845 u76 76),Z557,Z557⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5391 u90 90) u109 109),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u115 Z2647 115),Z6296,(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3689,Z7404,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4952 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z5555 u107 107),Z1829,Z1829⟩,⟨(R u120 (R u115 Z2858 115) 120),(R Z6556 u28 28),(R u120 (R u115 Z2858 115) 120),(R u120 (R u115 Z2858 115) 120)⟩,(R (R (R Z3974 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨Z158,Z4315,Z158,Z158⟩,⟨(R u71 Z1174 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z5822 u109 109),Z2171,Z2171⟩,⟨(R u126 Z3206 126),(R Z6858 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R (R Z4736 u14 14) u76 76) u78 78),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1484,Z5248,Z1484,Z1484⟩,⟨(R u47 Z2427 47),Z6104,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3501,Z7100,Z3501,Z3501⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4876 u76 76) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1692 65),Z5427,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6356,Z2666,Z2666⟩,⟨Z3756,(R Z7524 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z917,(R (R Z4973 u14 14) u78 78),Z917,Z917⟩,⟨Z1860,(R Z5619 u107 107),Z1860,Z1860⟩,⟨(R u57 Z2945 57),Z6628,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4063 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4118 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R (R (R Z5012 u14 14) u78 78) u107 107),Z1049,Z1049⟩,⟨(R u102 Z1968 102),(R Z5674 u107 107),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6733,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4422,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5118 u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2248,Z5962,Z2248,Z2248⟩,⟨Z3331,Z6894,Z3331,Z3331⟩⟩,⟨⟨Z456,(R Z4774 u76 76),Z456,Z456⟩,⟨Z1574,(R Z5321 u90 90),Z1574,Z1574⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6176,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3589,(R Z7183 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z758,(R (R (R Z4917 u14 14) u78 78) u84 84),Z758,Z758⟩,⟨Z1752,(R Z5479 u107 107),Z1752,Z1752⟩,⟨Z2743,(R Z6412 u28 28),Z2743,Z2743⟩,⟨Z3824,(R Z7737 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4190 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5034 u14 14) u78 78) u109 109),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z5761 u109 109),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u121 Z3057 121),Z6760,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4594 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1376,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1376,Z1376⟩,⟨Z2280,Z6004,Z2280,Z2280⟩,⟨Z3384,Z6958,Z3384,Z3384⟩⟩,⟨⟨Z531,(R (R Z4818 u76 76) u109 109),Z531,Z531⟩,⟨Z1595,(R Z5362 u90 90),Z1595,Z1595⟩,⟨Z2586,Z6244,Z2586,Z2586⟩,⟨Z3633,(R Z7278 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),Z5519,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2840,(R Z6474 u104 104),Z2840,Z2840⟩,⟨Z3873,Z7801,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4274 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z5798 u107 107),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4651,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5202 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z6048,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3439,(R Z7072 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4860 u76 76) u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1638,(R Z5399 u90 90),Z1638,Z1638⟩,⟨(R u115 Z2652 115),(R Z6312 u28 28),(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3707,(R Z7449 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z873,(R (R (R Z4957 u14 14) u78 78) u107 107),Z873,Z873⟩,⟨Z1834,(R Z5562 u109 109),Z1834,Z1834⟩,⟨Z2865,(R Z6568 u28 28),Z2865,Z2865⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z163,Z4342,Z163,Z163⟩,⟨(R u88 Z1222 88),(R Z5088 u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2185,(R Z5833 u109 109),Z2185,Z2185⟩,⟨(R u47 Z3231 47),Z6865,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1496,Z5271,Z1496,Z1496⟩,⟨(R u47 Z2461 47),Z6115,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3509,(R Z7129 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z710 7),(R Z4885 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5436,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2686,Z6367,Z2686,Z2686⟩,⟨Z3763,(R Z7534 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z941 u51 51),(R (R Z4981 u14 14) u78 78),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R Z1867 u104 104),(R Z5626 u109 109),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2949 121),Z6638,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4074 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4088 u14 14) u78 78) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R Z4987 u14 14) u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),Z5642,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2955 121),(R Z6656 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z189 u76 76),Z4383,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1235,(R Z5095 u84 84),Z1235,Z1235⟩,⟨(R u47 Z2196 47),Z5848,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z6876 u104 104),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4747 u14 14) u76 76) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R Z5283 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6132 u28 28),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3528,Z7145,Z3528,Z3528⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1726,(R Z5445 u107 107),Z1726,Z1726⟩,⟨(R u120 (R u115 Z2697 115) 120),Z6380,(R u120 (R u115 Z2697 115) 120),(R u120 (R u115 Z2697 115) 120)⟩,⟨Z3780,(R Z7559 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4138 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R (R Z5019 u14 14) u78 78),Z1064,Z1064⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5686 u109 109),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6741,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4482 u109 109),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1352,(R (R Z5129 u84 84) u107 107),Z1352,Z1352⟩,⟨Z2253,Z5974,Z2253,Z2253⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4787 u76 76) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1581,(R (R Z5332 u90 90) u109 109),Z1581,Z1581⟩,⟨Z2560,(R Z6196 u28 28),Z2560,Z2560⟩,⟨Z3610,(R Z7197 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z783,(R (R Z4923 u14 14) u78 78),Z783,Z783⟩,⟨(R u102 Z1757 102),(R Z5487 u109 109),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2761,(R Z6432 u104 104),Z2761,Z2761⟩,⟨Z3837,(R (R Z7749 u28 28) u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4219 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1105 88),(R (R Z5041 u14 14) u78 78),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2052 u38 38),Z5772,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6777,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4619 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1386,(R (R Z5171 u84 84) u109 109),Z1386,Z1386⟩,⟨(R (R Z2291 u76 76) u107 107),Z6016,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3415,Z7023,Z3415,Z3415⟩⟩,⟨⟨(R Z545 u107 107),(R Z4832 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1602,(R Z5378 u90 90),Z1602,Z1602⟩,⟨(R Z2612 u118 118),Z6268,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3649,Z7337,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5528,Z1822,Z1822⟩,⟨(R Z2851 u51 51),(R Z6536 u28 28),(R Z2851 u51 51),(R Z2851 u51 51)⟩,⟨Z3878,(R Z7823 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5071 u84 84),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2157,(R Z5806 u107 107),Z2157,Z2157⟩,⟨(R u62 Z3181 62),(R (R Z6843 u28 28) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4671,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1469 u30 30),Z5216,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 Z2404 47),Z6074,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3447,Z7082,Z3447,Z3447⟩⟩,⟨⟨Z618,(R Z4867 u76 76),Z618,Z618⟩,⟨(R u88 Z1649 88),(R Z5413 u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u115 Z2659 115),(R Z6330 u104 104),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3715,(R Z7469 u104 104),Z3715,Z3715⟩⟩,⟨⟨Z897,(R (R Z4965 u14 14) u78 78),Z897,Z897⟩,⟨Z1847,Z5586,Z1847,Z1847⟩,⟨(R u57 Z2938 57),Z6588,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4095 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z986,(R (R (R Z4993 u14 14) u78 78) u107 107),Z986,Z986⟩,⟨(R u102 Z1898 102),Z5665,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2959 121),(R Z6676 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4393,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),(R Z5102 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,Z5890,Z2213,Z2213⟩,⟨Z3319,Z6886,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,Z5292,Z1554,Z1554⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6151 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3566,Z7154,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,(R Z5464 u107 107),Z1740,Z1740⟩,⟨(R u120 Z2709 120),Z6394,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3801,(R Z7593 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4159 u84 84) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1073,(R (R (R Z5023 u14 14) u78 78) u107 107),Z1073,Z1073⟩,⟨(R u47 (R u7 Z1986 7) 47),Z5697,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u57 Z3022 57),Z6746,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4554 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1364 u28 28),(R (R Z5148 u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2257,Z5984,Z2257,Z2257⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R Z4793 u76 76) u90 90),Z493,Z493⟩,⟨Z1586,(R Z5348 u90 90),Z1586,Z1586⟩,⟨Z2572,Z6208,Z2572,Z2572⟩,⟨Z3614,Z7214,Z3614,Z3614⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R (R Z4928 u14 14) u78 78) u107 107),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1787,Z5504,Z1787,Z1787⟩,⟨(R Z2769 u118 118),(R Z6454 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3860,(R Z7755 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4231,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1114 88),(R (R Z5052 u14 14) u78 78),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2083,Z5778,Z2083,Z2083⟩,⟨(R Z3118 u128 128),Z6789,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4635 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,(R Z5181 u84 84),Z1391,Z1391⟩,⟨(R u47 Z2299 47),Z6028,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3425,Z7046,Z3425,Z3425⟩⟩,⟨⟨Z551,(R (R Z4840 u76 76) u107 107),Z551,Z551⟩,⟨Z1606,(R (R Z5386 u90 90) u107 107),Z1606,Z1606⟩,⟨(R u115 Z2644 115),Z6288,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3663,Z7375,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R (R Z5551 u107 107) u109 109),Z1826,Z1826⟩,⟨(R u120 Z2855 120),(R (R Z6550 u28 28) u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2162,(R Z5817 u109 109),Z2162,Z2162⟩,⟨(R u126 Z3198 126),Z6854,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1475,(R Z5227 u109 109),Z1475,Z1475⟩,⟨(R u47 Z2413 47),(R Z6084 u104 104),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3471,(R Z7090 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z625,(R (R Z4872 u76 76) u107 107),Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z5423 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2663 115),Z6344,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3737,(R Z7491 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4970 u14 14) u78 78) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1854,(R Z5608 u107 107),Z1854,Z1854⟩,⟨(R u57 Z2942 57),Z6608,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4107 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1038,(R (R Z4998 u14 14) u78 78),Z1038,Z1038⟩,⟨(R u102 Z1955 102),Z5671,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2963 121),Z6696,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4407,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5111 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z5954,Z2245,Z2245⟩,⟨Z3323,(R Z6891 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z443,(R (R (R Z4759 u76 76) u84 84) u107 107),Z443,Z443⟩,⟨Z1566,(R Z5315 u90 90),Z1566,Z1566⟩,⟨(R u121 Z2538 121),Z6168,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R Z7165 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1749 102),Z5472,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2735,Z6400,Z2735,Z2735⟩,⟨Z3818,(R Z7648 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4166 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R (R Z5029 u14 14) u78 78) u109 109),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z5757 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6756,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4582,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1372,(R Z5153 u84 84),Z1372,Z1372⟩,⟨Z2261,Z5996,Z2261,Z2261⟩,⟨Z3375,Z6947,Z3375,Z3375⟩⟩,⟨⟨Z515,(R Z4807 u76 76),Z515,Z515⟩,⟨Z1591,(R Z5356 u90 90),Z1591,Z1591⟩,⟨Z2582,Z6232,Z2582,Z2582⟩,⟨Z3619,(R (R Z7252 u28 28) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4933 u14 14) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u115 Z1794 115),(R Z5513 u109 109),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R u62 Z2781 62),Z6466,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3864,(R Z7765 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4259 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R Z5058 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R Z5794 u107 107) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3124,Z6799,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z330 71),(R Z4647 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5194 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2348,Z6040,Z2348,Z2348⟩,⟨Z3433,Z7062,Z3433,Z3433⟩⟩,⟨⟨Z559,(R Z4847 u76 76),Z559,Z559⟩,⟨Z1633,(R (R Z5393 u90 90) u109 109),Z1633,Z1633⟩,⟨(R u115 Z2648 115),Z6300,(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3691,Z7410,Z3691,Z3691⟩⟩,⟨⟨Z859,(R (R Z4953 u14 14) u78 78),Z859,Z859⟩,⟨Z1830,(R Z5558 u107 107),Z1830,Z1830⟩,⟨(R u120 Z2859 120),(R Z6562 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z3975 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨Z160,Z4322,Z160,Z160⟩,⟨(R u71 Z1175 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,(R Z5824 u109 109),Z2173,Z2173⟩,⟨(R u126 Z3209 126),Z6859,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R (R Z4737 u14 14) u76 76) u78 78),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1487,(R Z5249 u107 107),Z1487,Z1487⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3503,(R Z7102 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4879 u76 76) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1694 65),Z5429,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R Z6362 u28 28),Z2680,Z2680⟩,⟨Z3757,(R (R Z7526 u28 28) u104 104),Z3757,Z3757⟩⟩,⟨⟨Z922,(R (R Z4975 u14 14) u78 78),Z922,Z922⟩,⟨Z1864,(R Z5621 u107 107),Z1864,Z1864⟩,⟨(R u57 Z2946 57),Z6632,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4123 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1051,(R (R (R Z5013 u14 14) u78 78) u109 109),Z1051,Z1051⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5678 u107 107),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6734,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4438 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5119 u84 84) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2249,Z5964,Z2249,Z2249⟩,⟨Z3333,Z6895,Z3333,Z3333⟩⟩,⟨⟨Z460,(R (R Z4775 u76 76) u107 107),Z460,Z460⟩,⟨Z1577,(R Z5323 u90 90),Z1577,Z1577⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6180,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3591,Z7188,Z3591,Z3591⟩⟩,⟨⟨Z777,(R (R (R Z4919 u14 14) u78 78) u84 84),Z777,Z777⟩,⟨Z1753,(R Z5480 u107 107),Z1753,Z1753⟩,⟨Z2744,Z6416,Z2744,Z2744⟩,⟨Z3825,(R Z7739 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4191 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5035 u14 14) u78 78) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),(R Z5762 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6762,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4595 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1377,(R (R Z5158 u84 84) u107 107),Z1377,Z1377⟩,⟨Z2282,Z6008,Z2282,Z2282⟩,⟨Z3385,(R Z6972 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z540 u76 76),(R Z4822 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1597,(R (R Z5373 u90 90) u107 107),Z1597,Z1597⟩,⟨Z2602,Z6248,Z2602,Z2602⟩,⟨Z3642,(R Z7283 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5520,Z1818,Z1818⟩,⟨(R (R Z2847 u51 51) u56 56),(R Z6476 u104 104),(R (R Z2847 u51 51) u56 56),(R (R Z2847 u51 51) u56 56)⟩,⟨Z3874,(R Z7803 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4275 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R (R Z5065 u84 84) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,(R Z5800 u107 107),Z2140,Z2140⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6811,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z334,Z4658,Z334,Z334⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5206 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2386 126),Z6052,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7075,Z3441,Z3441⟩⟩,⟨⟨(R Z571 u28 28),(R Z4861 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u88 Z1640 88),(R Z5401 u90 90),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u115 Z2655 115),Z6316,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3708,(R Z7451 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z875,(R (R (R Z4958 u14 14) u78 78) u109 109),Z875,Z875⟩,⟨Z1836,(R Z5565 u109 109),Z1836,Z1836⟩,⟨Z2866,Z6572,Z2866,Z2866⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨Z164,Z4347,Z164,Z164⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5089 u84 84),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2186,(R Z5834 u109 109),Z2186,Z2186⟩,⟨(R Z3233 u64 64),Z6867,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1497,Z5273,Z1497,Z1497⟩,⟨(R u47 Z2463 47),Z6116,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3512,(R Z7130 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z713 7),(R Z4888 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5437,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2689 u51 51) u56 56),Z6368,(R (R Z2689 u51 51) u56 56),(R (R Z2689 u51 51) u56 56)⟩,⟨Z3764,Z7539,Z3764,Z3764⟩⟩,⟨⟨(R Z942 u51 51),(R (R (R Z4982 u14 14) u78 78) u107 107),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R Z1869 u104 104),(R Z5628 u109 109),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2950 121),Z6646,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4082 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4091 u14 14) u78 78) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,(R (R Z4989 u14 14) u78 78),Z973,Z973⟩,⟨(R Z1894 u38 38),Z5649,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2956 121),Z6668,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4387 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1239 57),(R Z5096 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2200 47),Z5852,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6879,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4749 u14 14) u76 76) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R Z5285 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6136,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3531,(R Z7147 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u38 38),(R Z5446 u109 109),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u115 Z2698 115) 120),(R Z6382 u104 104),(R u120 (R u115 Z2698 115) 120),(R u120 (R u115 Z2698 115) 120)⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4151 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1067,(R (R Z5020 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1977,Z5687,Z1977,Z1977⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨(R Z270 u38 38),Z4486,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1358,(R Z5132 u84 84),Z1358,Z1358⟩,⟨Z2254,Z5976,Z2254,Z2254⟩,⟨Z3352,Z6902,Z3352,Z3352⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4789 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1582,(R Z5333 u90 90),Z1582,Z1582⟩,⟨Z2566,Z6200,Z2566,Z2566⟩,⟨Z3611,Z7198,Z3611,Z3611⟩⟩,⟨⟨Z794,(R (R Z4924 u14 14) u78 78),Z794,Z794⟩,⟨Z1758,Z5493,Z1758,Z1758⟩,⟨Z2764,Z6442,Z2764,Z2764⟩,⟨Z3854,(R Z7750 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4223 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R (R Z5043 u14 14) u78 78),Z1107,Z1107⟩,⟨(R (R Z2053 u38 38) u56 56),Z5773,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6783 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4624 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,(R Z5172 u84 84),Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u107 107),Z6022,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3417,Z7040,Z3417,Z3417⟩⟩,⟨⟨Z547,(R Z4834 u76 76),Z547,Z547⟩,⟨Z1603,(R Z5380 u90 90),Z1603,Z1603⟩,⟨(R u115 Z2640 115),Z6272,(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3651,(R Z7355 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z5542 u107 107),Z1823,Z1823⟩,⟨(R u120 (R u115 Z2852 115) 120),(R Z6542 u28 28),(R u120 (R u115 Z2852 115) 120),(R u120 (R u115 Z2852 115) 120)⟩,⟨Z3879,(R Z7825 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4290 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5072 u84 84),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2159,(R Z5812 u107 107),Z2159,Z2159⟩,⟨(R u62 Z3182 62),(R Z6844 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4679,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u30 30),Z5218,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 Z2407 47),Z6076,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3449,(R Z7085 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1659,(R Z5414 u90 90),Z1659,Z1659⟩,⟨(R u115 Z2660 115),(R Z6332 u104 104),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3716,Z7470,Z3716,Z3716⟩⟩,⟨⟨Z909,(R (R Z4966 u14 14) u78 78),Z909,Z909⟩,⟨Z1848,Z5588,Z1848,Z1848⟩,⟨(R u57 Z2939 57),Z6594,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4096 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R (R Z4994 u14 14) u78 78) u109 109),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u102 Z1900 102),Z5666,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2960 121),(R Z6682 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z194,Z4394,Z194,Z194⟩,⟨(R u121 Z1276 121),(R Z5105 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z5918,Z2242,Z2242⟩,⟨Z3320,Z6887,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4754 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,Z5296,Z1557,Z1557⟩,⟨Z2507,(R Z6152 u104 104),Z2507,Z2507⟩,⟨Z3568,Z7156,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1743 102),Z5467,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2719,Z6395,Z2719,Z2719⟩,⟨Z3803,(R Z7595 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4160 u84 84) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,(R (R (R Z5025 u14 14) u78 78) u107 107),Z1074,Z1074⟩,⟨(R u7 Z1987 7),(R (R Z5753 u107 107) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6747,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4562,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1365 u28 28),(R (R Z5149 u84 84) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2258,(R Z5990 u28 28),Z2258,Z2258⟩,⟨Z3359,(R Z6922 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z499,(R (R Z4795 u76 76) u90 90),Z499,Z499⟩,⟨Z1588,(R Z5353 u90 90),Z1588,Z1588⟩,⟨Z2573,Z6212,Z2573,Z2573⟩,⟨Z3615,(R Z7217 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R (R Z4929 u14 14) u78 78) u109 109),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R Z1788 u51 51),Z5505,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R Z2770 u118 118),(R Z6456 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3861,(R (R Z7759 u28 28) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1116 88),(R (R Z5053 u14 14) u78 78),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u57 Z2086 57),Z5785,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u128 128),Z6791,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4636 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1392,(R Z5182 u84 84),Z1392,Z1392⟩,⟨(R u47 Z2308 47),Z6030,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3427,(R Z7048 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z553,(R Z4842 u76 76),Z553,Z553⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5388 u90 90) u107 107),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u115 Z2645 115),Z6292,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3666,(R Z7390 u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z5552 u107 107),Z1827,Z1827⟩,⟨(R u120 (R u115 Z2856 115) 120),(R (R Z6552 u28 28) u104 104),(R u120 (R u115 Z2856 115) 120),(R u120 (R u115 Z2856 115) 120)⟩,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4312 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R Z5819 u109 109),Z2164,Z2164⟩,⟨(R u126 Z3199 126),Z6856,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z4734 u14 14) u76 76) u78 78),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1476,Z5229,Z1476,Z1476⟩,⟨(R u47 Z2418 47),Z6094,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3498,Z7093,Z3498,Z3498⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4874 u76 76) u107 107),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u1 Z1675 1),Z5424,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u115 Z2664 115),Z6348,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3739,Z7506,Z3739,Z3739⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4971 u14 14) u78 78) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1858,Z5615,Z1858,Z1858⟩,⟨(R u57 Z2943 57),(R Z6612 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4114 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z5000 u14 14) u78 78),Z1044,Z1044⟩,⟨(R u102 Z1957 102),(R (R Z5672 u107 107) u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2964 121),Z6713,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4419,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1282 u90 90),(R Z5114 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2246,Z5956,Z2246,Z2246⟩,⟨Z3324,Z6892,Z3324,Z3324⟩⟩,⟨⟨Z450,(R (R Z4762 u76 76) u84 84),Z450,Z450⟩,⟨Z1568,(R (R Z5318 u90 90) u107 107),Z1568,Z1568⟩,⟨(R u121 Z2541 121),Z6172,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z7166 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1750 102),(R Z5474 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2740,Z6404,Z2740,Z2740⟩,⟨Z3821,Z7676,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z35,(R Z4176 u84 84),Z35,Z35⟩,⟨Z1095,(R (R (R Z5030 u14 14) u78 78) u109 109),Z1095,Z1095⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z5759 u107 107),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u121 Z3048 121),Z6757,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4587,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1373,(R Z5155 u84 84),Z1373,Z1373⟩,⟨Z2262,Z6000,Z2262,Z2262⟩,⟨Z3380,Z6950,Z3380,Z3380⟩⟩,⟨⟨Z518,(R Z4809 u76 76),Z518,Z518⟩,⟨Z1592,(R Z5357 u90 90),Z1592,Z1592⟩,⟨Z2584,Z6236,Z2584,Z2584⟩,⟨Z3620,(R Z7253 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z4935 u14 14) u78 78),Z811,Z811⟩,⟨(R u115 Z1797 115),Z5514,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u62 Z2790 62),Z6468,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,(R Z7798 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4262 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z5059 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R Z5795 u107 107) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6801 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4648 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5200 u90 90) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z6042,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3434,Z7068,Z3434,Z3434⟩⟩,⟨⟨Z561,(R Z4848 u76 76),Z561,Z561⟩,⟨(R u88 Z1634 88),(R (R Z5395 u90 90) u109 109),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u115 Z2649 115),Z6304,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3694,Z7416,Z3694,Z3694⟩⟩,⟨⟨Z864,(R (R Z4954 u14 14) u78 78),Z864,Z864⟩,⟨Z1831,(R Z5559 u109 109),Z1831,Z1831⟩,⟨(R u120 Z2860 120),(R Z6564 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z161,Z4330,Z161,Z161⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z5086 u84 84) u90 90),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2177,(R Z5826 u109 109),Z2177,Z2177⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6861,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z387,(R (R (R Z4738 u14 14) u76 76) u78 78),Z387,Z387⟩,⟨Z1490,Z5252,Z1490,Z1490⟩,⟨(R u47 Z2458 47),Z6112,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3505,Z7105,Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R Z4882 u76 76) u109 109),Z705,Z705⟩,⟨(R u65 Z1695 65),Z5430,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2681,(R Z6364 u28 28),Z2681,Z2681⟩,⟨Z3759,(R Z7527 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z938,(R (R Z4978 u14 14) u78 78),Z938,Z938⟩,⟨(R Z1865 u104 104),(R Z5623 u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2947 57),(R Z6634 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4070 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4126 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,(R (R Z5014 u14 14) u78 78),Z1054,Z1054⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5679 u107 107),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6735,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4442,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1312 u28 28),(R Z5121 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2250,Z5968,Z2250,Z2250⟩,⟨Z3337,(R Z6896 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z462 u14 14),(R Z4777 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1578,(R Z5326 u90 90),Z1578,Z1578⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6184,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3594,Z7189,Z3594,Z3594⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4920 u14 14) u78 78) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1754,(R Z5481 u109 109),Z1754,Z1754⟩,⟨Z2745,Z6420,Z2745,Z2745⟩,⟨Z3830,(R Z7741 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4195,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5036 u14 14) u78 78),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u71 Z2019 71),(R Z5764 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z6771,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R Z4599 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1378,(R (R Z5164 u84 84) u107 107),Z1378,Z1378⟩,⟨Z2285,(R Z6010 u104 104),Z2285,Z2285⟩,⟨Z3386,(R (R Z6996 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4825 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1598,(R (R Z5374 u90 90) u109 109),Z1598,Z1598⟩,⟨(R Z2607 u118 118),(R Z6256 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3644,(R Z7285 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,Z5522,Z1819,Z1819⟩,⟨(R (R Z2848 u51 51) u56 56),Z6488,(R (R Z2848 u51 51) u56 56),(R (R Z2848 u51 51) u56 56)⟩,⟨Z3875,Z7806,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4279 u90 90) u107 107),Z88,Z88⟩,⟨(R u7 Z1148 7),(R Z5066 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,(R Z5801 u107 107),Z2141,Z2141⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4659,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5207 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6056,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3443,(R Z7077 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z572 u28 28),(R Z4862 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u88 Z1643 88),(R Z5404 u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u115 Z2656 115),Z6322,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3710,Z7459,Z3710,Z3710⟩⟩,⟨⟨Z877,(R (R Z4959 u14 14) u78 78),Z877,Z877⟩,⟨Z1837,Z5571,Z1837,Z1837⟩,⟨(R u115 Z2868 115),Z6576,(R u115 Z2868 115),(R u115 Z2868 115)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z166,Z4362,Z166,Z166⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z5090 u84 84),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2187,(R Z5837 u109 109),Z2187,Z2187⟩,⟨Z3255,(R Z6869 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4743 u14 14) u76 76) u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1498,Z5275,Z1498,Z1498⟩,⟨Z2472,Z6120,Z2472,Z2472⟩,⟨Z3519,(R (R Z7132 u28 28) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z4893 u76 76),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u65 Z1703 65),Z5439,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u115 Z2693 115) 120),Z6370,(R u120 (R u115 Z2693 115) 120),(R u120 (R u115 Z2693 115) 120)⟩,⟨Z3775,(R Z7541 u104 104),Z3775,Z3775⟩⟩,⟨⟨(R Z943 u51 51),(R (R (R Z4983 u14 14) u78 78) u109 109),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R Z1870 u104 104),(R Z5630 u109 109),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2951 121),Z6648,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4083 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31719 ok31719)
