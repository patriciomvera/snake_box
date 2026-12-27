import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s30281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837769590141796359) (lf 57349) (lf 57349)) (node (lf 26941055131661) (lf 7822284278442500816950) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 138000521166896) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 7453250305681208459296) (lf 2056371) (lf 2056371))) (node (node (lf 9887797121270329483274) (lf 109962706092076) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3959857203) (lf 9150539929242110165056) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 792726998811541546) (lf 3482023) (lf 3482023))) (node (node (lf 116558434312324) (lf 116561923440716) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823350956063) (lf 137998104707084) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321435) (lf 1044923084412551188) (lf 15101321435) (lf 15101321435)) (node (lf 3473723) (lf 936853182003937342) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 8265042159511796252716) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 1130496975696117792) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 855780690384781334) (lf 131407143526567) (lf 131407143526567)) (lf 3408241))) (node (node (node (lf 1335435) (lf 900825483422728199) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 8486457137089800208438) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1130512370872401982) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 7453376406470775062560) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 15033172020) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 8043735289215570313288) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967005383) (lf 693631314334793740) (lf 14967005383) (lf 14967005383)) (node (lf 3195157) (lf 127554758049834) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 125358956118106) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 134705744805900) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510223393) (lf 6494019607249497178132) (lf 6510223393) (lf 6510223393)) (node (lf 3260741) (lf 1071984267951456326) (lf 3260741) (lf 3260741))) (node (node (lf 55528894275619) (lf 9150593961442522431532) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106338197510) (lf 1103475378200330276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129425608) (lf 104459510726678) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3219847))) (node (node (node (lf 1613957) (lf 123155503644696) (lf 1613957) (lf 1613957)) (node (lf 4228243495) (lf 864793390150582330) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1130525565549002822) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410180968632) (lf 7453277329477995986980) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10805715085) (lf 136351656640566) (lf 10805715085) (lf 10805715085)) (node (lf 105565532897432) (lf 1008918473831350348) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526963769369) (lf 792710506137124876) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 7674755358550294872112) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 16643981418) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 134701180551190) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 7674755343157132083220) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 1368103) (lf 1008911876090232884) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 1130534359360454692) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960495) (lf 720660608680460314) (lf 7449960495) (lf 7449960495)) (lf 1138740))) (node (node (node (lf 13423018116) (lf 83569997676568) (lf 13423018116) (lf 13423018116)) (node (lf 4362477615) (lf 9150593969139103825978) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556881) (lf 16443572312) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563509310) (lf 882806693175001126) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 119859653066816) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 1008926170412744794) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868874) (lf 1044949472155140108) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326251) (lf 127556637884486) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293649) (lf 8412535047308448284716) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 1130493676758532122) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 936836688792256534) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375461)) (node (node (lf 19864616996) (lf 119855223881780) (lf 19864616996) (lf 19864616996)) (node (lf 99740291233317385788735498) (lf 138001058709546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 855768597501820954) (lf 974947) (lf 974947)) (lf 1138794)))) (node (node (node (node (lf 155659) (lf 100064887128118) (lf 155659) (lf 155659)) (node (lf 1351106279510458380) (lf 864791192469504054) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112713566560397) (lf 134702926594110) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 7674638256163890004000) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918813498284261508) (lf 123156845821996) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 981890280339488832) (lf 12282388627) (lf 12282388627)) (node (lf 5704933397) (lf 666609716570521612) (lf 5704933397) (lf 5704933397)) (node (lf 3195149) (lf 7453340383171314171946) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856673923078) (lf 126457528238156) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96114251527134608856825886) (lf 1130493675819008012) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967070927) (lf 7231862348601457147924) (lf 14967070927) (lf 14967070927)) (node (lf 3277119) (lf 127556100227134) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 8043699245025388494892) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1130511269347491872) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 936845484885409814) (lf 135805189808295) (lf 135805189808295)) (lf 3539313))) (node (node (node (lf 1597603) (lf 981896878281670732) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 8412724203990356328502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 138001460691006) (lf 6375989319) (lf 6375989319)) (node (lf 2023607) (lf 1044949473497317408) (lf 2023607) (lf 2023607))) (node (node (lf 1433759) (lf 16643981364) (lf 1433759) (lf 1433759)) (node (lf 135802505339063) (lf 8486511190180933402696) (lf 135802505339063) (lf 135802505339063)) (node (lf 16510599378) (lf 1044923083875680268) (lf 16510599378) (lf 16510599378)) (node (lf 3162391) (lf 909828291610361904) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 14630764634) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1103478675661520916) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 7305703368091958116372) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227975) (lf 127556905533514) (lf 3227975) (lf 3227975))) (node (node (lf 3557072901) (lf 1035922480751755308) (lf 3557072901) (lf 3557072901)) (node (lf 15503794375) (lf 134702523777060) (lf 15503794375) (lf 15503794375)) (node (lf 61030076604459) (lf 909834881834975254) (lf 61030076604459) (lf 61030076604459)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 136349643374616) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 8043699252721969889338) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412365) (lf 1130517869235929162) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056429) (lf 8781442902787499622436) (lf 2056429) (lf 2056429))) (node (node (lf 1450129) (lf 112162668904506) (lf 1450129) (lf 1450129)) (node (lf 1116998273120780440) (lf 112158642618444) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12691900407449987383320) (lf 101164465717260) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227943) (lf 8781560002974881234992) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 864785690750517292) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 138000520839190) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1044949472692011028) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 100617059360931) (lf 105561572507700) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012103) (lf 138001058676774) (lf 15638012103) (lf 15638012103)) (node (lf 61030076833839) (lf 828753601236353050) (lf 61030076833839) (lf 61030076833839)) (lf 12483387450))) (node (node (node (lf 221195) (lf 819738702179123224) (lf 221195) (lf 221195)) (node (lf 4362477585) (lf 1035930177333149754) (lf 4362477585) (lf 4362477585)) (node (lf 941365585509941392) (lf 1130534363252768862) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248821441) (lf 101166210547750) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 12885770304) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 1035947768177016922) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794715) (lf 792714901499068436) (lf 794715) (lf 794715)) (node (lf 3522861) (lf 127556906319946) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919787536) (lf 7379535393577343860780) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412161093) (lf 138001058578458) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 765702099425329174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539301)) (node (node (lf 90067113590792198824411146) (lf 1117018059967332404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 1130514568553513002) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1666396739890462770) (lf 7674755346455666966554) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1138814)))) (node (node (node (node (lf 548883) (lf 864793392365174842) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 8412616117599299239990) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 138002669437008) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 101165807894560) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 11543756844) (lf 253969) (lf 253969)) (node (lf 169328347856932) (lf 1116998268758081600) (lf 169328347856932) (lf 169328347856932)) (node (lf 48933972254741) (lf 738667307118805004) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326221) (lf 1044943976610185258) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 119860995244116) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691372703) (lf 1103478675124649996) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338137) (lf 738671708655091732) (lf 6510338137) (lf 6510338137)) (node (lf 3408193) (lf 1044946177378304068) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 918828890439909420) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 1130517866417356832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 114361557975062) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 10200973336) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1035927978309894198) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1130514570298343492) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161176) (lf 828753601907441700) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187857) (lf 109963377180726) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311026) (lf 1035937873914544200) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 53332287332425) (lf 828753600296828940) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293463) (lf 7453340386469849055280) (lf 3293463) (lf 3293463))) (node (node (lf 981886983952621706) (lf 136354475212896) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691389089) (lf 134700107235348) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564843680) (lf 1044931880505704468) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424585) (lf 1071984268622544976) (lf 3424585) (lf 3424585))) (node (node (lf 55528894275589) (lf 864791188308672564) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 1103490771363348516) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 111056580591638) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1138695))) (node (node (node (lf 319495) (lf 7822194189957278826520) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 918836587021303866) (lf 12819226795) (lf 12819226795)) (node (lf 5436448841) (lf 134704133767248) (lf 5436448841) (lf 5436448841)) (node (lf 2105533) (lf 7453340379872779288612) (lf 2105533) (lf 2105533))) (node (node (lf 14027202705) (lf 125356808634426) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 8412724220483030745172) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107586635) (lf 7453367388276404027404) (lf 6107586635) (lf 6107586635)) (node (lf 3424553) (lf 1071953475720118320) (lf 3424553) (lf 3424553))) (node (node (lf 14966595743) (lf 981879282806980652) (lf 14966595743) (lf 14966595743)) (node (lf 5570650179) (lf 138002265882646) (lf 5570650179) (lf 5570650179)) (node (lf 1603336999258325028) (lf 1071984264596013076) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293529)) (node (node (lf 126455515504802) (lf 1008916274136809524) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638077641) (lf 1130517866820010022) (lf 15638077641) (lf 15638077641)) (node (lf 16040902830) (lf 7453250302382673575962) (lf 16040902830) (lf 16040902830)) (lf 13422362631))) (node (node (node (lf 1269899) (lf 8412670144302153367576) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 8265042170506912530496) (lf 106114751766673) (lf 106114751766673)) (node (lf 12470404363979179180050) (lf 5682263784414951669772) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3195139) (lf 7453340380972290916390) (lf 3195139) (lf 3195139))) (node (node (lf 10182981044251920580612) (lf 116561655005256) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953559213) (lf 1035951068054077536) (lf 12953559213) (lf 12953559213)) (node (lf 794701) (lf 127553281114132) (lf 794701) (lf 794701)) (node (lf 3473717) (lf 127558248497246) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454617) (lf 837764097147093036) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115941660810297348) (lf 1130514567479771162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208400242012121219110) (lf 90165859352598) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457383)) (node (node (lf 102815948431523) (lf 7527109351664846848054) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982089117834) (lf 1130534359763107882) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 127553684307994) (lf 2007251) (lf 2007251)) (lf 94567328989228)))) (node (node (node (node (lf 1204357) (lf 1026922976333217799) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 918834386655871030) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 16443572408) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 8191210140623480274976) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 13422362676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 8043699260418551283784) (lf 1499191) (lf 1499191)) (node (lf 134154714497220) (lf 76971719704588) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260687) (lf 1044946175633473578) (lf 3260687) (lf 3260687))) (node (node (lf 101715631349909) (lf 14227947604) (lf 101715631349909) (lf 101715631349909)) (node (lf 864796144299327662) (lf 1130512367516958732) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690018337) (lf 7305658332095684329492) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 1044949476047454278) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 954857687458938924) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 134705744969760) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 882809985133166614) (lf 136904835899593) (lf 136904835899593)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 7379562422871689527354) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1130534361507938372) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284712) (lf 1044928583044513828) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (node (lf 106115288719513) (lf 954875279644983372) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972287513) (lf 765688908372852748) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244315) (lf 1044942877501194288) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 15301853284) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171361) (lf 1130534358286712852) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181475939) (lf 855765298966937620) (lf 7181475939) (lf 7181475939)) (lf 3244363)) (node (node (lf 125355869642914) (lf 1008908577555300404) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852101) (lf 1130517866685792292) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 127558247759894) (lf 1957999) (lf 1957999)) (lf 864774695634010119))) (node (node (node (lf 13490135185) (lf 900803493190074392) (lf 13490135185) (lf 13490135185)) (node (lf 16040583343) (lf 8412697184591615311930) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 138004280246352) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058959936815292) (lf 7453250308979743342630) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 5570207763) (lf 12483280954) (lf 5570207763) (lf 5570207763)) (node (lf 1414164371814563866) (lf 1035944469642133588) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909905947) (lf 7674755338759085572108) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 127556101013566) (lf 3195179) (lf 3195179))) (node (node (lf 999903581619609754) (lf 94566456131628) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15235326147) (lf 16443572246) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 999883785980035094) (lf 130307766132933) (lf 130307766132933)) (lf 3318163)) (node (node (lf 3288653861) (lf 112158642372660) (lf 3288653861) (lf 3288653861)) (node (lf 58829979639883) (lf 138004279902246) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449747505) (lf 909828290133966874) (lf 7449747505) (lf 7449747505)) (lf 15033171979))) (node (node (node (lf 24740152582149) (lf 11543150636) (lf 24740152582149) (lf 24740152582149)) (node (lf 105564995960976) (lf 918839884214009920) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916691) (lf 6272559594774731063308) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 909818390100131878) (lf 3260675) (lf 3260675))) (node (node (lf 83572884127876) (lf 126457259802696) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956091) (lf 1117019159881777254) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 1044919785877618708) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522871) (lf 1044943977952362558) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880453079192) (lf 8412580083304722071596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747289283) (lf 138004279803930) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 909820588183601174) (lf 131407277777095) (lf 131407277777095)) (lf 3457387)) (node (node (lf 837764100167843978) (lf 837769593363054646) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921869) (lf 1130512369932877872) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 738678305724858400) (lf 2023635) (lf 2023635)) (lf 109960491499572))))) (node (node (node (node (node (lf 155653) (lf 837769595577647158) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 8043645207327418089526) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 1130525564072607792) (lf 5436448781) (lf 5436448781)) (node (lf 1859795) (lf 7231916398394055458848) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 112161729380396) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 954868682575216704) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 7305577262904345001996) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 1044931881982099498) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 119860458373196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 1130488178260787212) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 6125057704176870785044) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 8191291221909447508030) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 900814490588217388) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 1130500274231050272) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 882802288551657494) (lf 127008828350631) (lf 127008828350631)) (lf 3441009))) (node (node (node (lf 1597579) (lf 918839882200645643) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 954863185017077814) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1130514569895690302) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 1044943975939096608) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 15301640244) (lf 1302667) (lf 1302667)) (node (lf 105015777091763) (lf 954873079279550536) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577716423) (lf 6493974566855176880140) (lf 16577716423) (lf 16577716423)) (node (lf 3227925) (lf 1071950177185234986) (lf 3227925) (lf 3227925))) (node (node (lf 10404224882845061103626) (lf 126458467762266) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581121) (lf 1130534357749841932) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 7453250299084138692628) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 8191291228506517274698) (lf 3342661) (lf 3342661))) (node (node (lf 3557138469) (lf 1008900882987483180) (lf 3557138469) (lf 3557138469)) (node (lf 13490512067) (lf 1130496975964553252) (lf 13490512067) (lf 13490512067)) (node (lf 136355080093896) (lf 999903577189629974) (lf 136355080093896) (lf 136355080093896)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 9150449853951027707962) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 134705745281094) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056411) (lf 7674638258362913259556) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 12214845494) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 9150611993433217990732) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 1044931879968833548) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244321) (lf 909823887658270768) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 1032298) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 137999715434518) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 8191264177221939052564) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 6912663591) (lf 1026926274868150324) (lf 6912663591) (lf 6912663591)) (node (lf 13490512069) (lf 1130496976098770982) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 1044923084815204378) (lf 8523735143) (lf 8523735143)) (lf 12214951990))) (node (node (node (lf 13423018128) (lf 7379517368183718068248) (lf 13423018128) (lf 13423018128)) (node (lf 4362477613) (lf 1008908579568877626) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 16846225496) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884026638398) (lf 891813892429758502) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 1008926171754922074) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331868826) (lf 127552744783884) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375405) (lf 936859785516154954) (lf 3375405) (lf 3375405))) (node (node (lf 10625612834976808763408) (lf 819749697295401004) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 1130494776270176282) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229092) (lf 87966836064278) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391845)) (node (node (lf 1400875) (lf 1026943867054456884) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 1130507971483648042) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 8191210137324945391642) (lf 974899) (lf 974899)) (lf 16643981323)))) (node (node (node (node (lf 286731) (lf 1116992772475125814) (lf 286731) (lf 286731)) (node (lf 1351106279510409228) (lf 7527172402059630149686) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724033677) (lf 138001461477438) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 792721501253402656) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 125355869110316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 9150593972437638709312) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 8191020978444014092300) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 8781505956480817807402) (lf 3244301) (lf 3244301))) (node (node (lf 10256632915856606773254) (lf 13691076684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608588390430) (lf 1130494775330652172) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967070879) (lf 7305649324896429572116) (lf 14967070879) (lf 14967070879)) (node (lf 3309887) (lf 1071961172301512766) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 8265060173910305767468) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1130512368859136032) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394310) (lf 96762929217558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359091))) (node (node (node (lf 873787397950750852) (lf 1117018061242564708) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8707709976289488486540) (lf 9150593966940080570422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 1130525565012131902) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 127554086961184) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 1032244) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 1008916274808094792) (lf 135802102669479) (lf 135802102669479)) (node (lf 16510501062) (lf 7453223273088327909388) (lf 16510501062) (lf 16510501062)) (node (lf 3211543) (lf 936849889374634032) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868947) (lf 125359358771296) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 1130500273425743892) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589668560) (lf 7453277320681902964756) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260743) (lf 1071967769371279434) (lf 3260743) (lf 3260743))) (node (node (lf 6778429477) (lf 1116987273641803820) (lf 6778429477) (lf 6778429477)) (node (lf 15503777987) (lf 138001058660388) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098570) (lf 127556502716438) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 10201579544) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 8265060181606887161914) (lf 12819243183) (lf 12819243183)) (node (lf 5436465225) (lf 1130525565817438282) (lf 5436465225) (lf 5436465225)) (node (lf 2056381) (lf 855785095276511268) (lf 2056381) (lf 2056381))) (node (node (lf 1712273) (lf 116560715481146) (lf 1712273) (lf 1712273)) (node (lf 136352328261784) (lf 1117004866230616140) (lf 136352328261784) (lf 136352328261784)) (node (lf 1794139) (lf 127555697999884) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 1044949474571059248) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 900814488306352172) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 16845832214) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 127553281654804) (lf 195719848542276) (lf 195719848542276)) (lf 3178841)) (node (node (lf 127005875298467) (lf 918844280247222324) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035269) (lf 1130507971215212582) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438324303) (lf 7010510430214329516058) (lf 69826438324303) (lf 69826438324303)) (lf 12885426183))) (node (node (node (lf 352267) (lf 8264979098121896673304) (lf 352267) (lf 352267)) (node (lf 532529) (lf 102263037968442) (lf 532529) (lf 532529)) (node (lf 1008921229322158224) (lf 134706148212846) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303889002688) (lf 999900283486847014) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 46732801155093) (lf 136352327729216) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 119855224012890) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 745557) (lf 855765297221779476) (lf 745557) (lf 745557)) (node (lf 3375413) (lf 127557308973136) (lf 3375413) (lf 3375413))) (node (node (lf 106113677910169) (lf 7527109346167288709164) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042054213) (lf 1130507970409906202) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 792723697592205334) (lf 1892455) (lf 1892455)) (lf 3359079)) (node (node (lf 90068884478223274941366282) (lf 125352782102580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 1130517867088445482) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 909811793030365210) (lf 2023669) (lf 2023669)) (lf 837764092583575559)))) (node (node (node (node (lf 548899) (lf 918836587893719098) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 900819989488533558) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 16443179096) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523817079) (lf 127555698163744) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 12214255668) (lf 385041) (lf 385041)) (node (lf 169328347856916) (lf 105561572851776) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704818709) (lf 765688905285681164) (lf 5704818709) (lf 5704818709)) (node (lf 3162383) (lf 7674755355251759988778) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233367) (lf 123159530176596) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911309487) (lf 1130500272888872972) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338129) (lf 6494001592850987663380) (lf 6510338129) (lf 6510338129)) (node (lf 3440961) (lf 936856480538820676) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 134700912541728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 12348751894) (lf 136904835916005) (lf 136904835916005)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 100065759117336) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1116992771199942710) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 134703328460868) (lf 14966989007) (lf 14966989007)) (node (lf 25233924184) (lf 7453232293481722200100) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214731789) (lf 112162400469046) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675685277862) (lf 109959619362888) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526963769429) (lf 7010510422517748121612) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 855780692129726512) (lf 3326231) (lf 3326231))) (node (node (lf 981886983751221386) (lf 15033417824) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691323553) (lf 1130525562193559572) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589553824) (lf 909828289731313684) (lf 140752589553824) (lf 140752589553824)) (node (lf 3457353) (lf 127558247759960) (lf 3457353) (lf 3457353))) (node (node (lf 125905692565667) (lf 1008906378532012084) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 1130512369127571492) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 127556905418774) (lf 15906676941) (lf 15906676941)) (lf 10200743943))) (node (node (node (lf 581639) (lf 8264916047727113371672) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 8043735281518988918842) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 138002668650576) (lf 6510223437) (lf 6510223437)) (node (lf 2007277) (lf 909817290588504100) (lf 2007277) (lf 2007277))) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 1008922871877861460) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107586587) (lf 1044942875085275148) (lf 6107586587) (lf 6107586587)) (node (lf 3457321) (lf 1071984266475061296) (lf 3457321) (lf 3457321))) (node (node (lf 12819095707) (lf 1026915279751774252) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 138002668584982) (lf 13356277955) (lf 13356277955)) (node (lf 195719848296484) (lf 855768595756695574) (lf 195719848296484) (lf 195719848296484)) (lf 3342681)) (node (node (lf 126456052375714) (lf 1035937872303685684) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 134701315194918) (lf 1663051) (lf 1663051)) (node (lf 16040706222) (lf 1044928582373425178) (lf 16040706222) (lf 16040706222)) (lf 14227767307))) (node (node (node (lf 1400971) (lf 9150539907251877609496) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 900825485704495168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 5903624713299868942348) (lf 1745107) (lf 1745107)) (node (lf 3219847) (lf 7453367402570055188518) (lf 3219847) (lf 3219847))) (node (node (lf 83418980840614172431630340) (lf 119860189937736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565801365676) (lf 1117015861346893920) (lf 105565801365676) (lf 105565801365676)) (node (lf 696397) (lf 6051225691885624573972) (lf 696397) (lf 696397)) (node (lf 3522869) (lf 130857454469230) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454609) (lf 7379562415175108132908) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943859833552900) (lf 1130517866014703642) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13208400242012120989734) (lf 101166210138134) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359083)) (node (node (lf 6862972516324592599178) (lf 8043618185729653817398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 138001058758704) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 1071941381092212762) (lf 2007219) (lf 2007219)) (lf 1116987274916986924)))) (node (node (node (node (lf 1335429) (lf 102263910383674) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 918834387998048310) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 16846225592) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 1044939577892519968) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 13690830900) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 8265060189303468556360) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154714497172) (lf 127552744243212) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293455) (lf 8781559999676346351658) (lf 3293455) (lf 3293455))) (node (node (lf 12416393365) (lf 136353669906516) (lf 12416393365) (lf 12416393365)) (node (lf 864796144299327646) (lf 1130514566540247052) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332689952801) (lf 7453232284685629177876) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178821) (lf 127556637098054) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 138004279853088) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117020816129425608) (lf 891817184522125334) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506553))) (node (node (node (lf 1155205) (lf 112160387203096) (lf 1155205) (lf 1155205)) (node (lf 3154468903) (lf 7527136375461634375738) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1130514570432561222) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812360888) (lf 828759099465662500) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 8265123241897275113548) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865689) (lf 1044928581433901068) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 7453376415266868084784) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 15435907174) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 137999044263958) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 1044939577087213588) (lf 7181492323) (lf 7181492323)) (lf 3293515)) (node (node (lf 1026915284114751620) (lf 1116994970222805044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061658452038) (lf 134701180977188) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 7449960551) (lf 130857453862934) (lf 7449960551) (lf 7449960551)) (lf 11543085067))) (node (node (node (lf 10201727108) (lf 954846689523826712) (lf 10201727108) (lf 10201727108)) (node (lf 8781505959783715651750) (lf 981886980462428218) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 1130534362313244752) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438225983) (lf 828759099599880230) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 1035944470984310868) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 909804096448970764) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 909834889216999492) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 6863008545114027376684) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 16846225430) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 127553683800086) (lf 130307766132901) (lf 130307766132901)) (lf 3342687)) (node (node (lf 162730942447652) (lf 1008922871206674484) (lf 162730942447652) (lf 162730942447652)) (node (lf 58829979607107) (lf 1130534359494672422) (lf 58829979607107) (lf 58829979607107)) (node (lf 24696963152) (lf 101165405241370) (lf 24696963152) (lf 24696963152)) (lf 15301640199))) (node (node (node (lf 9887652990688889487364) (lf 100067101294636) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105564995944592) (lf 8412670166292385923136) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794259) (lf 6493920523659648335884) (lf 1794259) (lf 1794259)) (node (lf 3293443) (lf 8191264187117543702566) (lf 3293443) (lf 3293443))) (node (node (lf 116558434312338) (lf 13422641224) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356211759) (lf 136347898544234) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451407) (lf 6051252713483388846100) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359035) (lf 7674755366246876266558) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453079184) (lf 864785693569187884) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 1130534358689366042) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 93464394285078) (lf 131407277777063) (lf 131407277777063)) (lf 3539307)) (node (node (lf 837765199679471754) (lf 9150422830154240180278) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167996997) (lf 1130514568956166192) (lf 5167996997) (lf 5167996997)) (node (lf 2023603) (lf 828753601639006240) (lf 2023603) (lf 2023603)) (lf 112155286732807))))) (node (node (node (node (node (lf 286725) (lf 918834388870463542) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 864791191127326774) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 138004279984176) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 7305703374689027883040) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835717) (lf 116559775957036) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 8265123235300205346880) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 7453151215494289850380) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 909828291207708714) (lf 3383707) (lf 3383707))) (node (node (lf 10256524826167014998022) (lf 123158993305676) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216672799) (lf 1130491476795719692) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321423) (lf 6272631656766815633428) (lf 15101321423) (lf 15101321423)) (node (lf 3211583) (lf 1044949475510583358) (lf 3211583) (lf 3211583))) (node (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 138001058627616) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 891809487940616214) (lf 135805726941351) (lf 135805726941351)) (lf 3457393))) (node (node (node (lf 1335443) (lf 1008911876090232843) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 8486484158687564480566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 1130517868430622782) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 7674755349754201849888) (lf 2023655) (lf 2023655))) (node (node (lf 1433739) (lf 15435874356) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 954873080621727816) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830104774) (lf 7453205258689818394636) (lf 135254830104774) (lf 135254830104774)) (node (lf 3277077) (lf 882806693846089776) (lf 3277077) (lf 3277077))) (node (node (lf 10404368998033136959498) (lf 14630600794) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 1130488178797658132) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738332016672) (lf 1044928581970771988) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162439) (lf 1044949476315889738) (lf 3162439) (lf 3162439))) (node (node (lf 3020201989) (lf 9150611975841031946284) (lf 3020201989) (lf 3020201989)) (node (lf 13893181639) (lf 1103478676735262756) (lf 13893181639) (lf 13893181639)) (node (lf 136355080077512) (lf 127556100014102) (lf 136355080077512) (lf 136355080077512)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 864793391492759610) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 138004280164422) (lf 1712209) (lf 1712209)) (node (lf 2056379) (lf 792723700276658212) (lf 2056379) (lf 2056379))) (node (node (lf 14026940557) (lf 105565599039546) (lf 14026940557) (lf 14026940557)) (node (lf 1116998273120780440) (lf 9150621000632472748108) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12691792317210304249880) (lf 909828289194442764) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277089) (lf 8191264192615101841456) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 16644030584) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933327044768) (lf 137999849668630) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 1044946174157078548) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 56628540203047) (lf 1035933474257109044) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035271) (lf 1130500274633703462) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735119) (lf 7453223280784909303834) (lf 8523735119) (lf 8523735119)) (lf 12482723847))) (node (node (node (lf 1138699) (lf 7822239225953552613400) (lf 1138699) (lf 1138699)) (node (lf 401453) (lf 1026922978078392378) (lf 401453) (lf 401453)) (node (lf 1008921229322191048) (lf 134706147213400) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018081) (lf 909828290939273254) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 8486529214475047567450) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 1044957168736649228) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391789) (lf 111063023157322) (lf 3391789) (lf 3391789))) (node (node (lf 10625756950164884619280) (lf 819749698637578284) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 1130496975293464602) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 127554086502422) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424613)) (node (node (lf 58827831877675) (lf 1117015860944044084) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1130511270018580522) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 7453376403172240179226) (lf 811059) (lf 811059)) (lf 16644137080)))) (node (node (node (node (lf 548875) (lf 864793387331960839) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 7822320307239519846454) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 134703731900490) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 1044931881311010848) (lf 2007269) (lf 2007269))) (node (node (lf 918828891447050372) (lf 11543593004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824083) (lf 8486529200181396406336) (lf 12550824083) (lf 12550824083)) (node (lf 5973385285) (lf 1044916486805815308) (lf 5973385285) (lf 5973385285)) (node (lf 3260685) (lf 7453367404769078444074) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 136353133035596) (lf 1253401) (lf 1253401)) (node (lf 106115691405495) (lf 1103475376589717516) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 7453223277486374420500) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 1071984267414585406) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 918828889097732140) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1103492970118201376) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 127555160375318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391859))) (node (node (node (lf 1089541) (lf 8456585227) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1026920779055136822) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 138004280098878) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 1044957170078826528) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (node (lf 855785096552530086) (lf 1008916276150272072) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16510599366) (lf 738667310608580620) (lf 16510599366) (lf 16510599366)) (node (lf 3227927) (lf 101166881636400) (lf 3227927) (lf 3227927))) (node (node (lf 837756402512576650) (lf 126458870415456) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691421873) (lf 138001058529300) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709957996704) (lf 7674638249566820237332) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293511) (lf 127557308186704) (lf 3293511) (lf 3293511))) (node (node (lf 6778298373) (lf 1116987274044571692) (lf 6778298373) (lf 6778298373)) (node (lf 15503843527) (lf 1130507971080994852) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545429098538) (lf 127556636950550) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 774702702281457688) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 8486421110491804434490) (lf 16040468655) (lf 16040468655)) (node (lf 6510223439) (lf 138004280197194) (lf 6510223439) (lf 6510223439)) (node (lf 2105589) (lf 909828290805055524) (lf 2105589) (lf 2105589))) (node (node (lf 11879587985) (lf 119859250413626) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 8486484175180238897236) (lf 1531963) (lf 1531963)) (node (lf 6376087627) (lf 7453340366678639755276) (lf 6376087627) (lf 6376087627)) (node (lf 3309863) (lf 999895880608448560) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 918828887084269612) (lf 10805829787) (lf 10805829787)) (node (lf 5570601027) (lf 138001460477974) (lf 5570601027) (lf 5570601027)) (node (lf 195719848542244) (lf 1071938082557329428) (lf 195719848542244) (lf 195719848542244)) (lf 3227993)) (node (node (lf 127005875364007) (lf 954873077803057204) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 1130512369261789222) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291535) (lf 7453232287984164061210) (lf 69826438291535) (lf 69826438291535)) (lf 12885426187))) (node (node (node (lf 614411) (lf 7822284261949826400280) (lf 614411) (lf 614411)) (node (lf 401425) (lf 1116994970625966138) (lf 401425) (lf 401425)) (node (lf 1008921229187940496) (lf 138004683096174) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162371) (lf 127555698212902) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 12885934144) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559227) (lf 1117012562812010586) (lf 12953559227) (lf 12953559227)) (node (lf 745549) (lf 909808493555531796) (lf 745549) (lf 745549)) (node (lf 3391797) (lf 122058139484248) (lf 3391797) (lf 3391797))) (node (node (lf 123705863954585) (lf 8043618180232095678508) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926090784102505085681668) (lf 1130511268944838682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 101166075904022) (lf 61029808136231) (lf 61029808136231)) (lf 3408231)) (node (node (lf 90068884532267570048622602) (lf 126452293746740) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982156300426) (lf 134701583630378) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 1044946174559731738) (lf 2056437) (lf 2056437)) (lf 1026915279751708679)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886982677020730) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 8043699250522946633782) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 16845832280) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147495) (lf 7453340377673756033056) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 12482723892) (lf 647199) (lf 647199)) (node (lf 1387137825643986964) (lf 1116998269160849472) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12544182333624451366932) (lf 792710503452557324) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211535) (lf 909820589123387434) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233365) (lf 125358553464916) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911309471) (lf 138001058463756) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338081) (lf 828753600833699860) (lf 6510338081) (lf 6510338081)) (node (lf 3473729) (lf 1071984267817238596) (lf 3473729) (lf 3473729))) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 137999447425056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608659657) (lf 15570763798) (lf 128108608659657) (lf 128108608659657)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 102264782405656) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 100064014712886) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 1130525565414785092) (lf 16040730831) (lf 16040730831)) (node (lf 136905775456441) (lf 7453250307880231714852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473613) (lf 116560447045686) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287311014) (lf 1117002667207360584) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332287332377) (lf 7453232280287582666764) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162395) (lf 7453367408067613327408) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539877081226) (lf 15301689444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744817) (lf 134705744871444) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 127555698065428) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 130857453863000) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565637) (lf 1026920777309929524) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 1130514568150859812) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 127557308121110) (lf 15906676909) (lf 15906676909)) (lf 10200743947))) (node (node (node (lf 10268844165) (lf 8412490000317058220056) (lf 10268844165) (lf 10268844165)) (node (lf 12819226791) (lf 954865382698156090) (lf 12819226791) (lf 12819226791)) (node (lf 6510223433) (lf 1130525566220091472) (lf 6510223433) (lf 6510223433)) (node (lf 2007229) (lf 999889283538681892) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 12483117114) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629418) (lf 1008922873220038740) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107521051) (lf 7453376395475658784780) (lf 6107521051) (lf 6107521051)) (node (lf 3522857) (lf 909831590682116158) (lf 3522857) (lf 3522857))) (node (node (lf 14966579355) (lf 1035922479140732972) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 16442392598) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 909811792090447894) (lf 128108474425509) (lf 128108474425509)) (lf 3244383)) (node (node (lf 126456052433063) (lf 109959619084340) (lf 126456052433063) (lf 126456052433063)) (node (lf 50033081294923) (lf 137999850078246) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 7453277323980437848090) (lf 131407076245678) (lf 131407076245678)) (lf 14228217940))) (node (node (node (lf 1663115) (lf 8412724187497681911832) (lf 1663115) (lf 1663115)) (node (lf 105564995961004) (lf 900825487046672448) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698586323) (lf 6051198665889813790732) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 7453376409769309945894) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235091) (lf 123158724870216) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 1035953267077333092) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7453178241490100633620) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 7453367415764194721854) (lf 3359031) (lf 3359031))) (node (node (lf 864779649745617040) (lf 7822284272944942678060) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111478853827) (lf 137999044771866) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608643271) (lf 909818389160312854) (lf 128108608643271) (lf 128108608643271)) (lf 3391851)) (node (node (lf 783720904639398026) (lf 8264979114614571089974) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 1130507971886301232) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 6493992592248802672672) (lf 2056439) (lf 2056439)) (lf 102263909990452)))) (node (node (node (node (lf 1597573) (lf 1116994971498381370) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 8043735279319965663286) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 138004682702958) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7453367399271520305184) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 14227767348) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 918844282260521032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098995421161226388) (lf 828747003226963980) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326223) (lf 1044949474168406058) (lf 3326223) (lf 3326223))) (node (node (lf 12416458905) (lf 14228111444) (lf 12416458905) (lf 12416458905)) (node (lf 864796144299262110) (lf 1130517865075179532) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510288977) (lf 7674593213570546450452) (lf 6510288977) (lf 6510288977)) (node (lf 3195205) (lf 1071965570348023878) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 981879283881033772) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1130534359092019232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 909831583300042774) (lf 136355080093924) (lf 136355080093924)) (lf 3539321))) (node (node (node (lf 1220741) (lf 116558433779736) (lf 1220741) (lf 1220741)) (node (lf 4228243499) (lf 8043645209526441345082) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1130517868967493702) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410315284664) (lf 7231916400593078714404) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5436219409) (lf 126456051843126) (lf 5436219409) (lf 5436219409)) (node (lf 136901614297241) (lf 8486484170782192386124) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769417) (lf 828759097855049740) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293467) (lf 1044943977012838448) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 134700912082966) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 7453367392674450538516) (lf 15504023779) (lf 15504023779)) (lf 3342667)) (node (node (lf 125355399856260) (lf 102263037575220) (lf 125355399856260) (lf 125355399856260)) (node (lf 1477229061658452036) (lf 1130525563267301412) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 8523735147) (lf 828750302701420570) (lf 8523735147) (lf 8523735147)) (lf 11543863340))) (node (node (node (lf 109961364504708) (lf 1008889885857579032) (lf 109961364504708) (lf 109961364504708)) (node (lf 1450033) (lf 981886981804605498) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 134705073340504) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563640414) (lf 7453277330577507614758) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 112163071557696) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 116556689129556) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 8191264172823892541452) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 127556503666756) (lf 3260715) (lf 3260715))) (node (node (lf 35736342700049) (lf 7084369473998944649260) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161600707) (lf 138004682096662) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 792721498568917014) (lf 128108474179749) (lf 128108474179749)) (lf 3490145)) (node (node (lf 19864535076) (lf 1026937269984591924) (lf 19864535076) (lf 19864535076)) (node (lf 99739700883462732043010058) (lf 1103478677137915946) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 24696963120) (lf 127555698114586) (lf 24696963120) (lf 24696963120)) (lf 15435874315))) (node (node (node (lf 9887797105876965343236) (lf 102266124582956) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 8486457142587358347328) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 828743704692031500) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 8781559997477323096102) (lf 3318163) (lf 3318163))) (node (node (lf 954846693886673028) (lf 136352864600136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356211743) (lf 1103463281961631756) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 7453205263087864905748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391803) (lf 909831584239665214) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453030032) (lf 9150449846254446313516) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377182403) (lf 1103472079396962336) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288199) (lf 127554757672982) (lf 135805324288199) (lf 135805324288199)) (lf 3285391)) (node (node (lf 1417261) (lf 837769594705231926) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1130517867491098672) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 7010510433512864399392) (lf 2056419) (lf 2056419)) (lf 125351036878855))))) (node (node (node (node (node (lf 548869) (lf 981884783653765174) (lf 548869) (lf 548869)) (node (lf 1351106279510458404) (lf 9150449851752004452406) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 1130534360165761072) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7453277327278972731424) (lf 1728691) (lf 1728691))) (node (node (lf 774698310208405636) (lf 119858310889516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388643) (lf 981890278997311552) (lf 12282388643) (lf 12282388643)) (node (lf 5704933445) (lf 7674512144379207122956) (lf 5704933445) (lf 5704933445)) (node (lf 3178765) (lf 127555698245674) (lf 3178765) (lf 3178765))) (node (node (lf 10256632912558071889926) (lf 125358016593996) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 96111964126363120197550110) (lf 1103472078054785036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 6493992585651732906004) (lf 15101321375) (lf 15101321375)) (node (lf 3244351) (lf 999903577189843006) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 900814491930394668) (lf 3422904355) (lf 3422904355)) (node (lf 125907571875973) (lf 1130507970812559392) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 909823886718533654) (lf 131407143297191) (lf 131407143297191)) (lf 3482023))) (node (node (node (lf 1597587) (lf 918844280247222279) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 981884782781349942) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 134702925807678) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 1044946174962384928) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 868404) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 8265123239698251857992) (lf 105015777091751) (lf 105015777091751)) (node (lf 14899888326) (lf 720652912099065868) (lf 14899888326) (lf 14899888326)) (node (lf 3326229) (lf 891813893100847152) (lf 3326229) (lf 3326229))) (node (node (lf 10404369013426501148682) (lf 136354072559706) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 175926223028272) (lf 1103472078591655956) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 7231916391796985692180) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 999910174259609674) (lf 3211591) (lf 3211591))) (node (node (lf 6778363941) (lf 1026915281496997932) (lf 6778363941) (lf 6778363941)) (node (lf 127007486189767) (lf 1130500274499485732) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076801067) (lf 1071961172301299734) (lf 61030076801067) (lf 61030076801067)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 10201415704) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 8265042167208377647162) (lf 11879702699) (lf 11879702699)) (node (lf 44535523156041) (lf 1130534361642156102) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105595) (lf 1044931881579446308) (lf 2105595) (lf 2105595))) (node (node (lf 1319057) (lf 109963645616186) (lf 1319057) (lf 1319057)) (node (lf 136351858475160) (lf 1035940072937799756) (lf 136351858475160) (lf 136351858475160)) (node (lf 12691900407449987481624) (lf 936849886958714892) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3293473) (lf 1044946176036126768) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 819749693805723692) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 138000118136854) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1035953273856082082) (lf 8781559987581718446100) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277139)) (node (node (lf 88859811120685952352403462) (lf 1116998268757737524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 134702523793446) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324327) (lf 738675007189975066) (lf 69826438324327) (lf 69826438324327)) (lf 12482723851))) (node (node (node (lf 106507) (lf 8264961083723387158552) (lf 106507) (lf 106507)) (node (lf 4362477613) (lf 1035930175990972474) (lf 4362477613) (lf 4362477613)) (node (lf 8265082710607389065360) (lf 138004682096728) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018049) (lf 936849888703545382) (lf 17249018049) (lf 17249018049))) (node (node (lf 945853788618653843) (lf 126456722931776) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9224227824150619963546) (lf 9150612001129799385178) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 738671705165316116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457325) (lf 999910180299456586) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225552) (lf 7084387488397454164012) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530236715075) (lf 1130500273828397082) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074083391570215076) (lf 1071944679626637334) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457381)) (node (node (lf 58827831894059) (lf 123153758814260) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 1130512369530224682) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 1044943975536443418) (lf 679987) (lf 679987)) (lf 1032203)))) (node (node (node (node (lf 286739) (lf 864793387331960843) (lf 286739) (lf 286739)) (node (lf 103915728511147) (lf 8265042165009354391606) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027697860) (lf 138002266783818) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007253) (lf 909828290536620064) (lf 2007253) (lf 2007253))) (node (node (lf 139275) (lf 136350985551916) (lf 139275) (lf 139275)) (node (lf 837769598262853778) (lf 1026926275271098432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973385237) (lf 8781316788803793485836) (lf 5973385237) (lf 5973385237)) (node (lf 3293453) (lf 7453376411968333201450) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 13691240524) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405471) (lf 1130496974353940492) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 7674584206371291693076) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 909834882774548548) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1130514567882424352) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076843046387410583718) (lf 111063023042582) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 94568200896536) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 1035927976967716918) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 1130534361105285182) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 1071984265401319456) (lf 25233924214) (lf 25233924214))) (node (node (lf 927837191354318986) (lf 105565330604086) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653869361651925158) (lf 1035937872572366920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104774) (lf 1044925282898968588) (lf 135254830104774) (lf 135254830104774)) (node (lf 3277079) (lf 127555698294832) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 15033253984) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389105) (lf 1130514567077117972) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668512) (lf 792714904183635988) (lf 140752589668512) (lf 140752589668512)) (node (lf 3342663) (lf 1071971067906162768) (lf 3342663) (lf 3342663))) (node (node (lf 55528894341157) (lf 837769590141796404) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177416278210) (lf 1103489671851704356) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1630363545428901930) (lf 936859778536783894) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539327))) (node (node (node (lf 188423) (lf 7379472332187444281368) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 918836585679126586) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 1130534361910591562) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 127555698196516) (lf 2105581) (lf 2105581))) (node (node (lf 14027071633) (lf 123157785346106) (lf 14027071633) (lf 14027071633)) (node (lf 34638576115755) (lf 981901275455766612) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087579) (lf 855760900920426508) (lf 6376087579) (lf 6376087579)) (node (lf 3408169) (lf 127555160703024) (lf 3408169) (lf 3408169))) (node (node (lf 12819112095) (lf 954857684640104492) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 138001997414422) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1044957169273520148) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277145)) (node (node (lf 100067236438178) (lf 981894675969933364) (lf 100067236438178) (lf 100067236438178)) (node (lf 15638012101) (lf 1130514568285077542) (lf 15638012101) (lf 15638012101)) (node (lf 16040902862) (lf 747682206444732442) (lf 16040902862) (lf 16040902862)) (lf 12886040640))) (node (node (node (lf 1155211) (lf 864774698452910104) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 7527172407557188288576) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 666609712141336588) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 1071957877524906022) (lf 3187075) (lf 3187075))) (node (node (lf 10182836929063844724740) (lf 112163608428616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107373) (lf 9150612004428334268512) (lf 12685107373) (lf 12685107373)) (node (lf 794709) (lf 81369766215700) (lf 794709) (lf 794709)) (node (lf 3424565) (lf 15570763864) (lf 3424565) (lf 3424565))) (node (node (lf 123705863905425) (lf 837764095804915756) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 1130512368456482842) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219142) (lf 909817289648668694) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424615)) (node (node (lf 90068884532267569981440010) (lf 8456585268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981896882577490058) (lf 1130525563669954602) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 8781559990880253329434) (lf 2007267) (lf 2007267)) (lf 1026915279751708683)))) (node (node (node (node (lf 1138821) (lf 1008908577555300359) (lf 1138821) (lf 1138821)) (node (lf 103915460059277) (lf 8486421108292781178934) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062963875027648652) (lf 138003608961118) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147447) (lf 7674701306558673305632) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 12885426228) (lf 647215) (lf 647215)) (node (lf 169328347742228) (lf 7822338331533634011208) (lf 169328347742228) (lf 169328347742228)) (node (lf 117112149942421) (lf 909804095509020684) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 8191264189316566958122) (lf 3244303) (lf 3244303))) (node (node (lf 10805780629) (lf 126458065109076) (lf 10805780629) (lf 10805780629)) (node (lf 7084410014100092207262) (lf 1130507969470382092) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018385) (lf 7231871355800711905300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522881) (lf 1044946177512521798) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 9150539918246993887276) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1130525562998865952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 130854232637462) (lf 136904835915977) (lf 136904835915977)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 1116992771602710582) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 134705745264708) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185273) (lf 765702102512386084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5435957261) (lf 119858981978166) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 8486457149184428113996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426865737) (lf 7453250294686092181516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 882802289893998640) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 138004279754772) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 7453340371076686266388) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 94569074278532) (lf 100062672109620) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 1103496268921569316) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 15569977366) (lf 15906480301) (lf 15906480301)) (lf 10201686040))) (node (node (node (lf 13490135173) (lf 774702707247513624) (lf 13490135173) (lf 13490135173)) (node (lf 16040452263) (lf 8265123232001670463546) (lf 16040452263) (lf 16040452263)) (node (lf 5436416017) (lf 134705745363024) (lf 5436416017) (lf 5436416017)) (node (lf 1941693) (lf 828755801064947750) (lf 1941693) (lf 1941693))) (node (node (lf 1812111379) (lf 136351925076026) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629402) (lf 8486529211176512684116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909905995) (lf 1044943974596919308) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162411) (lf 104465953390654) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 1116987273641361452) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 138003608223766) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 84668301131798) (lf 125909316706469) (lf 125909316706469)) (lf 3277151)) (node (node (lf 1035927981531652258) (lf 1008918473160097844) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979623499) (lf 1130525563401519142) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 792718202718519322) (lf 131407076245678) (lf 131407076245678)) (lf 14630469643))) (node (node (node (lf 1155085) (lf 83571340296216) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 8265060184905422045248) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 6124985642184786214924) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 7674755353052736733222) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235077) (lf 125357748158536) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244535) (lf 1117019159479009382) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 693635712381304852) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424567) (lf 7453376422963449479230) (lf 3424567) (lf 3424567))) (node (node (lf 1008894837821472912) (lf 8043645201829859950636) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907571876035) (lf 1130525562596212762) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726957799) (lf 792726996127137814) (lf 135805726957799) (lf 135805726957799)) (lf 3441003)) (node (node (lf 837765199746654346) (lf 8412553067204515938358) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436448843) (lf 1130511270421233712) (lf 5436448843) (lf 5436448843)) (node (lf 2023651) (lf 7453223284083444187168) (lf 2023651) (lf 2023651)) (lf 105557411659787)))) (node (node (node (node (lf 1204363) (lf 102263910547514) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 8265096208204882935862) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1130511271360757822) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 1044942876427452448) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 14630469684) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 918844283602698312) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134154714382484) (lf 7453178237092054122508) (lf 134154714382484) (lf 134154714382484)) (node (lf 3178773) (lf 999892582073565226) (lf 3178773) (lf 3178773))) (node (node (lf 101165808427156) (lf 123159932829786) (lf 101165808427156) (lf 101165808427156)) (node (lf 864796144030826654) (lf 1130525561656688652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510288929) (lf 747678907909849108) (lf 6510288929) (lf 6510288929)) (node (lf 3227973) (lf 1044957172628963398) (lf 3227973) (lf 3227973))) (node (node (lf 6778298403) (lf 9150566939844758159404) (lf 6778298403) (lf 6778298403)) (node (lf 12027736546106405347334) (lf 1130494776941264932) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108541542600) (lf 936853181466918934) (lf 128108541542600) (lf 128108541542600)) (lf 3187075))) (node (node (node (lf 1351813) (lf 119856968712216) (lf 1351813) (lf 1351813)) (node (lf 7449468971) (lf 8265006138411358617658) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 134703462678598) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521933496) (lf 7305703376888051138596) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187981) (lf 12214681654) (lf 1187981) (lf 1187981)) (node (lf 136902151184537) (lf 981896877409255500) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332287234073) (lf 7453277316283856453644) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178785) (lf 8781541988576371720240) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 15436071014) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 137999446966294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 1044943975133790228) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 125355869642884) (lf 900825483422728244) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 134705745002532) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960527) (lf 7453205266386399789082) (lf 7449960527) (lf 7449960527)) (lf 425991))) (node (node (node (lf 13422952580) (lf 1026904284635496472) (lf 13422952580) (lf 13422952580)) (node (lf 401455) (lf 1008908578226700346) (lf 401455) (lf 401455)) (node (lf 123709085556937) (lf 138003608223832) (lf 123709085556937) (lf 123709085556937)) (node (lf 1720444884563640382) (lf 855785095410728998) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1117009264277127252) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 1044946173620207628) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 909835988728627270) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293657) (lf 8043600165833586163756) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 1130491477735243802) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 909815090625380374) (lf 130307497435301) (lf 130307497435301)) (lf 3514795)) (node (node (lf 19864616998) (lf 1035944469373550644) (lf 19864616998) (lf 19864616998)) (node (lf 99740291179273090748661770) (lf 1130500274902138922) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 24696717360) (lf 7453340374375221149722) (lf 24696717360) (lf 24696717360)) (lf 868363))) (node (node (node (lf 81000834017446539126980612) (lf 105564659515436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 954868681233039424) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 7010429357724455305228) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 7453277332776530870314) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 13422805064) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956087) (lf 1130484879725854732) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357932668928030) (lf 720657310145576980) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440955) (lf 1044946176975650878) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 864785694911365164) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 1130494776672829472) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 101166881308694) (lf 128108608413863) (lf 128108608413863)) (lf 3375473)) (node (node (lf 26941055131685) (lf 7379562420672666271798) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996941) (lf 134701986283568) (lf 5167996941) (lf 5167996941)) (node (lf 2056403) (lf 7453232291282698944544) (lf 2056403) (lf 2056403)) (lf 136348770959412))))))
set_option maxRecDepth 524288 in
private def p30281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9c0e750138efa1aea4cec1ff0ce63fdc6074673847e01ac32184270b5226740f586d90ce61a5404c80b916be136c5cb50038c96192412a806f1fe6089c3228321054e213c0434b43804a3ff401486430156055c1f88b4916862cec5a88b5703fe16a426d899c909f192c3238645013a03044274ff38c8a06440fd4fe18646058a0f3c1e7203217fc2fa8c6d0076017c59cc3c909551fce0a081028cdf095415943bf8b2a06f20f3c1e701463fca0f3cb23077e40548078b9d0166092c033864b0c92406c5f8822d20263fcc0ab815318d22d745bd81e7021a043c59c41e781b6013c3f98fe12006026411d8bdb039e0a6408186a90d5619bc33986bf0d6e0594092812309f2079c4a14ff3877e405412586451fe52ce659c80491f29404e1df9015049619148098ff39fe60c72809cb23077e40548078b9d004a3ff45bd901b17e2192c324822d03122f6c11d8051005202cc7f080670c8602ac0ab83f118d22d7462787f301b6136c809501d8f421ada80dcb23077e40548078b9d01663f84125806703fa1914321820d03f62f04012802900623ff45bd807b0d0e19bc35a901b063a02ac0ab83f118d22d7462780db09b6049280dc3bf1fe6405632586490c8a08ac117807304a2405280cc3bf0c961924322809b013a027c18e8271017e08ac80bc22f202b062c0fd47258f3e1c92809c12501321adc808c7a10d29403e0a7864504964036199831c877f0efc60e500b8d7e0592801c0db009e400a4d6c64b0c8e19144d65009864610640b18ffb81323f7e7ef86be877f19147fd83bf180e0cbc18e809d04e53ffe322814f06620c721dfcff117e20efc0ff8bc104023ffc591500781b6401604c90038d2e400633b86ad02093ffe022806f017e021a7fec1531f953fee1df8ff117e2027c052824b180e07fc1008bc116463fe602280869fef046c02d4fed8d5e1df43654fdd8d821a863d086a0877f3fdc60e832f180e3f741df864503722f040ec8bdb1fda0a9c1904ff79fba191418e8fed877e09541258bdb180e07640dc8bc09fbb190c2ff85f502ae054c6348fdd1fd93fd61e384a49fe70cbc60e4ff18c8a06fe03981be9fdf101c1f64f7d80ea3df233ec67d0d993fb66278feb9f2212ba7f4c11d1fcf00ec02d4fe58f521dd63d18774837f09440fb41b98372006c0df4fe38c8a190c098c07102613f8609d8b5c9fbf1e7c3494fdd96f6190c7edc4db110d3f1e02180868fe7190c2148425188e3e4462743bf877e3f5c17a868500be3f1c3f94fd98c8a0c840ab85ff1ec13f5e3228fd5813a3f4e04f83209fa309547e7c189039d3f2612a8c67831207423c2c7ad0bba1a063408784987313d429849ad813e0324427c34706391a1632485fd0bda00fc0208566877f31b43428fc90fe6319c32385f50bda3ebc31e82bd0b262d741df8973109e09ac0898c07173a092c7b443bf98ce0efc62d83b70772311c61c83531f890efe63386490bfa17b44d68c47077e3f142b38fcd803a00a40db49ad876a30e44c7c0411eb51a167e489ad05ea1fcc2ff85f5131e176c3bf86850f4a198c4d5c4f50951263e4c28c670c92190c22283b7077211446238c39131e3e440208413133f02fc02f47f38c863f343f98599132e13ac4cf47f38c92191c32185fd0bea17b42b0863907020ddc4d5899f0fe6263c1f783d7189d3f362ff85ed070612627e5c6450c8604d603881349f930bd47e3c8911e93184c7a44fc58bfe17d47e1c3af087a12a218dc5ff0bea12aa18cc31b01520c6237cc60f06fe1262341c6830df13f0616b86fb0d0a1e443174fa19f421bea7dfc193032a18227dec60b1f77165c31c4fb99f4e3ec67d887a49f6f184c3304fb58f263ece3d186ec8cff1e5433f8713064d3ec634287910c613ebe311860b0cce0aec31e4fad8c2618c27d5c18f00553ea6342870e9f4f186c3304fa582be0ca237ac7a70de91bbe37783290cfe1c4a7d1c7a51f431e9c3754f9f84fe0a4a7cec67f0dee0a7a2a3c5470c113e6e3cb86ee8a8f009401385469f33093c0fa446d8b660e24207446588ca02842364f978032009c1c84f958192016a7c9c0df01f13d8e1ad8f629f2301d421b835b07e1190633286409f1f03e401281bc9f1b19942d242e98c8a0bbc1744f8b8c8a0ba27c4c6210c7d3e1e17886589f0b18941d74f83818e045c02e4001800e000c000841d076e0e6c0828f818e563dfe3be86ae8afb0ebc2ba857d0c11063e0c6818f0c11129e31284a7086e0eba7bec43907e13dee31086389ef311040574f778bee180c254417d818e047402d417982fa02740bc4f7587a2017a7b9c60b0c813dc6294843308d53dbe3228a6a9edb032402f4f6b879e017a7b4c0cd067609e27b3c79f0e7d3d9612685d49ec701d421b83e89ec317d425444ad895a17e425345278a4e19627afc4a9094e18941df4f5380ea0d547a943bf88620efc7aec353075d3d462188f509eb7032c1e6805e9eb3054429484330a193d5e21883c7075d3d5606583cd00b93d4e202842f07d13d461e3846a9e9f18bc2a68f4d8f261d8e3d187629e9717fc2f884638b6e196222ec45d08c602ba7a4c62f0cbe3d1e3c88f458f4e1e927a1c0e5025d3d0630185f90b1e162c12b81ce9e7f185c318447988ee11e40154f3d84ce177a79dc28305ee0b5279cc191049e075a79bc1c303b5) (ReplayFast.packedGroup 6 0x2a4c04c46ed8f461bb2843c2630655421617c8326a0ff192c3248645045e08b412381faa0831914820504f8f521bf63d186fc964b13ac0784a33a0521b0a430c77d0db919de519867716ce2184592803d00b6027c065904f16e617645bd4a3390c22c9408d8b688cef218459286770c8618042fa86470bfe00f4064805f00b6046c08b82b114660c4483f8b7709560e941e38b3ea107033413c4a338bea19142ff824b14660c7283ec6df0eb21a3a7d4c0b104f1030e061821b04e521864308b69023a3ea281bc24904f13ea681b8b690cee218415c8645114e23a44a188d505020be47d4503796be19dc4308b690572191445388e911aa0c9481b8b6b03b20a9c5b1507b80de030c10d8ff8a0eb05c42994b758f2a1c4a430c86101d217b42ff849b0df521864308b3b02222dd2820c191049e07ea7f1c8a70df7211c07589188cef1bec33b88bf0606250a7ecc50d087a12aa434c8691fc53ed612481ce9ec31bc4369c7870da530a62fa85ff09492a4e3be8698936f0a044db8292946b3ed41494a05813a213a4f7c24d20b926de37987190f3a412a4b1c2491f9d21a62ff81551ec119de33b86fb8c8a235233bc9ef0cee067481b89b68cef21a4322907b13de1bec33b815306420944502832f0c96192411389b712c60a040d190408cef281419783311fae202451a8b671fb2094412a825916ca19dc0c281d915262d82519c15709511bee4f789b713de0a0416b86fb0f4e1e446149075146530a68258a3490d3302c4f789b7169a41ec4f78a05146a0a0416b86fb0f4e1bac3c88293209628cc15f8869022230a2825c6130c5d40060f58fc1a0021b6a59fc5330a192a4e0f38b5f16ce2d9405c8b3f007e412c0fe8201010e2c0a33bc677178927be4f7907f1f4e1ea43d186fd20c127be14189ef15f6185c7e049ef850641ec549864505ae1bec3d386eb20fa302c5b481530642095412589ef17922fcc0ec8290a0fb17b42ff82bf13de21dc14980e901d6126c56e507ba0fa0a0c83d50818c2e18ba83fc5f50bfe26aa83ec9b7050241ee16b86fb0f4e1c3c83cc26b064d1e563cb8794a0ef1a6c04c47498f461d2283ac5ed0bea191c31e5073821e0a4a838c281052541be14082d6a0d307ec5f14f6f8646191483590691edd41b63228a4120d741ac17b8303152541ae51a82f914093ea616b83271f521bea834c2ff13f1419e1408290a0cb308c2138c2ea0c7054c190506185060c0c16b505f81823f1a82ec4350ba51e963d387a51f6d416e5b285a916e126b604e80c71359416622085d2a0af10d4057504f807a413a82ac0bf0351414e12c85d2a0a306240db504f80b602842e9504d8156174a59fc137167e267608e899ca06f0a048204b3fa06e2cec09c8b3ea09708d4028806b0b7a1714824c1eb1747026480886d88daf1e7c36b4b0997462c245875047817e016a822c5d918913ff63218be91f222f9a5eac78f0d912e8e10282011745267619880c702e919de0d6899d17aa079c3218b450cee04ec0a48b7f17ae3d647f4c5d917a12676322806500d201ac5b18bc302a626725eac0b101723fa45bf4677835a2d147fe804f03ce411411c864501321a5c33b86ad17aa2dfc19883190532409a5ead04702262f52823cffd020b013c08250458c86109c2158bcf1f222f32813c04f204d3fa605a8fe916153ff606980db1ff9410e05e8098a0830a447d082d6a07f1e9c37d503d8ada31127fecffd16c540ee0558320a0730a447dacfb50c5d40de09d814116bd2c260ff8b089f0700f47c15035946a170c51746ed8dda0a42819cbcf0ada30ea344c7a10d1140c67a28760a05f1e8436c502d8272026403e902b8d261e7c34341a980de06a280fc5bd127d40663228a690b7a299a596c42f16593ffe213842b18753fc634b80989fdf17645f54fcb81320e7434b8b858f1e1ca25a5c05100a62f32596c06f0c863fba58ac34f074126767e58251004a07ea339c643084e10ac5fd8f9117f106b60d690151fe2079c3398be103ce06b433982550c96191c322806b133a2c541a38319063a0a6404e813702ae054c5a58b85203e0434087805b007a2cb2597cb6f1f222dc258ac99d03ce06b4339901504aa19140a7832105322cbc58a4b43807e3dd2597cb4b165e050406d804f016a080411f806b16863ffc0578419204d3ffe0678fdb8bb230425a1c0750fe216a46074b2f9fc62da24cec1e7035a19cc5f9484f807a016a339d0151fe209543228643054e3ffc7eb8321039e028c055813702ae054c00d802902fe06241f8884f0ce62d9c5898ba717be300c5fd84db0406221a339c04f12a62d0c4ce867303fe0804584499d8472013c5da8b8f16e2312c05c842d133a401c0878b2e9687190c5878ba316ca2fa45f782051fb5213e0518ff116862d1a0d6c255035a062480c884ea007400c04c4c1b98360262814c78f0d59407e11c8b4b170a2da402780db0172040c80f90038d5a1e3c34b4c1b8d323dfc081484f84aa213c0d68189008a074460d81892005409e04c8697204b19dc356810aa04717645b95003877e017a4a9c06900d62d920d6c1ad12a53f1e0378fc69fe71e7c35449538076400a0d6c64b0c9209540378ff3044e02740d4c03b010d06960d281ad0352254a803c04f200d4086086805aa03f2d2c60b804f085a026280dc2552033)) (q (ReplayFast.packedGroup 6 0x308c61780c90b52302c40084431006143429983c700be00fc01d822d175a2c5c101888c90070e6432190e11249110e21e84429003032419d86cd823a05d203cc6010bea0adc896864505a201e45e78b51189e01440c280db053627f44fc85c70d9a071a03cc2d10c0217d415b912d0c861914064807909aa296c89985a905362f6a1edc4db21ca0a6c5eb407985a2190c3228801100627cc4fc83d9226616a41ed80db17b60614880810b0d5e1df433c86dd002a07a4016807903fa021c59149ef915a0bfc46248138c8a0a6c5a78b5d2266299a404c80515c218042fa82b7225a190c5f18be917862d1c5f880c90536109c4038399101244044098f59078e2e040598b0f105300ec02f4813819219245f580b7161e00ec409840f0786017a409c03b102301bc06480889013190c5f78ffd0cb6289a403c6430bfa17d45f385912262135451248058c0217d415b8649049a27bc403867716d62dc45b18b3b16e6032414d8ae9087e02bc0378805225d201e4f7824d0c0217d415b86430c8e19244038ae9073210fc2eb85791012442c286806f082614cc61686430c8a0b44401881f102a206c40982ff07ae43e4408480993de093430085f5056e190c32480c9015e01bc2098809184643846128829162d2026321864505a2200c40a881b102643941eb829b179d201e4f7824d0c0217d415b86430c922f8c5f48bc3168e032414d8ae9087e02bc0378809100e201620983d710092ba62fa85ff220612ba534cc690c8e14c45348c5a95c3416c33b4a638b524062221c443073210c45708c231896313c168865b14c52b86323853115c230ac26a90cc95c3190c26d911314d22e1c617851b0b522b82534c6430c8a0b4452e8a570a362e72221c0a10bfa17d42c8844322922ba46118c4b189e0b4432d8a6895d32ba46158c6905a216a487f4ae989b6452c57485a9185d452e52e8c6ca2930f442cf868500bd451e61280bb170d451601d9046a25b44b411e823b179544b68968be2a287303c8a0c4db182d04a60f4800f030a04a45e784db17ad44fe26d913d8a3613f2352c77d0d4944ee2209108a273106421190bb184144de21d9108a26b0c940b15133a2662d72868cbfb17be16a460350bda17a43445ef51338b522d1a898cbf10ada2f0a897c6430c9201c403780751606104c4148b70a25b09045e14b57828e052c5ab4ae9979630bc32185fd0bea1644610856d15d143d622090f4a16f0adc501d0b7140544ae1928a028ce719cc603512987e611a27f7d0cf1fde079a528ca5117e1444e8899129225644b48978a5d219944be612843118412976321864505a2196c52e512da252316c2188c46a2572fac2188be6a25310d421f8c3ca19b190c3228c4117de31a47c882d1219a312a414c3f91051449e5198168a24b050c0a08b4ca247050c0a28c2aa2431c9c39bc7a10e6d447e0398247015d0fb603a83eca23b2f0c1088b0aa2372c5c1088be2a2331aa43cf900aa22f190c1f8c07507e1406632290190b8629aa7f7c23904862f12528cfef17bd2936324807707f2104c3228a4f14a2171c52651158b5227e2889c433087a30f2888c249015d443e5f88211164542ee12b90baa203050c0349100a21b02840568276a217190c323843d0a1a02bc06880cd0a65442612b85d2a20f08dc1208bc4a20b11040a1806921d62f0c8808b46a207110484f510181b60a6c81350ff97ae31a42fe85f50c8a31042c88a678ada299a108c247042143f62de85c3127530be0f38c2ea1f7250c2dd893ea1f30cec60750f7814209e2534cc4f0bfa17d43228591206629a2531cc490c8e19142988b8f0a36298a87ac5f50bfe10fc25750f3963608ac878c20121a543be322807304a607ec014864308760fc2876c43521d7094c2e94b2d97de2c3c5f584db165a2fa2873cb5d21ce30ba874cb4f17ce3084873c0db05a204a234ec69d013143965ab84db16a1438e3c78674a1c3190c6108c2b1f22136c6114ffd9ffa136c5f750df83fa09da86ec09d015209da86dd0db16ad416e82d8b7a87c316a41f050d78b52435a009c23d05a20044009812907b607ba86dc0db024543660ff8970a1af135452d4fff9ffe311c2118c4ea1ab1a4c04c50d3864a0b444b350d1a17a08dc5f14b2f8c8610942148b2e980b30142bc8bf8a19f433c12182451795433e5ed8241185d43362d48a5aa19705440ab8b868f1b1e8c3c685e88d9b1b343ac86b1021543265bb815116bd42de3218645216e0bdc17f8a5c9407190c3228a0315120c0c51e50c78b7a28c2862c2d1060d430e05590c18152174a834c0a9014619140bf818520d142fe5f89097178142f611e823317e942ee2c385d6a1730c8c13c50b78c86191451382f913e542d63be87089fbf02647ef8168a1670274858c0a904f142be2128098a15b036c0a0806b05a20a6c0919093215740a435c50a99ede2902808c349083a005404c90110ce1429e34d81e9214b1d6436f50a3a1462dea84bc18b212d428e1688bf08e3f1e3c38f50a1831608aa397c70d0e5d08460378645042207da84fc24d0ba540ae8158098a13b062c0db509b8d2a02627b3c09908b23d9c349509997be0b445fa504180e6410284bc64500e608340fc50958312406a849c0db0205424616881e8a11f092c18e508d80d607a2845d04b03b6422636987989527) (ReplayFast.packedGroup 6 0x104c58583f9040225aa0acc21117860b4403c8bc50c96190c323864506862dfc1928a3d09b605645eb421180f2441c0a1806900a208445178a67007629241688185160207f453481e902fa1b7c3ac869b1822106c8214b01818e06a2574c58f0b9d29a60be8bf29493441c5ef8beb017a2922533c643220e192c32486450456104c53382d114d22ff458e820112de25b41eb896a94d3106c5348b13017a2b1e8808b0094d3106c1688645016e0fe4880896b04022d22533d10717be2c3c5f580b51493106c8824a2f80a2441c0a18989145e0b440c28a6718aa106c5244a67931200ec26d8a4d82fa2852524c0c700d2300c05e882990520262517c03b17de136c50a89fd823a411a4c4c64b0c861924322822b082626241688a1913fa2ff462a820109b625b250cc64b0c9208ac321864516262c7c26d896d1612285450bc03f02f9285632586010bea191c157833f140527f6321864507f225ac524820109b6300a4c4c64b0c9208ac32186010bea19145ef8b0f17de2fac26d83f91312292455f8b09060600fc0be82af1429084603c91070c96190c32383430422056405f8051028601a440282d1030a201c414c6950f421b640f4880983fa06a2403c80717fa2e4462a80b9215d201e20d8099017a02ec5c148058c8e14c43218bdf17022fbc5f58803864a136c28d8a848423191c32580790686190c324841302b2190c322821105a2201c1d2c4db11990846323853117be2c3c5c08bef17d60fe4192851b14ed05662208b3e80f317d432285ff00f2028c054813702b22dac5b88b6300da014412090c315c22dec84b821103ee07ec2138b61160607f400d8031074a110c05989ab21910e961fe83f916da3d6c5b9415980f202a40518645074a200c0ac8be3158e07ea0acc8031012419461790cf00f22f2c8348c23074a04dc04e86010bea16a415b8159219620141e3882900a201a458b80b301321a543d086d900be07ac01f82031759201603c8803074a2f2c6118809185e16a430085f5056e05640a89065219e41a40288069026e02ac04e80a30bfa19248a380990d2a1e8436c81eb03fa201401d808b1002103c2c6835313e30f0c1d74805984a308c3248b1708260fe4485415982b2302c08e833b0581200e1d280790152028c30085f50c8a20244018bcf056e2d4414d89f117d207ec4028c4c93e3313c32282d113fa16f44fc480390120e9403c80a9014617f42fa8645142e07ec01489f10c8a01e405480a3142e07ec10881e30c0217d415b8809074a17f43248413100a16346368a19145e200c14d8bd1149a4472517c30321f5285e4048a16944f16a48544a1b80a242b250bc6010bea0adc3228a1705a2286c512c5a911a9286e3228bdb16ba0a6c4564a178c862f0c5a3829b09aa22da4f8c8050b1a3d5a409c4db14ba29a2404d0c300f1200e3228b5310062c02403c645163e3154401c3f911910e96034807901562d2c84f8fff074a308c5e58c2f184241a41a7856d169a036c40185a917c6446c84b8bad0062289a401c5f5179602ac84f8c2f184215b42fe859112750e962fa80790156427c2fe85910c0220241d280790156427c2fa85fd0b222d2c034809d0152028c3008645056e30a40a889f1100e078c84b81f703f607f40bf8813142e2f345a28b7f223a2e7c1a780db006202cc00a880300f5285e14d914916b5204e409914917b1204e45e91492079201e2fa85fd0b22201c8a4881317b127c62fa85fd0b22452463643a58bea01e4055909f0bfa164430083a510132f3c6279033056e2d4414d90c7145d0e9603c80ab213e433c2fa85fd0b2204dc32186010c8a0adc6148151074a01dc1088809100e204c88e82d121ad204e14d881305a22d1a403c645100e0b4488a48099ffe01a45ed8b5d18b62e7414d80db0176409a1d2c5f50bfa16447ff8b4b0c92104c1d2880917a22c2c1fc8a4d11660c0c48748098c92104c5128a1b142d0e963228bdb16ba316c59183a505360fe416889f0874b01a462d910f217e2e741fc80b7006240b203cc64500f201cc12381fb074a20244028b78901301e40398247074a0324057880916f62d8c5b88b6b042218042fe85f50c9216445b7856d056e2cec14d8a171462104c32d843316ed0e96322807900e6091c0fd83a514ce2b1e4028c2c94cf01e40f183a52236425c5d68031179601444049065185e308c034864500e6091c0fd817f18420d3c2b68b4d01b6289e00a86710f421c9c58a4a19942e16ec81a48058192006c400c3c900bd0e9603c80730c8a091c0fd88010036032405783a500bd200640490cf00f201cc12382110c0217d47ff82b7185227cc4008bcf16a2312458d80b7220120063248211082601cc84b82470c8a07dc0fe81fb00d217d42fe85911ffe2d2c0bf81e3100a2864512911d17a22e7c1fc80b700622f24816880116fd2896324841305362d4c5808b4f07f229342b68303158d286610881e3142e286c88e8a1917a1285e3218a171449286e2b68c3d163228661fc8a190b8e286a50bca2f07ae285a402c06916ba316c88790bf188e036c40249f381a210cc057480980f243d412385d2900b0d3c01883f9016e01fc00a8803a1c61a2a221d02b00fd01e603c8443224a2b82221c44316d6440c5ab4443a206448a03cc9530c96190c3238649100a2b84404831b00f2))) (q (q (ReplayFast.packedGroup 6 0x14411a8c2b084a026434c877d0eae136c89e8c24825301e4321815912de04a47ac81e917f6411462741e982b201e4321896f02523d640f484f909f63f6c4b78a1909f113ee50c8bf289f301e40ac896f0252190c7ac84f903d218042fa84fb055e2f8434dc64505a2289a27dc151018e1b320f4d107028601a46038bdb18b6014420d80bd01321a543d086d903d2286460e41e9818e01a45f890a3030a07a40fe820103522c8a27cc6470c960cfc50c86470c960cfc27c86431eb213ec7f486431eb2285c4b544fb84b605442fe85f50c8a434484c80c7103602bc80c843d0b2113e64c48c06825325bc0ac80790252313c625865b09f2286460744f99476285c60741298d3625bc09484fb1432305a094c07902b225bc40a895f0c86191427c8bd717de28bc16885a9105204a452d44f980f2136c27c8a14902b300c40a84db143228524afcc0717b631a426d8a15142e257a34dc96f00f2192c323833f14122f3c5fd8a170d3528ee5da8bfb0c9619243228be9044e0b4486c4a098c8e01e4325833f12de28645044989942e262250cc0730c8a031c08e8a1700b6006c01d907f03f1282632380790c9613e419f49fd844e06a227cc96f101a13e44b74815978a2f7c40a8a2e92df056403c864b0c0217d4323834312de2f3c5fd8c4f171e0c9415b8b5120da0a6c2de8a0892df191c3258079068618042fa82b712dd26264af8bda92df1354501496d8c86191451e8a4109b616a4634496b8bb207645dc495f83b22f02401c4d511c107de039864b0c92191480b81f689f718042fa8a6682b301e432586490c8a0564039825303ee07ec00d818b045e13ec4af880313fa303a4afc15904a64132401c6490c9601e40ac807304a619140fb81fb031608bc27d80c1003602bc22089fd2282285227dc1590c8a094c03981fb031601e427d8bcf17f61a6e0ec8bb489f701e40ac8253209a1924325807304a619140fb81fb031608bc27d8441017e02ba27dc6470c960d0c32184fb017e02bc21a85310d362f445bf880317ad1a6e323864b068618042fa82b71406136c0ec8bbc89f7190c32386451706300c05f84db015e10d42988bfd0a362a1452b82f915c50566861815889f301e427c8829102a262227cc64b0c9208ac30085f5056e190c5ef8bc317de2d1c26d829b142a257c50b8b0882bb0f1c02f415980f2441c0a1806902b22f3c5f48051030a0b440ae8447007605f4607444797d22fec32586430c9219141158b1b040202d44b681e912e21b643d08695013213ec6258f591892104c20e896b1876111c2008969078630c20aecbe905a22fec32586430c8e0d0c5c7832502ba02fc01d83d508821434299805f07b717f42fa83c707a22ba21eac6430c8a28f45228647189613e42978a3e82bb2fa45fd864b0c921914879415980f2190c0ac815d1eb21a6c40a882900762934094c81505a2033c3218f59220e050c03484db17ae014409487a10d2a1c141ea809904d2190c7ac814307b50f563218f5918be17b432285ff08460f641ea8c41149e0f1c2058f83186a1274599849114a904a603486b70db22024094482985a201e4883814300d2192c32186490c8a08ac50c8201016a25b43f5896f09b60f645eb8099030a429a40ac2d1019e190c7ac864b0c9219142ff8c0309b6285440a811d142e089c5d3896d04062c4c01d808b20be01747aa86f916562fdc600849114a51a6e3218f59220e050c5ef8bc317de014421284db142a1a6c406c03b02f91a6e08e86431eb22fbc0678069161e02d404c86990efa1d5c0bb850f09f905760ac843500f2441c0a180690c96190c3238645068605745e18bc516fe0b4419280b9101a290451e83d909b602645eb86930a1a1e7c28786bf02cd0576323864b00f20d0c0ac8435220e190c0288a490a1a143c34d80c515260b440ae803b16022c0c5ca8ac7105209a421a864514820f5c51d840b08be2e242e78a39076a2e6c2bc8b8a960719141928a4107ae28ec22f805e82bb01e40ac80511492441c323864b068610d4321850d0a1e1a6c54982d1018a2e0c6008b01158e20a4581815d215a2d22581c4350c8a29041eb8a3b0816117c5fb85cf14720ed46024ac78c0217d432283d914820adc7b74829830a0b44028814300d220a2549c643086a143428786470c960d0c883864517be2e0419280b916022a4c52083d922092a4e0a180690c0217d40b386c50efa1a6404c83d9056e41aa34dc051028601a432586490c8a08ac54982d1030a2c0c34d8ac7160a080405a896f03d20f645d14ac785a21a6c32283250172434c520820107b22b1a581c2d10c8619145c18b130166235446683d922022d22549c14300d2190c5ef8b0f170202d4192816711d2238436283d9152529a634c809894930144323864b00f20d0c883814300d219141088a4905a229a458184db172e0c9405c8a4107b2026434c877d0e120f6e1ed90c49607191c3258343160318042fa90b694d318042fa8c0314cf136c85b4a4980ee191c3258343088a18042fa8bdf17022cb41d2c2b72255084632586490c8a08ac10882d1074a1a6c26d8b9721e22c7a34dc6430c8a28f44b6832504022c121d2c6430c8a0e9460142118c862f7c5c08bef064a136c470415980f208445e182d102b21a6c01d817d17911a6e5e28bc317a2192c32486450456) (ReplayFast.packedGroup 6 0x1abc3cf877d0d7e1a643848e0101720c9404c8169089a017c74c83d11d251c260be8e8484d309a43848d548e1700ec05f90208e130a6c0a38185007602fc11b86bb1b7e1c243c787071bb11c2603580bf0db620240f5470780a21ab40ac8ff719e91aee01d86b782fa3762134c18500d608dc0a182d103de1b6c36c878f0f421ab436087050d6e02e435d829b04d2431235dc03b1b1e05f46af46b7807602fc81081430d6a363c40691351abd1ad60a180510536424a342c6851b991a6e06d8697809e3f02342c03b017e40846ba80db009e050c72c82d1017e08dc7e0806b00de07bc0f6818303fa3fe4719467781b6111e0f790250db50f861eb81ee87b7143423d84e487af218435d43458eb21c2a19ec3450ca20cf21ead0fd12850e9e386873c874b00fc7ca42118d0e07a63cf86b482b30354087810282530ae413c4079878e12aa009c86900f241040098ae104ae17442bd8b788027004c605801300f204a40ac8bf5018e41045f18c230c96192408e8a1700b62eb4113803b008207fc58b83a7183d056606390410c96192410883a5045a00ec02d811d1815004e1ea812900f218042fa801302b20ac40f483d7183907a612b86010bea0ac450190592285056606385ed0bea191c08e806302f205d416581510c720f4429540138252031c1ea82d100f241040f490bd0286254c32586470c921914191833f023a285c031805b044e006c01d8159088e0a64862870b0e121d643be86bd0e761b740098bfb161221f2009c1430c860f6c0098f590cee13541f090e6888f17b42fa8647058e3eec0e943db85a2050c86d84db14ba439a0acc0790252031c32381e90c960cfc08e805b0d0a00ec00d8063076219248208a17044e0c8c1ea82d1217a050c4a9825702b207440e783db0ad60a6482c90c50e0e1c2c384878f0eb21df439486bd0dba436c34b8bb50306111a34bc1430026109426d839d21d10f560948079208207a45f080c717d22f7c3258649023a285c02d8227007601045878b0917ca0e9e20a83fd110507a609480792082192c30085f50c9203341ea81e904220e94116803b00b604741588c1d074e0f5e34d8c0e874f01e409490410c0217d432582110c920e94116803b019a016c08e82b10492075402f806f02d644441d3831a874b0334124827683d304a4066807920820e9401d81e8874b01e4094904104220334124864b0c920f5c1d24211942e08421ebc079208204a419d8be087ab01e40ac831a874b08b413942118c0217d4158896283d3016c08e8be0825301e482089530c961924094821118462fd45f183a5185e16a40f480cb07aa017c01f803b044e2c2444643d587a230b20f4c211184601e48208953025207a41d2c25720ba44e45c3813917ea02e482090bd02b2308402980990d321df43ab8c252212110489f8c2a8423191c3258129068601e4820864504222fec5c78be9064a0b445228a4107aa44ec2de8c4e842304a403c83d701961a5c16883a502ba01e409486470c960d0c10883d70d2e0b441d286b705a20e9406590410c9617b42fe86491eb6017c1e8856113fa1b360c481bc8d6f192c820864904560b4406585ed0bfa17d47ad805f07a2162c2b081bb14c6192c324822b0c8a301c5ce8b0921a506ee0c481ba8d2f191c325834320822f7c5c083250c86200a33bc41b084e316a1ebc0790252191c32583432082084452882d1074a0f5c322867700be0c6c1e48a2518d919de3218647013a028459f43d7900a204c1688c03172e0c944b6421180f2095c82e8210874b190c32486450076010420a88cd11aa0f5c464421180f2056412b81290c8e192c1a18143208242f44a99109014211041088805074a00ec40386950d2e1e843c786b70db21ca400985d1208205641d2856b0af619dc1d8805e8cef19dc1ce8c44825301e406482492082192c2fa86470c9217fc13c8277068204a4116803b1fce017c15c81d50d270ea425546778846106c61e43db8c8a014c40c87eb034e2eca1ecc0990d321df43ab84fc874b191c298864500a62f9c6208c3d17160b4428d881682b310fc85d4129807e3e5415c896280f30564094807916c62da45b38a1703b22d820acc12916c62dc403c8b6b220e2d9c325864706862d7c0ac83a507b62dec8118b66874b2dac5b186770c0217d434983d907491a4e05c813d00a201b404c86970f1e1ca422085cf16f215ac2bc8b1516dd056603c812916d6191c325834316c6441c5b38b5f01722dc4036813d00a22ddc59780990d261e7c35f832502b20f6e06581d916c22d0c5bc415996ee2d7c05c8b710cee190c323864916e614c428d8a8502d20f5c0868a77228a104a094c079025205645e583db181513e60208f5487b72fd450b81d9175905660948079184601a45c3813902b241946168bf5170e02e45e58051046a026434a87a10db230bc0f480cb07a213e402f8be3002e0f6a27cc235030a16a40f581fd040206a458b43db8196192c324864507a22d0c02f801b007608bc0fc41e9985e2fd42ec8c2482b32fd45e5815903d2032c1ed84f88baf094c2eb43db88820f6a27dc03f00bd13e60ec805f007e2eb20f4c4412182190c3238b3e82b3191c32583431856136c0ac90ed17ea09ac5f180cb0c96190c3248645147a2a1c0f28977044e2d0c6164159970e04e40348bf50172)) (q (ReplayFast.packedGroup 6 0xc8c18b42b5817232d410081391a36035c017807b0d161a1c35181e90569113603780bf089a451240cc55d03711e9e1a983948f47044c73c47298062060c36bc07b20fa07aa226c10d017204e4119806b1aea013c06d86d71c6613ec22690048daf08cc0ff81830d331a5c0f5444d889a055c73d841f0d311ade1198269196a080405a86b68d9301ec345902902091ade2318d1b005e01ec34386d703d6060c7198a171cc90d661ac83570c111ab619880c10d0b053c0ba46779fe604122e2c6f50dd509a64068e6481331a1413480991d62375473f8cbf047a0b440a1818503de1b7485290130d1e171470380b3024e0f8400186b68b8b3ac40c287a11a56118e0638117109d026613486850cee02647448cb71c0237446bc80b50d91026633b8685046a09a40288099053201ac0c286ad0db61b748528bd5216a071c0ec856b08c6377c6df8c9f1b8a37b419280b3027a1d5c18590771bd2171420c841d1bde17546f2809f0d970f2427d44638d0a026414c8185046a09a435686db0dba42d481486770d96118c70a8d9d0fe6044c77e4463816a080423146cb994a333419288188d5b07ac3948201193d19de342867703b21ab471a46b789da01f2354c6cb1efe042a33bc68501320ab433b8ddf0d6e355233bc6a903b2285c33b8d6e8e5307bc0f582d10402333215acb25024909a634282b504d23ac47038dd51cfe08f4168818503de1b7480987291a56451408d8ea88f43035c1f042698d0a08d415a803b017e014404c829904d236747448ddf1c2a050406d806b017207648a2805f1ca23bfc08687570792040c77d8ef71efe107453442b5807602640be82ad855a17ec15a468581320a646e68e711cb23974168823d02861a1465a820103da1b6c8148d750f3f036c08547978dba42d418346859ce21a1472e478f82923f02231c23d08c5110e03384428f1702cc81644a7894e12a21f0c23d07c11e1e03590908efb182c7c4477980923e3a0acc13b02b11dce0648fe68ee301240db412380d2048a03fc06700fd07ae03581ea824b01a4092439d80a60e7203dc06700f50f7e03683de8737014c1cd43a180a60e821cfc053073d049e0348126838f01440e3410b809e042a083c04f020d042602781088207013c08143dd80da0f7203ec06700f90206033808083df01ac0f741ed80d607b23b7c60b1ef51d963cb876e8e631e5c39846f78f2e1bda368c7970da11d7e3cb87648dcb1e8c37246758f1e19d23a6c78f0e991a8e3c786a28e6b1e7c86a466d8f3e19b238cc79f0e691c5e38c87168e071c6438146f38e321bca374c7190dd11b5638c86d48ebb1d7c3ae476b8f0e1de23b3c7870ee11cce3c387328eb71e1c3b345e98f4e17a23a9c7a70ee51d3e3d3876a8e1b1c343ad47478e1a1d4a3a2c70d0e891c8e386872288e31df4238471d8efa1d3a362c77d0d8919c63d086708cf71e8438e45e98f1617a2238c74708e1005633d80148cf319e400a46758cea0052338c671002919b6336801490330b440a1823d060d1fce06d804f0fe51ca609c8728902f053c4ce48158c3e3ef2409c0731f3119063058640901301247c94807809a3daa402c0cb1ea1200e0678f7087d301d41f4408d80de0232045c06f0115158e306856287d701d41f543ef80ea0fba0fdc07303f507ce03981f283eb01cc0fa41f980e607e2172c64505c918e630586388937183c24d44e38c86138a272c64309c9138632184e0811301bc044408780de021a2b0c60d0ac115a630685688acb18342b245678c1a159a24fc60f093d12663078498893b183c24e463b8c1618ea31fc60b0c7d18f6305863c85d7191417542e78c8a0b9a171c64505c51fae0388f42825f01c4097412d80e204b2099c0710265139e32184e68eb300fc7b6475781962d0a226c419015e096473e84210856113239ec5b30cb11cee0fe81b68e5301a406b81228e0f1bc4373c7870dcd1b7e20f84291d260f1c74746d98b6e089a34ac0cb079237a420e8de488c701ac16881ef0dbe1d6434783e1000601ea1f0c06b02860b441f08122888f19a417884628133111c7388eb11bbe3a246ce8051046a01a40a081850d52385405c8707199a08040f586d90dbe1e843ac86950d1e026403d802d006600bc77a8d371daa046c0308f5507863bec20e8ef68e0f377c06d814100d21c2401d80bf20421c1a384c0bf10111c1e0c2823500a24002354c1d90b9b394401f817d1da9111e2e68dd51cba39fc6c3806902860b4406d80510482061414d84468b9b09a435485cd1ba235e465b80b503b238d43568e010d930c94364870582263a52364c1430d6a28cc0b146ad807e1c222e6c23700d606142e68d55192e050c16880b5040207bc36f87590d1e1af403d8003024517360c2806b00a208dc0a3829b0d6e1ca464f8dbf016a080419281eb0db61b643c787a10d5a1b2434a870502b2071c04c830b19ea15ac20c85cd007a37646f78707013e1752394c29b028e0614035823705a207bc36d86d90f1e1e8435687050d6a43140868323064a0b0470746b78cee0764357c6b7007e371233bc29b028e06140358051046e0b4433b46a9846e39646e68d75196a01ac0a182d101b608040f686df0eb21af409146998852113673b83c71ce909a605f803b0d0a09a46e88d792042050c0348051007602fc11b86b50d52) (ReplayFast.packedGroup 6 0x324125827303fa01a403787730076030c08d805f1c66346c6ba8183006a035c027821b012602ec0f58e770db60f1c1e686751cea0d24739421b9aea013c68d80d71cf2092c09c80c900d2289473d815713e60aa473e823f09ee07aa002c2d1047a04e43b9803b0236346c06b83d702fe060c719821b036d000600080051d511b060b2807d0d2f1a243604005800200147424695888227f2154c2591ef10266351868a800b00046ec8695021a00140c28235013208040f590a5016a01ac0288001055204e45229077005a00cc76d84f91dc6107476f83c300c11a560008dd9000a061411a8099040207ac852868f0dba1b1405a806b00a200041548139148a059483b80810066143c20c83f308923b6c77180cb079a119a04cc0011bb20004662870b013103f6795842d1e4d02660008d8f000a0aa43848139046a061434d81ea8003026434b86951cfe205c65f8e5d0476375470380b30d32390436b811b1b0e00040898ec2800300fc02d80cb1d82027c0308a05016604e441480fd00663ad41e18ec300023aea07ec07b00fa07f420081b703723ad4012838301f91b5e65f8e5d0476375470380b30d3234ac01786d7022a3b0a36bce5d047604e40c280d707ae0b4c17a8a3d1fe604146c3469984061ca234ac697013200140288235148202e434c8dd1193e01ac0c2820103d640bc6aa813b213608d46e88c9f030a1b5c67a803d0236016c03086951bd91b5e05c802f0dad1a6634c8a490e0a35e2526cd23022a3a52524c6991af21a6465b8a49005a00bc0198d231d1a046c03083cf1d31292606d8699196e04e405c805105ea076471a8e99007e1d5c7498a490236348c74a852302ca1b0c36086a3205240740778159024609fc8338fa105a9292602d8061013e02741e788291d1a2856200807c9407036c09c806900b225bc74985231406282234cc699021a28540168a49192e00cc0308db3079e36a2524ca15022600b40868cdb0066018479483cf1e1d28560c28235148a325c11a8185148a044c66d4699830a04e403480b9046a01440ec8a15005a1a6464b8201005e00cc0f586dd205e4294362909b0d1e059404084491492046c6d484f91b5d29266a08d450d6f032c7ba4699846a06140ec8a15000604e405c86b704021a6235bc02d0272337c655875719b21adc08d80610792336c0008cd48d6f1d5c66c8003005a04e4642803719a2157466d8001144a335466e86b70942126a50ac0b9148a337c6558c970eae336409c80db19b6148c50a4a4581721b5e10086d69483026452088171b7d290604c82a9102e380251fcff30f4500166e680051cb119de33b8a3d8d3e1afc077816314770a447d98711064d28ce2918164945f07f434c496d831e06f24afc0290725001e003839a8d2f02fc01d895f0d2e39746ea8e7f00a206140349145021a046c6958ec301ae263c02f8eb5078e00dc248896d1d75289e33d83f306dd1a5e4af803b017e026434b8dd1102e380409c805b021a046c6918e951af2035c4b7805e944b146450ac16512ef28cc082496f879a25dc7464697807602fc1198a15030a25bc4068dbf00b6043408d8cf50e12355406a81eb02761a5a4b7ca15030a0144035895f007602fc8a2898f00be043408d83d1078e35147948f1112de3c5a50cc491006e25b250ac0051b99257e05f806f0132257c72e8dd51cfe3b04028823b00d228648a2810d023a381c76181390176285250cc41f1432055c7624a198832108405782591d91257e05f806f0132257c72c8dd11d26014411a8069017a280c8a2810d023a380474a8139142b148c504c7352015280e20f8a0302ae3a5a501c419084202bc12c8e9a92bf00ec05f895f1b9a37a4028818500be05f46df8d5502761c2405e823300d607ac817909b1bda10741e48de492bf08cc035803b017e01bc04c8005055201440c280b9228a043408d895f09ef04e436d86dd205e40a480986c509ee426a4fec2590ba9267624880f093130414855812492ef00dc24880f10cee1a7a27bc139089a035c0b2812509ee25dc0ab8f230a463c9a4bbc419015e09644bb84210a463caa4bbc1051b5d113620c8d41083e10846a18d4702ae113240dc299103525be01b849101ae25b61a486ad81e21a963528678855300140c2823301320764356896d171e2e346528df71c1e389c10080b5007e07ac852868f10c2046c154496d830a118c1198817198a34cc10080b5005e1b5a356c1d9030a0144119806b0d5a37dc7078e27017e00ec8a2805f02361d5c40383c919fa357c7128e1d1c42035c0a0896c8d5b1ab406081d9030a0144119806b1c9a3ba401d846300be1d5c4038d331b1e0f247718edb01ae050476f896d817a00dc80846ad823a1ab21ebc12307ae07ba4b5c43f1eb9257e0f581fd010d254e01f805a90fb0d241ce440d881a022a430cca5045233f23d1c14101b60412114c02f00f50896114865704491ade1a983c1072918d639f8458889b0964057400581321adc0028dfe85531de440480f90aaa038430482a90c6a0b1a002ce65000a1e8c6ba42b5822a39e2002c2330172113465a82010e5238cc01f813900d60ad408d8061140a016c6ba809f0196013c73b882900f6001401981eb1ce640bc1e1909b083a39d2414c0db02721a2c343868d205207a436281030246058c14c82cd1037)))) (q (q (q (ReplayFast.packedGroup 6 0x4340588773018607ba1afc24d015d0b4e054817481df07b40488005000203bc16983d706bd0b4e08680c9109e08ec0c282d2866b34cc70781151dc90b4e08683a501921dcc02d8063002e0f1c1698335103612b2077c001000a03bc0484273821a213a077c273021a03ba139c27306bf36fc67a810f1aa909ce08683a50476061402882730e160f82139c10d074a0324035877300b6005c01682d3066a092c19782730d5e07f40f5902f214a426c347844d10c201ec0878c9683db0244002800108c60d7c08681ed1bb10f8666286991c990d7e1af810d019a2904199868486bf04340f64335999a1a6472842d387c20b4c06b8699190907b606681ec856b0d7c1ae86088123000404883171cc903be064884e8123001468d8091056a37fa048c001000a04341d28e331a3637340c180c90f421af2002c00501de02440588001066a380405980bb196e3a4c22483171d0911266e88d2301ae00ec02f8d7912de3a5219ac00501de02c419a8cb7016e3a4c206ce85023a018c1e88e98866b00144068e84843f092c19789f2811f10c41d7400581de02c40028001011e087c6ef8335193e02cc2244335807602c435d8dbf017637a47ba8dec843f02c410f8c9f016e02cc6f48dbf1bb2047403183d11bd9087e35d8676811f03bc0028001011e173410f831708c62812196c4730931087e2e680b1012609a451e80911c1e02ec7718a3d0086087c196824b030a363c06d8a02865b0cb419a8c0f181a196210fc21f0819173636485cd0d36281666280b31c1d1a6e2e680b10d36363a501ca2f04e51b2605882690b9a047c8a245cd865e092c7d4408f81de0014000808f0b9a28143648317140528160478005000228f476a8a039436363a2e6c463011f00140c280ef0b9a023c0f7c1ef01ae0f84364cccd016638520f7ccfd01663212047c185011e02c4028803b00be07bc69b8e151dfa035c05d8efb131e0f1c77a8a191ded07be0c28a1b03dd17360028a41000203bc058811d03db0cec858817481df07b46e88005000203bc742824b01920cbc18b85cd04e635e46918cb703fa050406d802f0d91173618b8d23019217347008d7901b60504028806f00761dcc02f8e95140628941218e970e523a6a077c00103da00147448e851ba2050c12e8317140a348c65b80d7005e292434486a1203a291403d80ef0246419c383820694931aac35a8d78948b00bc34486a100f6068c0774a05862e348c06b8143019200ec0be805f1af2380435a8e951fe625bc35f8a331d2527ce06882788f1f0f041d746d7883e1cd2169c7a11a1907be3d08cec83db001400082d303da07ba2e6c0c904d107be064824b03de09e2224c2691b7d0f5e6ec8317819227f20f7c32f1bb107b606481ed04d208ec0c280510d5e11240f781571b1e036c7078ee5144a3b9a0f7c26900a2061411d86af08921a640f78d8f002e0084125823b030a036c1eb82cd1c9a383c0db81fd03d61b6c36e90290d8a1b5a0f7c6af049608ec0c2806b00a202bc20c873521361afc81781ef03d60b340fe831704e63f846af444980ee092c035832f13fa09cc0fe81eb0dba40bc85286c521361a3c430807b010205940178033089234f44c78d4083db173411d818500a21abc4f98c97198a036c125832f04e607f40f586db20521fcc14c83d70f1e0b340f68cdc93fb00f47fb49f38d5e030c6c7806f049608ec0c2805101b60f5c166831702ae3b9c3c790df03d50c5e11d806b00a202bc20c8ff120521fcc14c8e0f015e402418b478f81b61e3a357c1390282357a34dc14f0666092c11d81850282036c1eb82cd062e0a6434d87f28b9b053c12588171b1e08ec0c2805102821734662469b8d5609cc81781fd03d51736035806f20aa02bc0fe841920910b4e002800105a6377c6aa869b193e17346df805105361abc67a802f02b2035435586890d4201f427980f08d5f0a6c34d8c9f0b9a36fc09e86af1b8a0e9408d8dd88d5f08ec0c2820303d61b6c81481088d37173433bcdbf0476061482a81fd03d61b6c8148d5500a20a6c0ac8cf5147a37622e6c6bb193e355414d81470b9a118c67a45cd8476061406a81030d5640bc0f582030d5d0b4e00280010d36173411d869904ba27cc72883a504761a644fe81851b3a036c1eb82d3140a367406d8e1513fa34dc017867693e708ec34c81850f42286c6768d6f074a046c6c74709849a09ca2e6c23b0d3217340c287a11436118c676469b93e600145228005000229246ce823b030a27f434d870903d529260c283e11436035c6768a3d1b1d29166668a1b192d290676a818507c2035c6994a3d82361dca502c11b1da927ce002823b030a27cc11d818520aa00ec0fe81eb0db640a40be8ed50d6a363a4fec143027238524f9cccd05a207bc64b86db20521ad239dc24b210505ee294817a8d7b39c4134c24b066609e20f6c157062d00166e68001000a09a46ff8e65196a02cc0648e5903da39c4061c32f018507b611e81ed0d32346c719811b074909a61348e6483db035c11e82d102861e84091817f03061af471990a5007e1cec0f6426988c6346c0648e590676285c71981830f4239c4061c24b04f100160008dcd1cb209a46ff8e65000a030c738481b8496055c4f9472982ae0aa2382c4730df11b5e0b1881b0fe513de291845884370d241cd40c3865e) (ReplayFast.packedGroup 6 0xe6a6bac041079e01720bbc17717e605d2602c6150a6e30143174cc5998a18ba6b7cfb10cb9357e01786c09ab303a45264d558cfe18ca6a9c4df025d351609d8d4496d342348528b689a8f3e041d04cb580ce01b465a4d4581722cca6a1c13b1a7b03540824d3382920412695c4051ea6296c1c8407b840a01ea691c68900f5346e059807c9a1b00bc07846b98d461ae2108c037042133f601780b3013133d6301849c99db2d342ed44af8c4a12ba03fc20500fd337e29e856099bb13f438686b299b7170c2b74cd98f4a412a19bc33713e5335619680fe99a3044c09d816897732ee48384ccd8f263ecc7cf4cc58bd21e4265fc72b170a3dfc7f88009020932de37886d303b932ae29e8562994b180c2fb84aa993f16942d1853d0acd1e2e034878a992f14dc2a54c6d9f660a5a634c6130cb9317e14d82411639316e17c8fb698ab0d3c1ee4c4f8282401a04cc07d013203c2226c44d00f918ee31182bb0c7528ee13f8a3a989b09ac1954c4b974e0a42624c47309551aa635481c68e1719143854c478b861972620c2ff1f4e30f61938c3b8e2e1eba61ac0d5166530c61768342972319545c84c2d8036073a206c13d081930ae7ab8629056930a61428c2585de0b92108c0b7028a136c50a82110f3d308e1a483b50735308601d80bf00b9307e21f83ae983b0d541f4479f81ae049226ec4dd02690ce60a0879e86630cc419c82e2982f137c7b1423b8476071a608c3e5072d26260a080db021e2622607c38f0092159a22ec45d0a55303621d836307d52c561768b149817228c42180eb1229301e0e88021015d30163c987630a95300e32282ed0cb130062398bfb8c5218225f9c6691f0d2fc601e806097df188c2cf863897d714e42a54be9829e2d1a5f3c5ab1fca19725f2c1e704b217425e6c53d17992f8e31484a494ef16f429c8a770b552f862dd853b0b552f7e1bb838700552f6e17f832897b3011c0464bd79cae39942d48e6e97a31d7c3c1463b8cce18ea3dec7bd0f912f3e7438ccb04023aba5e6c5950ac12f2e0d38552978711442ed47c3851e18223dec7bd0f851f860b883468f7b1f843de4bc188be14ca58bcf450cbd1f863f080a7014a028c03983210fd2174c1818b16977b0a4c5dcc6f30f3a18c25dac60d0b6a19625d9c06f00e608ac11285b517152eb62a68ba78eb61bc2349c6250d252e8e13f9038973f0c0c7a44b9d8f261f567d990668f8301d40388b9c8f6f1edc3e080eb0fa92e7623a84e4972f005c01081b6972b09e41124b9187c208b2380c76b0e012e3e11580a5013609e25c6c53d0c112e2e00b802103792e2629c854c8d07185c3414b879f3a1eaa341c29f0c621a0c3ce4b8188d6104a5bfc47b09c92de6310863c96ef029404d827696e71884333863c96db093c0c881d096d709246334199832e06643044b6980d608cc83b478f86a61e3a5b3c15305c204b25b0c6190cbd2d7e0668b5d82a202ba5abc0c712a51e963d2879096a73d3431745518a7215425a8c3f907ea32025a7c5dd169b1a043cc4b4b8b520f7a091c14101b6048a4cec03713392d1e0398251015d2d1612a81ce9687035406d8c70967f092c18f4b3b8e220ca2599c04f20092cbe026802a965b150c31386089657028404f85d2964b159c2d985b501192c8e119818303fe07aa58fc0ad0142074400d805e950b10dc5424b1d8276400c0844b1b8b5a09ee17a81e305c509d613d809f04e92c667cd8712962f07942de8e8a962b0c3414282e296270c0c7dc4b0f84960c82585c5370a992c262b88b058e9e1d82581c6670cb1040606e812c81f7040400c80fa960316f432f4ae98cca1dba571c5990edd2b8624c86030ac12b1e23a86f89527094418f4a878cce0afc31e4a8586b60eba53bc54b0ebe1dda045c0c50115299e023840906aa0e42531c47509390b6617c82d894bb019c035820894b711d424d4a5788ea29561c4849c94a70e0c24f4a518cd214aa527c27f05fe0a7a526c473093529261c48566948b1bfc7cd9070948318a415845af8b7a16ba51ec365093128be31484a8943715040154a1984a20c72502c7930c611cf6306873c940711d424c496f8a8214fc015486188ea13823d0c47b09c51dce036806b0b5d1c2e17786588dbf2dd4194420984ce0822364c38309310b6e14082da8d7b062c0fa46bb80da01ac2d846af8f2a1dda34dc7950c6116c629c85b08d33094417090628d2f01bc06080ae8d1f00640db4685808e022233bc3ed07e20d5420b45cd809206f2284c5cd028214222e6c5cd1aa605246f145cd828e050c0a58d5882f7033c0bd4509828a050c6d1444d8d121c9a224c02f009e02cc03d81591fe61a1a206c237064a0c1a1f0c60d03790f5e01d8088872f142423d84e086bf16dc20a433589ba1faa139c07b0d2e0592134c0c903df01047b541ed89360e5a061c47b0a021382048c14d0259001605b8033080201fa000c001000a02440618e5881df09dc05684688187030c7008e85062e2932061c10d01de3a4c06180b70ee632da077c0c90819030e0868dd11d263a14064806900a220340be8cb704d2005c016804100c63a2474682410286100403e86870e6a106436f84211d2e3a6c0a8835e812303bc002810d000207b40488dbf01661dcc64f409183da03bc04880050002030c07780b104e60012061c185066a)) (q (ReplayFast.packedGroup 6 0x17721c3c3870ac91d3e3a7877e95e316ec57850e38b7a186c32e50e188f6182286fc43907d5436629e90d8a1b714f42b250d98752174286bc15f065543562de85daa1a7006c0148390971b18345c64aa595aa12f455250d184ca427a80bc265202d363e30d8d8ea19f09fc30b829c970301bc03a809b014e2e02866cf2d1c56146c79950cba18e0b8a518c6130c2e185451850c98a7616ec2d649cf89d2273a781c2e505ce01cc8634e1980e201cc1734e179c2e3c0c2918e189c2f146428b8e16a18f0a2c146802a9ef33de420a50c584ce0c9a861c0f11fba0592860c27d217542fe1aa83eaa177184c5de50b78b7a31a2858c5bd098635ba857c60d0c8a0a2c2a0860899db1c142354b6199da3eb258dc53b0b8e2c6c5b050ad8b2618fa854cc3d0cbd429e0d18290a14716f43c987910eea3d142d784cd18d1427e5a7904aa133170c2ed4f438b663d0a81cc19d2071425e0c781b6a127068c7e05091925e13bc48c4dbf8c8a00ac1458dbea0ff199c601506b835e184c835507d925e13c44855077871212621f7c35507dd3bd62398ef4a0db0e24196506ba0961bb67a787930bca1bb2834c5e31895419627489249c83390452d504d8c8a4132831c6270a8a1822577cae709d22bba82fc93109d2249a82ec81305c5416e1c58416a0b33e2c172825103e9415645084e9113d414647084e911c541361428c00a09311d424c8a5b208f0d540258392a08b03a47cf504386ca03a481ecff90aa140d648684f1126140ce8128f9e8a230bfc816851f0a220ca461d8fa6a05b0bfc79f8f6f0f2214547a28fa6a05724ac2788906a04b03a452d502389e2237280cc93309e2243a7f2c8a109e2226a566c475009a012424e4ab7959a13b455b4acf8b8e3eec7f28b6095732b3c2768ab8a02f068c1035011922213a4489467f8cfe18ba805c2ff14752d4e5a98beaa01306ac51d500789d613bc48f4abf89d613cc55f50058b8e186432e4a0584fe1e34502500383c62c527dac01b1f690abe31182bb055d400627788b89fff14dc30a8f4e9ffb09fc30e85e8943715a42b1838d14353fe65d382969fef30f47ab4be388f62f8a5c6c62917193fa606a8d4484f709ec32f4fe78c4a0ea42524fe182e214ba7edc1af1f8309fc1484fbb8a76171c2d54fb985da0a1418682e49f633ec448084f112253ec627984ef12093ea602280889f432e9c14a4f9d84ba089a7ccc42f0a553c8e17f8f229f2b120c09584e29f2706ac5854b2d8c8a0a145964f8f86b610dc1f54a1d943a0bfc5674f898a7a3e1e31286089ef710bc2354c6d98da18c27bcc3f1085e105a7bac0ab063d1a6e37f86130d353dc61788b029edf0bfc7494f6d993e15a2123c24703f53dae065805e9ed311542ed4f5d81d60a4a7adc60b0cca19627acc47d00553d5e30d82ff0cbd0d8e1b183f09d6319a47584f558c4a1642662c53b0c2a33126ffc6151bfe2f82745ce8b0f553d4625984b715553d367d1865e9e870e045e64f238dde3e7a66fc59319bd3c463ba8f0f8f02176a623c619188d3bee29c8e269def2c2c2ee81d90ae13bd631084a495b3170c56c4ee78dd60a42771c16b057e0d0276fc0eb109531b663687929db700ac1468ed588fe1822764c2f519b13b1607588369d83180c0734ebb88fe039a75ac01d03792c0e3058b0295b716ec56d47a58f4a18c2758c45f0a553aa67a28e88999b333479f4e978b5e16f43b587ad0cbd3a4e36f8f3e9d1f0e34746c1b50acd3a2e3ca904a9cef186c17f8e769d13170c5b04b1d809e2c72420c0eb10813a1625884b311f91abe35785ae9cff18843354e7d8322093c0fd4e7b81ba03fa73bc1c31b1d39d60c581bc9c9b170c5cf4b138c362c4a139c0b304e5289609f8a2480f702e403d4d5f8166357a5c8c6531721336e30c8cda855301bc1544e0781ae343203fc03100fd30063078c00942b02dc50a4787847a1e1a6d1c1931c0d354e0aa8da29a3705546a94b7b805e346a5b8c24d1ed12dbe17f8fa696cb0314044417b82a205ea0acc04f02b12006064880096c701a4321806d16e23e445b7806b16ca41045b190ef16f617f42fa8e4c89bb055426e4e738cca2de24cfc03b133d39c615f8b72866b055419a4e5d87da0fac23a83550939396605683ea85b701a403582da9ca3110412980ae9c9b15b42c887dc9c8303a414b4e358b2618e2719c285055d389e0d5854c9c4b069c5854e218492075270ec7630d9d385601280190379383e012864505d63efc23d812e9c0f0a940e94e018312074a6ffc6af0c6137de2ef8b4d0c6537be30382b29bdb00fc82845d78876175a6f4c1570a1908ee0c2823a9bcb012407f4ab189d62ac2559cee91de616a47434ab189e6240a557caaf156216ec5594aaf8b8616f45574de38c4e14f42c54ddf819209e26eccbd10bb9137607284dc855302fc1544dd59fda04226e8c03b07a2267a1ebc0bf07ad373623a84e29b8b05540804dbf8c120d646d7c545005535be3098d6e9b530c8418f82ed1f15307e2bc8c1e902706444094da38872137c2864d9d9b3a21e40d5888a9b3b068c0d388a28ba318942c545cf8b9e02b42e84d8f8b86197c3d586f70eca0a742f28570961314dc58585c31611361e12481d09af30ee42008033016e10741a48c230e4e2e1433d874306da12d422c400586921074002868b170a) (ReplayFast.packedGroup 6 0x2f6e61d8bdaa3c714ac067852e969b0ed424888f0936b068c0d389e892c32d342ef4947928e26d40d18960928f06ac0d38946a3c3009407c51df80460e4a8eec4ed110d063e0c785cca3b710e460e51d9832215ec0e851d7899604ba8eac29b0211474e1208734a3a302740558468a39f0f4c27051cd8cd214ca8e5c12d238f00648e342d785060b5a8e4c1550259471e0138392a2ab00a40139154a24f04ec8938102a38b263c29947238e461a428e1c03f037a06dc2da8560a38319942994a33817628ca8d0c53d0b26158a8cfc191049e073a84ccfcf007e027c02d5037819240da0aec0d102b941a623984a88807100c1054c3d9d1209ac61e4f65849a43dc7b244f7876e13da7ccc35521bd0a8602780510541140e2818f9909c11bb637685e120d11bb6376862e932718542e3865c90a710e41f448518c0e17ec25447978f2e214c25988508f2f130425d89928ee716f47878b888adf3d2484f82f5233d0c460b5831106790fde23f84aa859f16f4309853b20963d2455f909f21a21e4c3cc814b04d6097c13687750ece1a043b98be10b5a15bc2b89099084a014c1a781c30d3a061c1d38cc509ae0fdc1ee4187859e061c3cb908c8eb714e43ad876b234215328b8c5bd22e20d0c12e909e9e233c442d54feb9efa3faa8dfc04d22dd46f633286388b8b186c2e251bb8ada3b825c3c61b170e3e9a806c14f201946e6320846aa36f15fc3c751b5829234f28d9c429184546c620e8c22a35f031c29951ad80e6093c05751ab88460d3c1cd410b8292042a8d4c349076a12441b6442f818a10bc2038089003a0fa28d3d1a70e2141be1c185b51799291652282d69f470a0485d479b9f4641c23aecb6f18764582292c2f720dd05863ce87170f361d740b08525017a0caa0e2c1c50ae1469e37e906ea34b411424e51a3824241825a6cb4d0c5d0a7614182f705392c2e3b1877516164686887819d03c6089a8cfc25d067d3bde29b87a90f561eb43b187650d023bda8cec5b5233733d42b350118706280a771c6671dc52c2630c8b0880f700bc03d4d43821e350a803d00720213a3e2db8e8e949316cc52442a982ae0aa203fc0b500fd08a60598228a30316d48c0510b8c4619948854e0f8516383a62fc05118bd306e0278c1a997f013c65f4099805e026271ac61f1c693d462488370989f01a4627426f84e209bc0574b19807a017236fc6df0c5d2b4e58c916095473d4455184bd15a54666117822d04de07ea106cb15061a08341a15197808201828cac06f00ea10528c9c07100ea13927e1cfc3095546464d08ed4a31f28bc8c6c6071481462e29f837d0ac1462631484aaa01f403c00951878c0a17dc15845858b0a18228c2c4f50a5d460e0ab831ca30315040d98562946f28dc54a50f18c5243c27a6c2f91e9a419a103c1e5040d45fe28087a0a2fb0a048ba517b8712105a8bcc37d08ee12728bbc07100e63e2a8b7c07522dd45ce0ab82e49d03190c8b94e379c6e3a0466082031c8938de71b81ff040a32e271bccad040238da4adc2ff05f2256a8bac2f905ad45ce4d08bfb88f62fea8b8c2f51e9128560198a148d1f0094347516f86aa00aa8b6c10500121cd2128c25103f507ae2d481eaa2d7445c009436186c20fa2377c6ef0521136637e878d09b20b5a8b4cadf1482459e12a81d0a2cb375c1928dc0a2c710f41d74a4f8c36293a51bca6d05ee28da8b0c2f90651457e86f84e49a8b036c6a245c59f8217145274fe980da109c7f451538c4e26843044a07a2a6281a0edc1a303b545760d19066a2b7055c2565159813e027418e4ed58c523b524d0c28722b126164c289a10962265a799cf351e12196c7995159851200aa233c43308cd455e12b81d094873a8478482d11be1281e5218303140d2bce5ef8ab58c5211fc1448608954b2ad48ab8aa495bf18a41594ab5956a2b7c2588af2a2af12dc2598aac93f73d5c4fd865ea2ab0a3c1ac515385fe27ee17c89faa2a31bdc3d5514f81be03843045113850209fc4fa4b9d973a412a789d1131ead113e1358c4086d3113c1b48c6989623c4a4e3c26b138d2afe7458c6895732afc55c514d888a056c2994677882619dc1f18f7ca29716f417f8f48a2931ea43b18bea891b12345a951478c4a16324f0c5a51ddd27664ec84ed13c10c7e04f809d063d450e29c85aaa25710ec895514189ea2dba89fc2ff064d44f62de8b4f1f593c3e3b18f0ea277069c8964fbd9876197a230c61f0cca3ef222dc46108b602ba7d0c379093115460d78fa10aa141a6834854ca27318943048daf8a8636ba899c379093944c674590b68f4b184c3d24c4b98961542897c2671e7a148419547198e321a1a5b4c23316d1281630b8a049e6f1da436a8f36962f2c5c3bf4ff785fe16f47fb505d850a4174719512d84d637645c4512b80ea02ba578c5bd15e13d7613f8f5ca24b16f432e9123a0622e2288ec1ab12b1410e19690431499446e13585dca22b2dbc889cfa31f81443e29c85aca2170af431e5109835e441e6258b889c3b38740f050fba1f60c9a882cbd10bbd3e967d28b1996320a4a881c53b0c3a16ec880c1c30ae143fe06380629fb33f6425450fb8d021c5287cc4b913a143d61358df6a1e709942ee50f188fa1822877c5bd213d43b61e98365081d43a65ef8560a1cf16f47ab4a939f162a4c17250e584ce))) (q (q (ReplayFast.packedGroup 6 0x1441218c8918de148c1dc813b1ecd4a061e4857f163e0eba93cc01700ea026c6428c8d00be0f4464383c92472320a93bc0c9015d49d609e82370e692cbe035823d1fe10d661ac8b2ea47349d405d8053083601b493b8c7b23b248e48558ff0a17342e40b4527784d22d4405d841b191213dc91c8742a3b308c41198235047231e463b91d9191d420e050805e8e771cec63b8c7d142e076463a473b8e5a323c12b857b03a2006c93b472d98de1cb463d927925011cb693c8269190210ac6448c230e5a19f41d28c750e760924841473b98ee090c2b68181038e31f414d833b0e7631fa940c0c700c60f4493fc5d9190d49f61e88062a107420c19d8c7ca4f7018c93cc11d18f949de0be8c7ca4eb0edc6444c2d985a017a7dacfb500bd49ce1e1924ca4e3137c7c850ab827631ba568cb85073d27de2b6834908560e82091c3392156048a4bfc5950b6a327a4b8c3c1183d259e25d84c115a1259617f82f913ed256e4ad895d12ce0c0c4bf495b92b6259417b8970946f281c51b526f9e7e28b2174c2ef05d13246648820303fe3252648cc91040235aa936c9a1148149ae417888501d621e26a0d26b1a820ff4643526b88020fd464252698c1a1b32933c01d075d499606a8c1aa48701ac92152638d5640bc3c352618276042292fc04301fd497603c8c60a4b70b2c52052598c160b0c60c5257966632fc008839a85d30ba40a982e282db05b42975255908a245c07588a4a4a73b7c4555073a0e60ca24fac2f905fe27d2071c0e3025949460658b18a49f0324926c04100bd492e06480629f0f11cc7c3524980ea01cc03882eb0c0e1392923c5b3071246525edcbdb16dd49161c1832ca48708f460d5241840608046834ad385022b4a91fc279176548f6306923b8b6a2fca91ccb8523552e062d98b810702465291bc28522ed48d60398071050a0ba2919c0a300ea01c41ed5231970a0e7265bc07300e20bbc1734a1b8b66286a14accb7052943462de90d0a45f16cc2b04cf5871233d4524522d919e13bc465522b804e12048e4c4e523921382914c8ed1d12239a82dc08305de16dc116822f03e2034482d802aa44f246c2778930a44b13bc48a5223919a13ac4655211919a13a4467520d8df20dfc23b8f78a34f0bbc88281f121954416015812b1e053ef627888ce9d1b16d41c78e8c902320441164e858a8206cc5244d0d85f23ef48b04bb785f2469c8b047bd8be61954329807300de45dc11587bc972317cc32a802100e6005c037917717221ef203cc5eb0be22edc03c8b391831117630685eb0c1617c490884aa80f301e408e845c976f01e422e811d17451636888858c976303540834ba38c1a182c2d28c1896fb10741cf4b41835624e259ec617174527a64f481a712ad2c8613591048bcb1794148409986860b0a03cc5eb0c9a17c403c84910f6e30dc4c7853301320f0c25547b78bd617c459c88728133182c7428931096e23d203cc60d0bd6182c2f88079173212ac1e485a480f31edc03c8bb10a46117408685eb0be212ac2548b3d133e21cc5908c5716b202cc065846701aa0fcc04c4b3d87920f1c62b48738c1a182c2d2407988ba043459e8079177e2d0406a8d430d561acc350874710e6267c6868b0690e70ec41e884c50a462eda03cc45d021a17ac2f88baf076221cc5ac8d430d661d1c262852300f2315a439c60d007e06f40c581b910e62df25d7c60d007e06f40c581b90caa194c4cf875904552df62f585f109552cf630685eb0be22e645be81b9007e06f40c584ab10e7195432983c91002267c11547b78c9a143c29987b710e62e643ab8b7c90e7032c22e810d10e613ec4cf805f160e00b405990c316811ede32685330a1e1174306860b006a1edc439899f0b4a043459080b321862d62439c45d021a0ec41e884c50e963fcc6a18b588f6f18343058b9907a2169222ec8730222045459e8873241a12ec26087b70caa194c8a28b57018e018c5d78bb1242611740ba80ad244609bc11752238c1a36725d8c60d0c1e2b440d589da975f031c0318bb1175d48461d4859c975f016c5ab8041175d2ec68a28b57160e2efc1e883c9176e35e45d8520da41a4842439d2230c16183c2478872a447183c911848f10b5488e8fc860d0c1e123c43843718e360dc222ec64d08ba02ba906c60b09764832910c68916f5487e392871aa43b102c342444d816e46ac1fc844ca437051c69e52198c9a485e0b685070a5d1b7e30b86de8f4f01043d352158c1a183c3d352138bd617c40a884a888bb141422e52118c16183c48d520f9236483607588a88f6f183c3db520b8c161f928d4c0372351482631382b6a28f451c7aa83a90b49448e8918b00a203187488052079ec2076a902c0dd1a353e7617b8f3b064e078c7ce475b84ba1d6a901c1a7171148068a7802aa3ff13946e284e0a3fb06bc37651fb83e20ba24afc01b12bd47e60d586eca3ef16d42b15191a32200aa882d1050aa545ce0aa917286c311ec1b051f5828205146dc4ebf883a108475f51f388e646228f8c6430cb1430e06a813b2185023601d808c931b0ff4101898c8117011404551efa2d60d5400951ed88e628ba8f5c61316a547a6526804b0931479e181828305a92026024880901f204ac17250538882414a8f2c5b30ad1374e03580691ba51a7609e80bb0d3930ee30e81c30539) (ReplayFast.packedGroup 6 0x16a004c0091919002e02f8b1f24cd0026005810b191e002464183c9032a307a004c00918f647640058c8706ba003c6398c6f1912003620e813b02260edc084800d24ad042e0048c7b001649fa084c113076e301a004c00f18e649e40048109191d00260058c87001e31cc00484e713e6320c91c8c84821309a464080c9001e31cc93c810b00be04dc00e810906c2320a084c00b190e32241dc842106ba003c6398c6f02760e6491c834904f20424256410b84d2002c643800f18e60f246418afd2472322c5128c848213321421c810a8017002c10f8c7a8017002c16f8c8f07a2032c09b805f003a4a04084400ba3b2375416f8c8f07a231bc0078c73019604dc0058c8b085a04ec64186b70036010465f8c8113ee0d2463b83a10ad62d445ea4361a5020d8463b49f3887627ca603c13b04f121f620e83b310f904260848c7685bf032c6468c1718f610d40048c0705be31da603c2570af6301a4b8c35312e1305e10f8c8c96a30a640e94b438b06162430445858b021612597cc2510260baa57fc421048a3fc21cec42b0ada0e7257ec4f5095928966408c8306921074029807507620d740048439144a323c0078c73019249dc888911f049631dc63c8c7f0ada04f49188b2e944b10e400489f3849a49da273c43f0012093493b80171002323210fc00f18e60f440688063001249e42738c8f13e631dc0078c73021a002c645813f043d27ce06883d100c640dc7da82b918f9139e126905685bf076463a87571919090e2b5839e83d708fc0f5400b991232340658433001e31cc004800b18f649e405791111036093463b8c7f191e04f410fc21f18dd002e4c78757019610cc0058c83001232041a483b50486321403a80af23b2003c63980b918ea31bc09d82790856323c12b81d918ed09e665f839a8487002c6418c81076a47640078c73017201b42118c6f0276495a005c00b003a323435b8195803a200463d91d9001e31cc05c835b190a01b41a98c81190e10446a0841b1912148c1dc8459104e1cfc85587348017458c0058c770afe3232085c009046208e413c400b887a31bc25091630ad6002457f8afd032a321c085835d191a15d42bc857d191e090c627800b18e231fc1b0807105be017c8a98fd284f349dc63d410b832a321c210810a832b0424085cc8f183e3232084c00f182e31ca004c10907620024643809d191249341dc8c80821332240848c770012321c085841f1916055c63f8c6f05360544639815516860d74291811304f2449a085c009190e0d740078c73032a31fc0a9815718de2d0c645810b144a32220cac009190e0d740ca84e718dd09e604e80a906460c9413c8c7a89cf042463b8009190e0d74120800a86bb02ec61141958ad60654641835d079232321aec00f18e606546418009190e042463b80ab013a0ebc542801d06a60d74642841100ba01b45a8810d18de317c63f815302ae31c42738c8b09b62a6235ac3b3043506566378c891846002464383b7083a02ec2918113032a1acc3a2874708b213cc2624009801232320cac113021231dc93081951ecd00260078c73021231dc57f8afd066e31ec11a80b900110cde1e880ab013a02a413b89f308d6111c8e8400987a202740048137821a018a004c3d1021231dc35a8c8b1dc604dc034800918e2054c6378c7f23620a6c19b46b598de0554638815718fe042463b829b0d6a0cde7f683369dc710a48b68c82866f042463b875718ea06041e8809d0152071c0ec856b18fa018c63d833713e63b8c2d14137821231dc028813714d23dfc637800f18e6042463b91b11686054c62f8c7ea36304dc082516d885a10946478c8506b6307a810c19903f53d9e14d8c7e9bab02e4611c00f18e5065609b8153032a31ba0f7c57f03a106565a18104821331bc084809d0152073c00d90210152073c0148195250232320cac0a903aa375464180a9039e006c04e805f233e31e4035819503aa04dc647842b047e17441d8800f18e60f4464380bb24ad04267b3856b001e31cc646857b0afe323c64181090217044c6444109885602740f78c810532003c63980a90216321c1e88063021231fc61180b918fa31ec15c89f2821710ac1a480bb0766308c1ce8c7f0e56054c0ab8f7f1686042c6454f67813a02a40e881d5003600a414c805b00be0434646800f18e607bc94083d1191232046418c8724c23e048d84d478d661cbc1cf4c23826e09142158bd5997e2c74035800d18f20e842b58b6c96e3051c5974129819204a239dc41b06960f7a396c41d0e862e14611410984aa032c0078c730276263c02f8c8100360d240e8856b1a8e0422354c34f0739003e646800f19061cb4647873b0d51003e1e4800e8d5331f45b88c7a801f031c93d400b828e013c14d800b1fe2409c5ea800f038d002e004800b0d5137562bd8c8c982f31bc09d821f07a2323210fc98f1902032c02f84fb06c231d464181d913ee31f463d872b043e3dfc8ea8c7e86c300fc63a81d918f631bc63e80c900c60474639813b021a32340c080510082320400e8c1f191e090c1b08c87043e023c63f856b053637540e3436198de04ec031810d191202ec7b383b90a4610846428437150a18946278c7122da11641f98c1706c212a28b6c7430e7e40a48b64f67883601b405d83c903de017c6408b51003a307c647928118ee)) (q (ReplayFast.packedGroup 6 0x58412285cb115a0c045349193202605e441a812702be0b2c6de486b88f6413c27184f510d6316c14091d10f523ecc14980e9091e296c489486b88f6413c27184f505de21ac4fa8cd890d70bbc23d904f09c613d47de8a4b14be48b43828a47245619543259193216221aa827c2ef024249ec27a8dc525164a6417882ef2536228446788e318b6413c8be529ba536296c94b529b89de4a6c52d889ca537198452d922ca5330bbc93d8dc5126613bc52d891ca5170bbc93d8dc501c6296c913527b88f612a293cca1904492a561358a94a2eb22a460888aaa0871954325928a8a4b410c30b86310f261bf48ba88d90a4a23b28bad061205a2312821c8ad11861a6c4574c3b85ee0b5a608c8950a2a225a4f3c2f905ee230a071c0e3138318844dfc47b0a0212a2071c2ef01c619447d8862108f60cb4526876f24f64a248ff8fd3086e0ea43c749b9987624fa071c6210ca2038c31c49ab89de2282497d29d252d038e17882ef01c51e16302810881c726ac32a864b0ca24a642c9847b0c4248ac608927f0a16038c5bf83d3251a13d449788a7137e1e144e088a28f0b279c3c289b8938322ac53b836509de280c44e49bf939226fc4e089c308aa16f429c8f1081c7038c93c492f925e23a447281ab20864a5a497d29b099624bc46889350f0b09ac2de82f90f0924be4979175119e0a04883c1ab220d45d60d584ef2086441c14088ca925f235449781ab0502375417c88bf0dde2de48ba529ba53624e293fc47b24fd4a6e4a188d916820a04883529993563044915862108f60ebc25550fd923a13bc49949ab8c4211ec328928d13562054571870525324a6c13590fd128648b414089391682441a87ed0fd0f0a4a7617c922ca537229c13588ab0b7a1e1417c8894a5331c1494bc8df09de238a874c605051243a294ac2f918794a4e3148f8f09551a6e34d917ca52319543258b43056d42268448faca347186c18187a50c6213d43c987a10dfa468a947c8cb01d620d293fd27f09c1375617b82831baa2dba946d22b01861404295845f24fd4a2e5a182b2a32711ec526919323e647fc8318a84a51318842555287848208f472b519388f6464c942d25114994a0e3428224a4ff11ec253527ba48a11ec310832d149a1dbc1be91ff0b26129c8b184aa85470a8c18c479b8f36316a8e8c2f90f4914c64dc89c118b6279a096d1d1025902468bf8501012214c293cc57d09554986048852ca4af23d437c89049f4f0c0c7d3525181ea03dc01551d982724762045d22f011515c630c8570801b02ec0065239822649827c3c60f1f0d48ae1f3922a98ab108c62a473b87ea1cea7f0c6691fc131e615e8c788d6b107435a4fb581923ed2384c0d10e114036125900ca36b04448da431185720c42918c47323d14876062921c800b0ecc002519985e24662707c1911c1d0836178820c97f7190c5fd5063850e418a69eccdd1a791e7e06086848d731e7c35c8e06a42f11cc270812e9f5701247d551d9816605925afc24916bd475607c80fb0096280a8d8c1d303a20a641188c1a9efb046c9284393808e0d5420483929bdf137c7be45f98bf237ba2b2c5b308be0e04207422384aa0752045c5650ac2088c0455175908e057c4744b178b862c5a8b6c0f7070a12728a4cb6d05c5447e19a84aaa223072c0cd5101888a470277bc6190b863bdc62350fb83e23e2a5a7cb4f0c5d438e29e8a48a19316dc38550c58a6e4402855c4731ff21262844cb7522c141fe2c9863a95f7478c234852a95ef16f42e18af695f32be42dd8afa9e1f18942554caf823a018a2b8c53b0b8e15c2649c5bd1e1e2faa58bcb170bb532466578c911925415e23a850101860d542534ff99ebe14aa7f6c60b20fd3f760d58ff91c4d042615882b304aa0422754cea90ec13f4e2398a4d0932012c1c98f6786a612aa7acc30d050a29024cbc995132e47e44a74ee38bbe1a04378472380660db4391807c9c9706bc2f2c7631f6617942a6451585f23eb43d2879d0a2a392a76ac49b01d2147c569466185f2184c71c86610f4a1ebc28f8e4b8e2e45826eacb870f521ebc7d986fd0e2e37548384e3989ea14543d08121176d37568b0898922e935b625e8fac96f30af45bc4d698ede0b0a6a0ce311c960a6c6b647858f0a198a661c13b02c932fe08a8a32997703ac46f4195884e0652657c077192235a41028d7685a7027c1694c8f804a00a48698a1b072932368a490e2991719a46014c898b7a443a643c11514663f744ce4c8583ca4322380c0e11eb116b62d6870105a92d960218b6499070304640c0430111111e2f585f5088d31fe0d5854f052d31f601f806098f72db415b4c798c4618fa5d3c62f211207721c3c53d0b2a0e1a2a7cba70a9d31de23e83ab095531d6328921686b30a940e5909523de3b541ac42d19db23a1c1688ddc98e7184c4944c71a1f61772637c8132411317e1d484ac957b13cc55e4c23804e007407c4c17922203ac44f4c0780ea10e45ae427984f2330c65781ff19752f563278657067d2d4622f841696970bb41a04b1fa0a6079a512c5b50acd27de2fc86c893e707948f346d785fe4312273c0c5010d0d86307865886bb107c0a5873485bf0374097427984f23a0c1018e4684f308141008e38843f02ec36b419586962d2a09bc09f039d042e0c4835882133efc0e8400f8082) (q (ReplayFast.packedGroup 6 0x38c17782f1028612b411084311f223c9c6d88be9028a1e8c74a86b10d6619f4386831905320c7412a82591cf2000407e8f2b0476171c27f42218dba04340a087a30d661c34337811d1dd9085e0a2873082870334328820f0a5e043428780e303fa172c2178217044213f40a1869b0eaa1b6c74f87311af51d5672a8d710e63136c2128cdd0f451b6e08681830f0e1b6c81487a30dbb04746c9469b9d2a394c6d8818324c61e8a27ecf071dfa051426d842509fa1d5481487a31b41172e066820f021a143c07185cb1e0e05146d084ad0f463e443598efd0e1a19be26d842509f9172e0668651041e14bc08685cb016a19bc34d8d93046e313c2128eec8d3719bc10780e3095a3e44772466f819a1944107811d0a5d172e08e8cc88a2b40a43d144a393ce128c476420f8a2a14a4066810d0a1e172c1078f7f0f4619ba2e5c0cd0a52145408686c320521e8c32885cb1931083e28780cd0a521454086820f0cdf358c09c81650172326410e8d8a841f1b7428a85290a0e0334086850f0ca2050433785cb05de0bc40fe8ca702ca02e4660820f19721e1c8478cce8cdf0504086850f0cde329c0b280b91982083c10c8cb9030632b2337c6510b970f5c5e0899e8a2b14a4066810d0a1e07f428a85cb0272476413986c3005e40a43d1811b19dd172e294810d1ac61e8c355901d0d42046c6b1814101b6043467f812509d6381a28ac10d0a291496314866f24d914566c987a320521b0c8ec8e1089470c0c45743bb88e63e1c2ba8f0e858b37046ab8deb1bae37cc0878fe8819b038c17782f1019a22ac44a88970caa192c16288a90c422ba41dd80fb08e61f1424c43bb913e293428a42c58ca21a6a091d1e302ea14ba066c0e305de0bc432a864b0ca221ac09184f50a0e033417a915902ea14cc16287a50946235a162c6510246141c17882ef0c961954071886b019a45640ba853309ea0b148e883bb149a14c4251d27d15d10eee32881230a0e0bc4177864b0caa03348ac81750a660c7412580a5063218a450c80fb184611cc24c92311342487430482250aae1de2162c6510246141c17882ef0c96195407180cd22b205d4299831d04960c6450c84e308e612649188a4d06ca487407480f9044a2ad4474819d0aae40f447240cd85de038c328864b0caa0bc443585cb019a14cc162847309f21262180c62904920ada162c4e30a4a14c45748177819649f2066c2ef01c6048c28384f50ca2192c32a82f110d6195c0ad852902ee0334162922309c6458417c870f1e023acc7a285d90cc50b160ad850508e612649188a4d01d203e406f83bb251231243148301058a22b446282ff1dad0eee239815b09ea19543258651094618244c4876f0602231446b8f6f1ade170c456929111a50c061408ad3217623aa091c6510c96195417882ef01c621ac2e58657060214ac8f1852f02b605dc0a784ad0f4203ec09184e307321114844916115a614c438980eb15d21cc41e283bb11e1048e462928f19de34e467b82ff024521ae49488d9050221ac28284eb123a11cc24c9231149a03a407c829301be1bcc3ce88e30c1231244c4876f0c6625124c4c5750f1d238e30886210c622512435c52b09d624743d0c4731ebe12622e5c83f106a212c3d0862115d2172c239832d149a1f1694492310952308c1e080f9087a037c2be47a1906e212434dd08923a21a0e0ad91848cc320fc2e5c4eb107914c649384eb1235149691186130c621e4c7d990710d3647442678c168a3f227c28ac4eb1139138e47084eb11bd0c0632a864b0ca2195c8f1852f029a05da0b0d20f1091038e32882ef01c61404061928d024f3e3c25640e385e20bbc071847b024e1894314830109c6147c0b085250a62145428888ac8a2b3b5428a4531982212f424c8365114a22646029245114514960b0851f05e20bbc07181270c520c0427188c5115e14c48d141618a3e0bc417780e3024e18a418084e30c4a0584467451f92660bc447682f105de132c07181270c2218a418084e30a3e279c46c451f915623b446c88c30502406438288ff097a2ee42928e9313121a0a271c9450996281c27189e514c22a2c51591131baa13d43d08a4d024203a452244e3915223ac26584e31c72235a180c0e305e20bbc18090fd0a3e489c27788cb0cc2237a28fc8a922ea12cc44e430185de233c093862901c6189487e893102c324b472688b8824f049c87e812701c60bc4177894502c211ec52d80e923aa037c25588ed126622ac46c884b050213047d28bbd05ea279c30a9291127d058617882ef01c6413c5bf8127128a2934074830111da0bbc49988ab11b2230c83889e70502185c7d98bbd0a3e2cea093d04f01c60bc4093816111d5138e46b88a91baa2302180c47b09320d5432a864b23261c14949416196fe11ec0b0864b0caa0bbc07184e309ea235c24c835514b603a417c84cb206a1c1449888a9050237547d288c1232621220b0c0e3244d049e1788127252e049c17882ef118a40940b0812705e20c04298c4bd20461c1446d4301824e0bc47d1889682c30bc4471812788f6413c27184f505e20bbc09381611d1614c20b0c12705de22544d58fe5113a1c1444c84bd0a29049e23d904f09c613d407182f105de132c32a864b10d613c4277866111961f143e388c924561c1446a88c7097a35b46b7902d0f4a) (ReplayFast.packedGroup 6 0xa0c14e8f3b20c20a7c0c287a30d561acc817874703d6131c2478d3683df488c8b087111f66224c83381ab1175071e177805705e20c647398ae90c4218ac0a280010a1e1954325865103de12142398a4d065a42ac25580e91b8a0d941e091550a0e14143c7857f0afa15ac2c980df051e0b047e9818f004205fc0cc810d0232131c29987510e9a487422d867d0d860894118825d1882071c11082f912ca26bc4fc853918fd08866fe8dcb23b232ca0f7c145089e0bbc02b81450002038c0919223112641c47d987110745048e24788b480af1944110832d215647cc1a9850513e2048c11091f3065a0d4c52680f5246211cc17780e318ea04c402b82f10caa192c831802b00e6029418e898f0ca214cc08c82ad03de0b42110c1230ca22de402b814501c608841dd84f507461c3c7a28c5b0a610eee02b81450442048c07183ba885f0c748c743bb8ca22de429886510a5e056c17c832916ea412a110c0e30391085e48e84b711fd05b610b85608247015c0a2800101c605b411081231096247425d8944858b494c48e412381c600040a2805702da08841628161024613d417c8fb70f5e1c5c8b081150cc1048e178865102450b1602b814505e2038c000816d0442194416284f5024714bc091814f10a2496a162c2c5115220c425d889c858b1e6c29842218c5219442398a4d065a03a425484f504420b14569815b09f214ca162c2f919b222a2110c84b1252251426188ff0e0a05be276890e82db1954325865102de48c4526816d043b007c07c416f81c605bc0e4c91d09d624a20b7c0e305e200045748057028a0be40e48661058a08740b78220843b087425c8c3d13a50b165748593028a1944325865505e2042427a8057058a05bc1359085122a1c440d587d4858b0be416283a384d64212162c70f1e8a198c151c5bd114d0726328881503920be461e88448393194440a8ae30c9619540848ae90392088617c8c3d122d087661e89de839313d40b788a51dee228a0b7c65101d62b4c0ad80cd82ee14ca02bc0e305de1954325865100ae03340b69222821314ac084852e82db2de4574862908e648c4526832d09524a2461183c10a0a26842be410982f621442568123029e0872066c2ef0f91015e17787c905de235c177810902da194402b85330a0a13d432a864b238a032c05780cd02de1814652853d185505be17786510a66033432b816f14490336066913111a905be06586290eae13ec8e18561078e0724066858f044103364de91f914c9015e1788057019a05bc165423b8c0a3b02110cabf0b86234a066c2f102da0bbc0718505021205d405780cd244505b617780e30ca214ac3d092228213015c17886510a0e05b4165405780ae18a432a864b047611cc9188a4d065a308c11089a1194a410c084423b80ae00041778835119612ec46b42198c52086202bc62905de0bc432a864b18ea0b1411d82a30c0e0a2442884ab06be141402b80ae86bf047c01e80fe858b19440b780cb0a650a8e5208adf04aa0c7211dc62908e648c4526832d01ea08846d787848443300411d89a0828b0a8c328864b0caa0bc417781450442293407488c511d626dc47642a7a2c63292151c2f1112d08ee1a991f2846b453c7d54221865a0d9452680e9246211cc3108ae91ce64a244b883c106a612a48b184f50a0e164c2bf857507763f4c8a7827d054603e45bc8119051e14cc0108199088a116c12d825d1dc60a4c4e489b113863234453421d8c422ba473982b5078a023c2bf92090581085e4b781b50ad1083e17780e32445051607182f109c5048628a86c2819b02949188a4d065a47cc08c8353042d0006066814502421944000811d0a6504860668c750ca2000429585330a0a05bc09082f105de038c0988629041e015c10cc4ab231a09542fc405780ae00741d1805e80af0bbc1788219007e015c01d9163039a0ab48069278841f18a40b7831d015e46341568073004612ac9408a42828b0334090865116f218a4000853302de14ac2828c7505de0bc40a280e90232083c918832d23e60d4c10c831d015e0ac43fa881d2182207a10cc0a5042f2684292420f85e20bbc08c820f201a0c7450c825515be0a2492f8de50449083e08c86550c96461c1568ab5235a03fc92f8de5002e2d7c112414581c60bbc0a1ca4d244504860668651000214cc17780e305e2048408e8e728243194418c853302b614ac27a8121118a22b45ed88d88243056c090814305ee3a4c3ae89448287048446191d1118104864578121023229340a18b1311d5050e54484eb150504862518ed681fb128c4f7400185de038c0668c75026200046ed80fd05de038c0668c7502620874000821903fa04846ab8ca11b8e00c4086850f1b8204ec1394121823a033207ec2ef01c6033463a8131000203f46ab82991bae143c6ed81430242043408e811b1b8233dc05c80d5224d050e11b82351bc20a9c6e7412185de038c0668c750262000407e8d57053219440fe811d023614bc6e0916519ee11246f08ca1085e0aa416240fd819a0bbc0718c750262000428782f1063237846ed810d05e219440fe8d69023a1adc6ab8dc1005a00ec0a382731941000600080cd0ca2083c086850f01c612b42188f9101fa08741e3898f06be2bea07ececd1d86085c6c54001819a1944107816d0a5e478c090810d0a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cd420e806b15a22bfa085c0bb0276013c291800d1d223be4790806b064a10847fd8cd0820704ec04983c3131e06246a48f19021e0354081919f12c6073c74e8ecb0462095c03580b9166610ac7984103931e0ec41e18f19012635246a186b30e5e46ac7928c5902b600fc14c8097074a4514670844903fa204c1dd4097831245bc1449269037a047c2ab83810556182424183ee8127263c2c286db0216024c00f802701c2040c04b823502363baa11acc5901c20a240c4803f00b6027c1278c66820700fc9348189021a044c02d8eef18c6027c2e6877118ce0aac2da8234812f024c06e80d30b0a042c09d86db05320f0c1d88189007e040c81486c3012e3c6c6f3852323b2335c05f8c81070206f204bc0d302760a6408186b30e5e02ec06e8189083a090c5b68dd32361024e0c491bf02161b6c14c85850786263c1d8803f09fe016c08686b700e20294633856b01263c6479284230dbd024e049806500e200fc02d810d13fa042c36d82990b0a0f0c05d86dd1dc1024e0528c670ad6028c037807300e200fc02d810d02161b6c14c85850786263c1d880970dbe3c6404981fd1bd91b7e1cf872b1efe48e43f98df08127024c7488cd71e2e379c11e83f91df220a404046dd827610740068c1b01b637c2366c6cd1d7913fe01f81890db9042e08584fe8dbb026c35b44ff9b1a0c5c6ca424f971a06f2085c10b1b4a42546ca410b8b0a0c9411b813d01721b6c1e1898f007e49a40c48b5b1b6a36b420e80531b2a093c2e689fd18ce0aac152853d0136453c085424f807e027c127805b1afa043427f806b1fbd1b6e1e181891c023d0434946cd9d960034767458588c6161408d8e128b0b0f0c2318e23131e38a420e8b9b007e49a40c483a52132016c8a28e0d0532026c04f80b11952319c03386b701a60a2406e80e11aca370c2c281411c5e08e481346b797be06f233ec67d0d051a6e69d8d4b1a9234fc698823700191a0e01f86cc8cfb378c1e18bcc846b32ac29e82348cdf2c7c00943fb8ec61dd45f583fb17c10bae09782ea8cc700ac0e881cf09062e32330c43b22ae307424185848bf316546f145cb88760faa005c3c9250215fc014800b013e0742251c0731ca103f607e84a311b115a61fa85aa8a4b3cfc7a38f568a2b3ba46658e871dba393c559898c89ff36dc2918db4854f0a9c7bb4369954a38dc4c389a313220da44cc44fd9e6643344994137826e017a271c01900aa02bc0e6825505ce0a3a26ec03d2401133e310859c898f069c88e44b589e623c222dc91b09e624321e2d24100110eee74e8ce104023b2a1afc319218e2a4a194cf810f450c7657b8af885ef315489091aa838f3d840f040e389ba371424d408fa0ee180c524400181c6000404781c720bd0a7e05a8b32838f071c00080e305de19543258651053e401a16bc5371fb90a7e3b7829f05ed083e16b820f21f2276a16bc85910ba12c442d429f96f21884239832d25120a7c8aa82d685ef11cc526832d25120a7c61182d78782458a14fc62120d1083e25f84b51399071e17880e3038e238444f808f124e0bbc4668651041e20fc5bc876f116e164c17b81191241083e07181c7011e249c17888e10002247c44f82ef119a0a040af820f124206ac37782f91251083e3288e34838f023c00080e305de0bc4328905109d2233c4508931038e38d449541c78356419c37886d304d6078208cc26b20110426239849923e607bc8f6408f838e023c0848001023226dc4994119838e023c08490710de61e7408c84bd0c650466071820f02320a7438284e909e2240a14ec4e911e50a0e22985de8443047c1af802508fe037c3499168841f071c0848281011e0004071900708e628d463984ed24ad07be1a9916283d711cc52691f324a20d4c24c41c781c6000482a4185802e477a0a2c595195504660718001200d045627689048213038c17780012421023e074800101c6293480340578586047a000c0e30002051404781090232015c0748a4d030a07ac0f78115091e244208ac2f7038e1bf416b80d71f663f0401a8283091e04542678bda822b19440ad81150a5e03c427a869f170e3fcc6a141ef81d22934247891c83d7123c44e418581d2293432888a9128a05840868185176e2f6c2678926830b0bdc141850f02b614bc27a8c41170e02e409d8143a232350a02bc109028a046417b828305de000402b808f028622a414986eb1f663d1437a903f0e223cec16b82db128a186c56989fb16de293c842842d047e044c6a241438212051408c8651028606120e3c6510e221ea4194868318b5061630b82f70dbe18bc0ad87910a5e3d1427a8c5b1155050e141812385261bcc3ce9080823304241778651011e051408c8123041e2364239832d1ff213d417f8cd8824729b44dd8f231f3e056c375852f1e8a450208cc2ef01c603a40a14109828a015c1778001011e22b4461810909ea224c08c879b11810426328852f02b6042408cc0e9149a048a084cad31125023e02b808f1186023c0a2810911560bdc574826b14760c9c5a087130b261bdc4dc4109811e0bbc46c408f9ce62ba4310862b00ae0514000850f01c60bbc17886550c9619440fe8319038e13d4295852f21560424256815b021a04641e284a908fa3e44047859303de0bfc19487110e261c3c37e86f71e8a3d5c911861b05fe) (ReplayFast.packedGroup 6 0x22e049803f03120efc0c4810301263804045811b001608640e840938116040c08d8093031207b470091670671034e7c09238812f0bbc171408b81160e7c0c482ab22ae2db4700803f03a2027c02d81bd021a08c4052829922ce361c04b809324d206740e081b70b6a08d436583c718f20ce48e1816d142e08ec7bb80d324e2041c3558737049e3cc47178f0d1da6148c192830a849f0eec2ec8e291e4a3c1474e80b9084e093a1ddce831d963b1c75c85a90e7508d631482348117062415581d1014a380401f92690c52022c11ac4ab194a17fc30383708117022c1558e01007e06240e8809f00b606f40db85b516da0434052829922ce361c04b80930d960f1c0b680d3020e40a479684210469022e155818903a2027c8ab808b0d963cd2045c1890556361c5b6803f03a2027c02d81bd036e16d4000822b021a025c04983bb194a1d5c04543bba2ae459c5b68f2f1da23c2c6a68ea31e3a107405e814701aa01ac8d8439f83120aac700803f03a2027c02d916701260ae419c800b04310dde23c849c82170d240854371a1e24642155c189007e0efc0f64097812e040c0498189055638048b3837102360ce21b8c09702060aac7008c790312455c8b38d87012606740e08339142e0ae48e18603093a36ec1b88d651b4a0c946c643719b5633c41b88a7d092236da1b8c3710b762a421b8c615174d0ce68c391c28557025c0f6410b80a610ac7e5409782163804314809684af494424e4097812e143c0c4810b03a202b405480a51c02002c01f9269037a155412b82191b46090c2864257801612b204bc1030216380401f818904ae06f42cc854903a208c414c915722ce2db46c3800b07a2043404983b1033a070419c815b023e0ae404b83770616367c1b882aa861702e409e816903ba1b1c36786d5068a3ecc3ce840d0616419c82589c686e302e439086c502d2176409e8da6812f362404b8d851b02362c6748d771b063afc05d813d006e01ac1a484910e6a0dc21bbc3251b3e17646d34339821606248ab8d8707a20ce450b8d611aba17646b343399b2235fc2ec8d96855733ac6cd8da11b3200dc1a48f5084af062408581d11c02040c005811b0431042e01f810a8487190c30482118906120401541ed812606240ddc03f037a14f48e141299b5636d464d8d5b19e236e41088db2821706241df4103807e016c04f8c6701260624081857b0b02470a081c10b0016040a085d099007e016c04f8c67031217e40de4103807e016c04f8c67012606242c191c281270f3c0494097809e014c6c24093931e025c6da803f031206f409482571f9e06248ab8581007e49a4049807320822bca049c1890252455c2b5810302160ec41e18093012e36b420e81bb00de33c46d98d8d1afa326c35480bd005e08046918726837704a412b8fcf0312025c01f926917be455c2c08b5b156904a601f9269031204a40dd81d122ce029405691ef037a155c5794129831238041e1803f037a155c2e8410b831200fc89b8129039e02b40de8355021504a61aa8189007e06ec0e880ad037a042e1c083ea8207258c0498b6b04920f0c6ef810306760ccc8c68f0e8207258c1d282490251025e04983c3131e0ec40c480970206467c4b181cf21323f447008257021a042c7118a171dc1042e2b5804f048610740f6839f170a0aac6928d31021634ea155d21b1c36285c76c42439a923c14798921b0856351a081c0930786263c1d8803f24d2062414c81031a923cb478c8c5902222ec40de86b306ee157c1c0872f23563c9403a916f21d219846f18e5903a1040e14c83c30762062401f81031b0e2db40e8916722ae029404f80ad00b604340de837707022f7c1f580d304863c8475e8e911df2108405e824f828e490a121c107083a013c35990290e5e46ac74c8ec702163bfa11ac04f1d9e3a84784810b817a2dc2081c3b10ad6040c08581ed8d661cbc5be410b8376160414c8097012600fc93481890672042c5ab810d037a2ec459b81ed19f1042e6808e2b01aa04440834103837616040e6856b0532025c04983c3076200fc9348189188a388c78d8d3f018e285c08881bd06ee157c1c0810b03da379c11a81410fe61acc3978f170836040a11ac07508760fa487486628207035478d81111e2e040c78f844120a6054434b8243016e335a081c111020507b61bb807117be03948a9410b87020ddc0888c450c4e01cc2e590e917be454c78b82b101ca106c3948de723ea3c7c081c4db0a2e34f204bc0930786263c1d8813b020608d414c809716da15ac08581590d6640a439786c303da32fc78d41ed8ad62df2085cd4b1a7e10746a39238812f0ec44c783c3020608d40ad80930216025c1d281298252047a04bcded0762263c1e18103046a042c63381bb0c4e15ac14c80bb0276056c049803f0d060ddc2af838103da016c086811f212a1a6c06a81590d661cbc12180970876190c1f4424396fa3a4477c8f170836490a0f6c1fd017e0164115865105e218e41658ccb089234d20ddc62701260f0c01f8de30cfa162c0dd85b70c06150c0f6410b8762263c1e18103046a0a6405d813b02b6024c01f809f015a08c412b82550492016c8f786cd0d36043404b810b01aa3ca478d8ea11e12108c9214235817604ec0278189233e258c0e78fd11c0208c412b856b0d9a042c78d8ea11e12)) (q (ReplayFast.packedGroup 6 0x1b6e2aa8a5a86c316dc1b046cd9ab23332341c53d0d050efe30783be8d97248427689068d8f0bfc58040ff8c4a03fa35bc4c3096e21c2354c37b245d07465b681d08d3726ac44e450986fa1422341c389245d12760618f8f0939138e23c84e28cfb3eec27a91ce86830d04297881b0a65198e061850307d5155e2ab83708493027c34241d183a2092411345098a7a0e3c28446618ca2452232dc315055917e63148fc28ba33ea411545cd934230022c5c53f054d162627989088b0f21d425988708b0b0664113458396da319c11344399b9a10e42aa4581823e00f47b5456994c6472c6e6455588ea47fa2a1c09d0142143228ac285061a31bc58a450b8c1e190c23a86088a13183c23c915286270c4c18a80ae89ff13fc24d849906f2494227fc47708f249441c5849e89fb1514301854309c7494424d44dd89da2442253c3d310c112762808be2892f0c345a5448389d62482155c2ab11e10eee1dd88f285cf0b9c25a8a96890309fc81c446b955613c454e445383b2433a225c10f218511267d9843ba08a2932215c6690fc1109e2de824e8833283425d886284ab0954478440d9e6e38921f4c7610ea6443a1dfc47322710eee27688ee873f29bc2298a7086d323d427888ee82eb0284055817486b313a454c433989da2a9a19ad04910c10c2e4e884f113950bae2d28c6085cf13cc47742d1833a2e22155c4ef11e90a960d5853704fe3ff477342778b6e3dc212ac4eb11e5093e340875b0bb908ee3c090e4846b168c2b1421986920db20f6c1c31b1d075e30b8960839b16ec87241cb8c2a16ec5a7412384fe048a0ddc78104d6177a0c9c5bb0bb5062623a87ea82db0c74786416b8b320e0c31c864f15c1053e881874f0bb904de2df844b0bb504a62b485da81ff183432290af1db502d6307914f092e3eaa04cc03d00bd024e04981cd016a032481b827700be005c01e8099075a09bc0b5811e816b024c0e68299133e02642c3800b01fe04a40638463029e017c00b80af083210c421e80b4826b193429540b59de63abc6658d351b2a02d4778823900ce03540a490268253161c07f81ad0126072c04c85830b12002c09a8c19025104d604c811e816b02d466380bd197902d605a80b71d5503fe07f85870b12160c04c809303960eb452081350be6047c094c03d09ba026c02f40ff8126073404c80c700be005c1d68b5d231d024e04c858700163ed404980ff067a05c4402818881ff02647da81290b0e04d42c18255039e006c012819300be3e1c06380ff023d024e7da899f0016022c8cf8093013209e4112816d026e00f47578d351dba127c777849104d625d20c4ceeb1de61764757416d8016022c0498099025249642c38fb5026a267c8cf82250b12006c7df805f08f6032c7c884110a2904d60d6916a825302b40508c2c813316242c3808b0126002c08d811d133e062400d801900aa406c04c860702da3ed48cf81cf015202b424f847b09423e44175813502520b0c574900682532a1c094846b0cd214ba0b6c0990312006c80d811d0236043414c82b9057a06ec4cf85870116024c00590db206e089413c816d093e12840eb82190922265a0ddc1bb0002204a0ddc0990312006c0dd41d78012019c0f68d3b1aa233c4680842d048a02cc58e41bb8572406c08e811b012606ec409864f133e075a10cccd31c3e11246d541ed9b7238b467284491a9d06ee73e85f10c0e0b9419a852f093e204c8648fb08133062400c801b001606ec0f680992082467c1528b4283db162432b86510c9618e45a182a5051e300c16140998376062400d901b023a162400581ed0c92193c5a18639054a3ed404c41ed8376062400d801703da10dc7c89117094e2d0c285927109c507b64cf81bb0312006c80d8019023616240498013168612a415281cf015212740f682e7025e140420a8fb083db0a9414741bb933e046c04580930016436c329865503da08b40dd41ed933e467c15c88130caa194c0ebc08b206e08ba0c4c11b0016017c04d80a10312009423f8137203626848b58b430323497459a41898126046c02f849f0196002c064809d013e026c4cf811d0b12022c01581930322062425481d70c8614045a18653082e3ec20ebc2250b0e436c7c881d703762d0a0ebc1ad002506ee59a80791b3a2eea0c4c1910396064c24f85890b0e17c423d84a11f221fac0c48da91c1d06261908129057e14b411284fd04f2256c70b888882530894208852d06d204a427e8279130a16f455141298a1214b40948d5109fa3c547988e2f01aa321a049c00b011601041e183530126017c03080a1023606241d74093878601041a9800b0116024c0dd8f3922c60ebc542896b014e02b405581d7004a064c64792171b522cbc1688ef11db23bcc559865b14d506ee0dd83c301263ed4020800b0116420c1a9810b0b12161c90a8473031203d40f68fbf005645bc039806f044a09e455987f083db06b48f741bb8786465a0c4ca4d02170e541c885b31955024e02083c300be0d4c1e186290082485404d80a113420ebc15881cb0b06024a045c03f031249a4045805f026e026c04f80a118ce189c085800b0b0606ec1a989a106b20dc44d6926c82db36dc7158ce30892352a085c189007e022c09b805f013649a411a41078766042a081c40100660ecc1a4887d243e0dba049c9ad06e1) (ReplayFast.packedGroup 6 0x41b42db8001090e185c317879d0e2e1e4c37e869b0a2248b2243c60d0c5619ac86443eb83260fac30b862f0f223d1429287e087d7064c30b862f0f223d141f590e712710fae30b862f0f22121c246827f07d514463e58b3c899b144448e41938326185c31787931f661d6c43f44c18e0a0d3682b832c832700541a6906d252e185c31787990f221d9c3408f450982237c0c984eb11da14f44708b011d1e030c17a80fd07ce2022260cf4309990d3600a85b70002185c31787990d4a23945a9834d091a124c66683ea869b1b7453d40158592211c35d8015069a1fca00ac6170c5e1e4c2608014869b185c31787911e8a1e4c7d9832d149a491407490571f3e439c4ec4015821a1cc43c2834d00291aee35d874e895f3e3c25746bb949a03a435d484b89da2382423cfb108e6185c31787931f663f94822849a8fc3439c48e47cb833a3e7233fc6572335170631585a28b7f185c31787910dea09fc150879d0e2e1e6434087930dca297484390e504ce3cf405d85c10b7e1f8433f47bf933e09a411747b5913613b444f4015802a219a3d9c6170c5e1e7438b87990d0221e43df908721ca099c4388f3c85170bbc8bb828b24a11d6e84988968dbb109c54146c785de0a2a35dc6170c5e1e4c7d98f9f112d133688188e685170a2c0f88f8b05d20b7a21dc5b3193e479220cc47522be3732164c419108e106416484bb12320b24261841911f60cb41b28755248a24ec6028934883310ec419843b0592130c25d86bb14021d6c20c87f50a0211ec5118fe7099a288235dc2c9098610ec35d924511611aee16484c308760cb41b286bb142247ac50946bb865a0d943aa8a3116a622ea266d04b0f223d143c987750b8e3eec8028f4907a613340618a1c8877185c21d86bb0c5e1e447a286c710951aee21d88368d4b185c31787931f661d8c1968a4d06ca03a45f58f9f13850d3630b862f0f263ecc7cf8b3d0f221bd413f82a1069910ee164843b0d4a12ec44e84bb0c2e18bc3c886f504fe28d40888a4f12391a9625d88de887710ec16484c30a4a0cb4922906d0db9149630b862f0f2613067d98763065a29341b280e917d621aa21dc2c9098212ec48982c90c2e18bc3c98fb3087614921a6c0350c5e1e4c3ba85390d762d4c0d0878d01b20d34352899c8c5b185c224862e88771304261924508762742292c4c10c2e18bc3c98fb30ec611cc526849901d20d947cf8beb13c50b2616488bf0592149443786170c5a1e4437a87931f66229c22982ff10ed1b360f888048a4b0b2445385250c2e18b43ce87170f263ecc1648f5d0d9a09ac89f8adc8a4b185c31687931f660b24292897b2126229a292c2c90c2e18b43cc87330f263ecc29288a71eba3e7c7e08a7f01d206748ce8cf506ca0e0c53c886514e5149630b862d0f263ecc54782fd914e0bee0d58fc085930bec164826b227a230a17dc8af05930b2441b86170c5a1e7438b87910dea1e6434087931f6620c43da87b3189a114c13590f50a4202ec17e82fb10c61772238d09311210b2623882c90a4a185c31687931f660fac7ae891c88e31f2c30b862d0f263ecc23888748f971f2c30b862d0f321d9c43686170c5a1e4c7d988df1eba225a436d10310da239a438c327017617042df87e185fa2822229c6171f82114c33f42c98c560b24438826b0fc209d475647e18c2e18b43c98fb30f9610ec3cc876722061e447a2886d0fc10c2e228830a90e31f2c366887110eb252486889c890e3185c31687990ece440c4e2886da0de16c2224c4490f25219622883bc8f9721943e586170c5a1e4c7d98c0b10d73e7c45147cb90ca1f2c433c52512711f2e30b862d0f321d9c3e591031519219630b862d0f261d8c5c481ab07d5218e2df8a088f9718ac164875513c1091e1168247045d19e62908c4c8b632fc452644d39d8a32ec4364471a12621fa00ac6170c5a1e4c3b18b8917d61dd43c886f50dfa3ecc7ed8471002907160d581a71291064e94b850f0c2e237c3e587cd11ce236c476922909d6064c0e28137216e0c1422b83d888e33cfc3c8861704fe121a00ac0390d7614e430b827f1f3e068450282a1069a036400a8679214a11c426884d3228616c461d823f21190b4e169869690c322cc27688b6838b14ec2e481c48f0f1e1c481485d958e48322c5c53d0b1508f605d823c8d5314fc50d45958b2a436229fc53f0d51216e23b913290b304ec5a448298136416a40fc6211fa5207605c9274843f04fc10f44f7a492441211ec41d09ed061e11e8186901332dc8d348059c32432a2aac4ed15d510e6472884302be24aa1f5c8970a4a22aa080c55507d602ac08084388ad302ac2b444878a722d4c24385e88feb22d427588b68fe71c343b8874f22961d423f8c92509da242a292c5bd0a491f8645389c521ce27b23eacdaf0a15140e5018ac708ea140c36d837507d51f2633490748f8b11ec2808fe68f4b19a40b88bc08eb71d6c25984c110c91e3e48b84ef12591e1e27489048b13162448b4785913a13cc44d4771923213cc485475d9012298a398c73112291d6e43384bb143d161e4b385868eab18941d48c488ea32474279890e8e9f237c27988dc8e77400445a473189e6241a390c8b309e222e2386c8b509e622ca37bd225125517462e882268183030411546df865a1b7682b83ba894f42dc2d784f5094d))) (q (q (ReplayFast.packedGroup 6 0x4547d8849d117d011e023924503123ec20cbc5c3128506260239245008e045404885890b2a0e1c595805a81230ae40b88220808f024431580470b6a09c49268f6c820311cc1be85f881a31b6c52d8a0306aa0402023c0d1008e024408a90dd032e162c82640d1812219a408a8b7701a24434295853316be0ccc19d82ac8123011c08a862b012216d41788227045e0744655807303ae14f44bf8e8d06fa1a1490e81f8812302442d88046812304540238311012218ac0c48197a3e613747c786da83130c4415c8645050a3ee411a81891719011e7d88115008e024424e85cd05cd024633482b902e2160429940478122258c0234091808e09743b8913d0ea1011e08a85550a7a183404885b505e2089c1178a2517661a14023879f243a065c1be81f99342189c28591cd0a8647b20cbd0d3072209241ab8b2c8123024431583690c6641f480c884b0f3216f41328681178623ba066c93314c502460668669012219fc0b881738b021f22066c1150aaa145404880cd032e0cb408a853d037e19245ec85590a1209e43e085be819b0ae429e91970acd02467d88115019a19a40488657025a05cc1a340cd9f62045415c8555232e436c0fc81150cd20ae406641f9822a0ae40b941bf850e44420cbc1bf102607e40cb9208812319a408a85550a7a14542b38f97012222fa0e8c5b505e2089c1de81d10bee168c8fb4555822a04242c444dd88e618a47ec423585da0c3482e8bd50bee08d21dec5a31eda460412441d1962a07c42da82ed061a0a140e882b6825b0ae42154091a2fe04b4048430b8aaa2b2208ac1150e1a04541858015077a19a430b862f0f263ecc306890d05e216d48f884dc86170ef430b862f0f263ecc185827f002a18342798ab1214e190c91d88828adf19a431591710b7a14760b882c70add0ef608a8fb086171e1408ac95b0e42185c08a83831406256c31787931f663f9418586170c5e1e4c7d990930b7d0c2e51286032349075e3cf8c83233504564ad8721022a256c0eb851d1209075e30b862f0f263ecc4b3895b2066031208ac6330f321ccc0eb85b50c563db41b2895b022a0da422a83bc822b0c2c31987911e8a1e4c3ba81d70b6a0054178862b1eda0e3c2cd81e312b62b0408a84a72031114612e85de8617256c1b4862b03ae16d47b686330f321ccc1b2886483af256c464851d12b62324228825d03ae22e430b862f0f263ecc849896483af24b44d9830b03ad23264ad88c912cf256c7f2445192b63f94464845112cb222428ec4bd06d111464ad84650c5609940d18e3b1c860b1c28e836908a2045408d8a5a919318cc3c98fb312ca23244444965a1261c824b1c0c900c6493402f80f7093d256e922895a92c316d4117495b802a256c3e48fe10866032c234495ba48a0054334895b05e22ed42ff91970931256e00a866912b60344299817382e6018a4adc0150cd218ac163867fa32e018c5f880c70cfe0d1a499cc230201045608a8aba925b275c25e89ca921f144c2ed490d913a221484988b4920f068c59e490190c23e7c3da48f3888a30e2477c8c9131507ee2cd8c81013e07ea124d199049207ea471c66923e1198e33486628b1316243a882cf0ee115d62ba8ca491bb01cc037809b014a2e521d2d145074a08aa469c26b11a50fa61f48b8891a709944be48cf924e13b4486404594ae0112464c4f1110523161328b4e8ad315a48e391c88e03320c5b2853289cf1c0425443639ef2010c2738087081e02841b148bf95621372452c3c51a0921de1e7849890eb2adc2758abc90e3176c22284cc90df2214275888682a702a40fa82e302a63e2a20ac4171ef61052436c0150b9e28dc0b6456987de3e642b48e5c90d702b47ba46e78dce081a408c8110b7a2b622eac09f014217521f6c01d005201d412183ec90232b6c56e459b9022089a0b6c59b02d9219e280927e907b13bc41e48638c322c5a425d07d206a44f480c4847a042089215ac2b5095503be3218649002647bc07748459f2212aa2e6c4b70b991fce1a98f848fd3070c42247e1804e0e523e5c11f18411ece7758edd0802332a3b3c0b31fbd03be20b83ec81a30344077475b8196018a36ec5bb203d1aee056903a8d4b18a44df45cd907a130c12a437792de1732022c04519e9031627884ed123d011692383890b6645e47bc804506ee3a1404380a1018a0fc423644dd89ba24022dfd1dd1105149646484ed1199144642588dc899b1d8c3ba8beb21da450a241c483122912be142922b1341005600a88bf002a22bc46184878b7a121a246c501018611ec257448784d6427a229d24719ea292407a80f712dd0fae1818e8885fb01cc0378b8e802b005445382fd0c2e18bc3c886f50f263ecc4a182ff08a50bf600a88e88593005449a86170c5e1e4c7d982fc8327267c11740ff99ea0e2474281b506ed0056164819301fe0054086850f0c2e18bc3c88f450f261b9487388910b7e29743d94015802a0fac0c9848701fe0b240c9810d09de22242df88a0890f41b430b862f0f223d1487384cd15a903fe00a85b70002185c0c9862f0f3a1c5c3c88f450f261bf407f90e71156144446c40ff83260fac00a906d090e185c31787911e8a12343c98fb321ce22ac3f484eb04fe3e7c494848f091211ec0618a05198a0f9c29a893f1d1e03fa246c6170c5e1e447a287e0890f) (ReplayFast.packedGroup 6 0x425340ab83fa0c8c17980e70dee06e405584ef0d3647e491381a304c607f419186271c961b3c38881db064e070417a8e33057a03ec42082751a0d02ae0fe832301560bca073c1fd06460bcc1428655200e14f45fd40ab8d36068c14281fd12261a6c19186550ca2401c5fd853d0dee06e48fc891b16f220540bc883d055612fc0af8df880b717f474785b500b615841c0899f0c96017c927809f03ee08aa02dc5b500b602ac2ae8213120102ae32586010bfa17d42ff85b511920e043df405b8bfa3a3c32585b500b608b459282690db1016e2da855d12021d5c083907b0bfa3a3c325805b0116267c0be8f4317ca0cfc0f3405b820e02ac04585b90c8615742da840f1f22020c83d85fd1d1e192c30085f50c8a17fc2c883d501ce205c4cf805b10ee0acc2cc881106320c742158af109663052073c5b5081e16e4041907b232a17f474788690c0217fc12d80af07c6204c02d811701cd041e325907b0b6a02ac0418757020e0d0c0d6808b03cf18042fa8645133e0adc7a18599002a173c51b8c2e835b41ec85e86430aba103c7c8886916c606b4045831a835b16e45fc8bfd17062fdc3398bf50116014c1a483b30d3a2f14397839c820f190c2ae840f1f2241ec4348b6304b2079c0d68fef120a2fe45fe8b8310b22fdc5e2856d0176041a482c31b03cd096612c912a8637190c2ae840f1f2217f42fa85ff0b7216441ea899f10ee16645e088110bb20c7457884b318a502ae2da855d0c8602ac18d802707e21d5c207431b8b6a15748ca88130eae1574207835b063524063ab841688ef09c41778c2508ee3c0a477c59d1de5232630685670c92182245fc5d500c522960638cae90a7137c42947198e3201f21e2c3c5114922e600d91e091372b146238aca911322244da89a4911306ac4f44883803a03be322899f00be02840658fd501dd19860ce843a8c7b18f4856866090e311cc310832d06fa3f0a432c1c32126098c903485b8b262ba2426c2650386481c849423b9c9608ea103c265040d1c1e135900a840f068c103870722b9212e135826512f1204e0da81b300551fa61608623059507160e289c3034625e22a1c4ab095a11ec2a147e1879e465a3cdc9950346277203ac06f00ea104a250c4a10af9142e2858c468f0f2f4490147858632004a3a8c6690e791cce0d7828118951cc63988d851b1232546bc8d828e63044c7048ca31c0635e4702472184d621fa386c0ad21ed1b9e3f488328db7018c0bb80c723811aa68cf8e21044919fe00c87e08bf3018c06591ae82a7054c09790588a8f0a242a345f7871247920ebccf503ad174673184291cd5173616285c324a906fe0f881be8b372db48b382e28b2b12641be92508b17460401581b50d5111e63018e8d08f1030606085d08823267c20845458c5215122c4c2891d75160623a85808ad315a408445818c86183c5669096885f0dec1c689a082e709d42d28e46812302440b987c887b7442c05380a5014601d40388b790c8e19441ed9237085d15be0d581a71295129e25388888ad311cc83181ea8ab306ac0d38950878b00241e282051a4115560d381ab1099151614482b28a4b308c42d43478c9e195c1a345119d52325a284c36b0a11142e8188c968a13115463445038332166a062c0c50f0d129e27788848433487c10c44978196105a240c705021111de30391e8872b16f44384023802e008c1ca919488a302cc36044279f5600a475a40cd837203321ded22b0a023ac44334235846a00521abc617118508d68fc88ab20960e1c1ab82f10f3208d42db8426870f47e44534357a0961e4c3b185491b3a2e2445391fd11190d0645c84e9116d0ab630b8481031108d611a8249831206743764235915606240ce904b0f261d8c2a983651f661bb4156878483130624023902b046a011c0c4824906821a943654341949a03a40c480470667048c45d4247824628a2021c043048d0c461b28a028617170c86242ad893e280c074890082e7263c196409182e202440b94279910a13cc44141bf8a8a06fa138c4771f4107ee4fb816a82bb190c7c8900f002610f46f486470a66192c322824b23060cbc1a0801702b903360668189a3f20922066c0cd031105162de890f216d03360fd8249008e19a413c814504e203348fc86ca819b11d428189330ad203320a2c249028a011c11a91f905e2412c3c88f450f261dd436589350ade400c25342798cd2412c3cc8681028a0bc40b88fe10f9213d42228cd905ea11441a14271a3f21cc2124c2491155095e15c84968493092482587990d021e4c3b188a70a722fac44d8775025316f40944249808e228a0a2c27923f222ac13c82ad04f209240a2904b0f261d8c5e5836504e1092613c824920d6095a124c24905cf412c0d387990da609940f042ada0d6051213cc0471272011c445827920961e4c7d988a30d96068c7204279808e1cc2138ca030f6908d6023823484af47e4124c94f09e6253211ac731044347e43c241fb83f647e47f241fb808e40aa0c4c047127105168fc8878808f075c023853d144a16d40a291f700021efa08ac60d0c861f0423a8a0320c61422023c1d7008e062429e811523da413406884f5149a03a429285110b7e1ed4133879b20e20c2c37881a30dcd07e632187c108ea454a021c04303f5075e0c492450aa9074623982568313)) (q (ReplayFast.packedGroup 6 0x2f2421883c70afa39b2006c00d007a3352018c031001a0cb2018cd730066001c03f8cb11f8e16dc1cc800d1cc200c40408bc7179212b4280850700020b7c2938dc90132399a03fc3990062143c040807f1cce35cc25685010a0e14a416f8dfb02423722019cd73020a39942118007190232c40068e6107fa00cc1a48e69076a00c4287808104360bdc393872b099619ec7bf871d06de1e8c2648dc9046a037416f865b026504160038c81196201fc73383990062143c0408d73020a17442948dfb024248146e4412182424762082ce69001a39841da80310a1e020410d872b1efe1c743d184c91b92062406e8de480ff39a40068e61076a00c4287841d00fe02dc3968458801b00344c78e66801b07dc7318e69076e107422280310a1e0204003884f022e35cc3e48dfb001a04ec05d8231020a1afc6688261028507de003924d078239b206dc3f30812036c22c41e98276330c08286be8287377c72d41058e4a3fcc1cd80110209026619486b480ff001c1f98401190232c2018c0ab0062001c04c4031806239b403f8e630e0a0ec47338485000e32046588143079e39820a1c6b50066100410c407f87820cb2018c32d079a119400380311cc610c46764031865a10147328423081632d4658814300a60fcc0038e6d1aea37ec6b9813b0166020400380f5100e09a47188e5b006201fc102868b0d0e110c814881d04661e8c72f82131cad050e196837f1f0502060408dfb0286118c68a416781f603e40708498828739a40888d7282732e2c213412584b21c6a04ac4010e45001e09280071cc20aac0658e67016202fc0638cb11bf639a46b985230276050c68a803d012a1a2c814874d0f4613146e484851cf504960638dfb0103020473440078196399c0038421083a07dc7374007824a001c2fd8607013601042558353218e26847ea4125843e397c0ad80c9067a39a40648e5b064a08dc09e80bf19620aac0658e670a4602040338767104201643dc40db8836399204ac0cb142a399a003c0bf1962032c73380071cc2100473480c71bf6148c15580b1142a1a3434886c50e8a116404a8a330103044c6b94007800e398c04080a1178e2f241a983c3094239b2003c0bf1962019c0638dfb0192396c73480810196399c05882bb1cc2001c1f983f91cca0d548ed88530996372409c8167024a036c6b94167883a014c291901303d229a435f826102cd001e0658e67083a031c6fd8e69055608f43a18741170a1a2400380bf196202c403e42bb818e37ec05f8cb10196399c200872d0479096639286b48103032c7338e6b0102145c73440819cd60aec73180bf1962020410fc0c71bf5020603380530196399c20f82ab01620284040821f0e7e11641f983f90802399485f8e60810309640658e67083e0aac0648e5b0466395c16a87430e822e14344808123563992040c0cb1cce02c404f82e500fe38c435e81fd01010b961f984010b960d5473042d58556032c73380b101422f1c22c83f307f239b41728e6484b339bc12c82d485cb30342e585d70aee0fb215dc2bb05ab032472d42bb8196399c2ec8e6f1cda15e42ea42ab8196399c73483b9076e39847318e6d019225c412dce5b0bb239ba12cc0cb0bb2399a127c5d91cb5084e5b38dc883ef39b44b88e6283cf0b8472b41e5966e2cd432c41ad834606b43ce41cd8c3a0bfc2e190a881cf0794073410784ca069c20640e78b7a0b542d687030bc21ebc58040ab8156073487e40ab8156039c37b8235244e401c3218fb12122041c94b8277094e1e1c8794107a1fa02ac39d8f57020e129c0008fb121fa02ac39d8f57020e129c2db80e70dee424412787ac820f1ebc38b90fd01561b5c39d40e7820e3ec42d9860d01ce489c3338c03245a401c321869b04ee129c87e80ab0e7642444f986ff1f36424a073d0fd01ce07362de909081cf3ec42d990fd01561cec0e690072122079c34d8b3d209606743c985670eea180c29e80e70f1d079e8038fb121fa02ac39d81e7060648b417a861b06f60e3440488c5094d079e055873b21fa186c0e68b0121210736055873b0f561e5484041078156041c00a9226820f041c94b415f84ce402a083c0ab0e761a6c87e82ff1f6216cc3838c3d033a46843c740e78cfa264a055c0ab244e057c0559227020e039c37b41078156489c7d890070c1a2e0429e90fd020e09942538e8f095e2fea0afd0fd0f1e0b3c8484107a1de4242073d1f90d3502ae055863b01ce43f494b81070ded02ae07386f70c1602ac80386431f62057c31b82bb0cb24a5c2db9091094e44ec2de90fc82bf057c7d784a704ca039c37b81a704ea06e471d415f81ce1bdc80386431f6209dc94b90fd020f42442de912d03561a6a073d0070c8602ac7d885b321fa2c0c94b8b8101ce14fc083878f187a0bd4497869b050a0b940af812b0b16129a083c5b30c46182c3218cdf0a7a10bc87040e78c16401c32180ab1f6216cc32c90fd16064a5c31185930c6e1e3c61e82f5125e0a1431e8e3281571a6c07380ab0f1e057c08341ad84c61b540f0417d8346098c0be415f8346098c0af817d8f061b440f0415f839a4242083c0ab252e0bc4176869b245a0a04253878f214e1bc43b58c85212102ae055929705e20bb434d90fd245a129c08386f720fe489c0d18b9c820f48b414084a722124242055c0ab01cf) (ReplayFast.packedGroup 6 0x35cc0178e651cc6036c8d580710d561cdc62a84cb00a639ac26d8dc9006237ec0a68149001a345406a802f1cca108c0368081026239a405b83b71cc2399c7368269243a00cc72d829f1961014e731802f1cca0d3c2118d730076036c1d080530ad6173a029ce63005e39941a784231ae600ec06d83a100e21aac39b83df18aa1ac41a291ab0762001c7378bd70b92171c27d8e3100a613546e4405380a600bc732806d001a345406a834f006a19c40bf80311bf6054439b8c550996025472f814701be05ec0908e6681bf0c8c18482cd02610256170825080e300bc7328e631ae600ec06d91ab07620d3c211800d1a2a0354029806d0102001c5d88d330f46486c14c8e6b1b92397c27d8e31006a01c41ef87390cea060c34c8e5680e3001c0388729005e025206dc00d1a2a03540178e65069e108c04080070e4e1cac39b8f7f07be2ec469987a324360a647358dc91cbe01c439480958d322f5a01dc02f1cca0fcc01d80951cc100ee01d8e6707e600c46fd8007079a12b403fc52908cd00ee1f9802f1cca00c46fd83f907ea32c43cf8e60806301fc01d8e67017600bc7328031084a04fc036800d1a2a020461a8d7280ff35cc118803b0062399c28d80bb027e0204003807f1cb6036c81486c32171036e0068d431a2901fe0068d1501aa00c401d8e670a3602ec09f808104c205a436190291a6501061fe8d5e807735cc0178e65131e398401880df1962267c0068d1501aa00bc732842501020ec41e3803b1cc500ce0388007046202bc21a8e6f048a08fc0f38e5e8063056c0178e650062108c731841b1cce00341e380331cc2003468a8e690922056c0178e65010235cc08f80d5184205946584033823e13e2018c031005e39940ab80e1196100c603f8e6f0066397c7358007178e2f240a18195006208dc9438e5b0946010419b8e6c8083003468a8e6b00fe39bc00380331cbe050c0ca8031250e128c0aa8dc901ae35cc09e8e6902b6020473380410a46321c65881e91cc206a4731403180fe39bc0198e5f1cd204f40178e6500da426c34487350d7e00c46588081146605047334031827a003468a8081008208a4018816303fa396c191870880ff0414730807f1962263c020407f82b601fc0828e610066397c1228e6902b600340d48e6300a6036c90e8e6681b700bc732806d000e02ec291869d0e8a036c34241a987861f2a082c105032b013c6b9416587fa33f2082c02f1cca01b40198e5f027a09140068d15020a055c65880b307fa488484d41578762267a082ce690066397c0828143817602cc7338cb1028337447364105805e3994036813d048a0d2c0068d15092200dc7f8871f06da0fcc04ac3fd07ae32c2019c00d1a2a39a404a8e61092239ac0178e650102001c0198e6f05521ca4658807107fa33f406b8dc88067003468a80951cc200dc7358157000e00cc2198b471cae00bc732823f020a206c038806f1b9232c43d883fd0f1504160178e651cae16a473080071cb639b41e887571c622c8c37083a72252065204ac98f006701046588e691cce39ac0178e65001a345404a8e63020a39841fa80330281041673683cf020905061fa91a8820b010403e4095800e01bc3948e6f02ae10f4057824b049d01fe00683b10f9501f64cf8cb080bb0ecc20e803b9a661acc397821a805f00bc658803b00fa39ac734800d1a2a02040038089080e10247338e610772145c24884c5001a345402e874a80fb01fc0178cb1081239842038e6707e639a40068d15012a01f4731409580fe00bc6588095010a101c1ad8104824b0f2473641059cce39b41e48801183e096a04ac02f1962001c0d4407f80fe007486f407f805e32c4003808880fb04948d440338e3e1d0c11e402f9cd2003468a802f00fe37ec059807d008239ac0198dc909be3d4c73084911ae6112c2878d52806701fc6fd8041006639a203fc07f00820f1c04a8f9081cb0d6c21b8f8501ca346c93d812e81cb0d6c21b8f8501ca49c4254407f801a0414730807f008104167318e69020a35cc0068d15016e0104099c8031cd5041602083d11cd902de8da8f81236501f60068d15005e39a40408007016604fc28c86c1008205941f9807f0d8639845c291b31cc60f1c03e4095801a3454734800700fa1014730849106b610dc7c2927b0996003468a808109be35cc6e481410d7101f621b846880bb3fcc8da8d728083003468a804101aa35ca020c095000e49cc73380951cd204cc082800d1a2a00bc040805d07e6010407886a70e8e3e64735851709890106099809506aa01741f98041090a050c1c8405d9cce025409980b7001a3454017808100fa1a2c35180f1090a01740a1c3cf1cd904ce04a800702660ec49264133812a003468a802f1cce3994003844d24e6398a04ace671cc202541dc8e68812b399c7308081001a34547348011942a1a2c35180b709222674008809480bb299c65880b706aa398c20e8007008201740068081000e35cc256811f180e08c46278def1b9104861db8e68820b0ec4003924c81c335cc06fc00d1a2a350c355868907fe2dea03fc35500820f34695403382b6003408f8d731a2a035c04084f91cc2267451f869e806302e489a400d9ae600340188007109e045c6fd8e6701ba37240a08e6901021e8c81486c3146500c600680e101be009c0188e63178e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a45268c0a80673ebc5b982bf000a187c33386390b2e06ac0f48033015a09fc0a1926b2496308463e822503c63f8c1f485bd058900ce5b982bf000a187c33386390b2e07a407d81ab232e31f43ad90ff1a22087c67d81131071001601986670c421dbc114800480a301448e9400596e60afc07d80890cce00cc3b78ae30c423ebc8a287e107a20f240048105095617fc00281b91b3a34246888d0b1a1e33cc6738d79013100160fe8177000a041c0e1889305ae22ea083c91709e609dc4844105a23e12b2044c66700662b8c5b982bf1f5e03a4044849f24aa02b460581c303ba14dc083926b0002044416682c50b9a07b4584830b1dee0414182819f0eda1d943ba87830bb6177420f825d04da3f8c585910f025216dc3fd8b6882232dcc15f8faf015a225416280db860607b2044c66700662b8c5b982bf1f5e0d946ac9255015a302c2e6810480672dcc15f808918fa00ca056c833116a03ac449403396e60afc8a28b73057e492c33386210c7202b4019859e815b2dcc15f80ad00c6018487f809f003607cc3228b73057e188405686670c72182c61882dd02d2018c05083af0db6150a056c0e90c422dcc15f80ad24d638dc64881111062074c41a80db0c0e21442559163003a018206dc62116e6199c305864505da0cc406d8f8b02d20a9c304847b0fd5074e1408142815b11cc24f84ab03de12a2044c62116e60afc7d781f71e72074c70081d51c42006c01488b9013e02b41d784ab149a11ec0438177078a21ba043c0870112000436c41f78c422dcc15f8faf048a08fc126924b232e30840318c7d0eb6031c37381f703b233ec68881138226339a11fcb73057e08fa122cb73057e465c5b982bf047e0912126cc4901f509169258c2117e231f43ad8d13001200141028d02847f018c03080a124cd08f668e8d1f0772345a119d0dd01b5001668e80091a32001468b41dd838614dc0d58e270ed21b540ee4231a28a254c1174229865a0f04624421f9a1234441dc8d0e84371fa48de42198e520d0a109c88322d50846292836283f309ac47241f78e62382c6c5810f1a5d07a63f08bf1093d079e49e81e7192e1d847a2889b09da142c57641e7958613b4573417b82ea05ea0f0c7110f0244ba0e3c26b1bb106a633285990c721fa47b941a584d60a0a090c1212095065623a86f901a103662de90e704fe186c3d48fb30eea1e347cf85ab06a2036424486ac830707ec438417f833a03a467a8046811f023c023417b829a0b4a0bbce010d5105ce15e83da819f183c5f9407f819e01fa07fd24701fd05b62e7816c82030e0c080416b88f6198a0b4c47d0569059630781f882c7191c2b4405b8c8e016a0accf5b0155055e70a812e829f14dc2e187a90f561eb43b187650d02325c66d83b30bb5052618180e68103020404183e50625051e6108063232e125a0a1c2650346071c8534037835609ac01b41418b86427a099c4d3112d04c65248046824b0fcc0c441218f223d143cc8681028900be2cc802e823f11e483b4105a18a2c1464b40498706294c02481668207056c62640f38042005c5d981b681e30a1415b40e1a0961e4c7d982970f69037e437851f120e1fd206dc30f1861034e3068f88812b131c4d381a313d501f62aa807c812319642f982e2811b01e45dd408185de139430390fb042100c60038031127901c615c809080a716f45b0403b8b7609ac0a7403985fe42a201acd9d007200ec01a91fd04ca014c2f08e1d0a99014e7a78539114d00e601d80351b3a1bb40dc803b006a36747ff894912aa09ac0b989592116427c1d481c10b7232948a34035807606e413a884b00e216742d2856b006a00e40408053023a37d2029c03b006a212c0294081909606e413a8e3b00a7071419587130f2a412c49c403983720b2c1d883cf02ee0f2401c403580e21694029884b007606e413a8035059638ec03e84bb0f360f3c196407d90aa068c42f403580e216941d8859d0ad6212c0dc8275079e0f441e4803905860a6401a40399c763a947558ea70072040c43e8349197a1c9c513808c806b01c42d283cf00a6212c0dc8275023600d46b58ce91b06124424f879a806b09d403885a50792212c08d83d1079e16742b58053037202040ac86b30e5e00d471e8e4310fa38fa01ac1590d561a8406a810d00a600d403e40819a4e34a469680d310f901c6029884b037209d47238eaf05960b0c14c80711b1a046c69881a5021a03540ac86ab0d4201f624780f080e309d44258eaf059604747064053909609d402982cb1d59014e425803b00a6071408686330f3a1c5c1958d55027a1e6434086d30f261b946fb85dd0a421084122807114ba01f402881db0ff901f605d8a0880e302ec3f687ef1411014e42581b904ea391201dc889126e234c01d8957006f179401b403b91a622a472580378d9e0782019c00112c100c68dd8ef2805f18840b58ae90155003604f824d0b19001e01981f7006604940068d151cc200bc73280071cce0fd47348491077200c42088a968063003424f4007931e35cc7348e6100660f1c00384fb1c6201f40068d1501aa013c0178e65069600dc0188dfb00da014c33886ab0075014e0178e6506960ff40068d15092200dc038837301aa00c46fd8081034203cc029869e80e3003468a80311bf61c6c029cff3007746d409940338076) (ReplayFast.packedGroup 6 0x245400388f10d3e06041b3866c8023017c01e8d35249a3b740168019002e006c031899f19960d240088eeb00de384c059806d1bba05540978d1b09963ba421183fd0e320f72036c99f1996018c02f801b002e493476e803d1a6a0044775806f1c2601b427d810d01ae3bbc24883b5237233f409288fc80df01fc77784ff169901b621e84331dc23bac008d24d1dba017c01e8d3500c604344cf8ccb07660044777406b86ea2022034c9410b7a2512033c0710155009e3ef87e7004e01b403586af2095009e033806f0f9a009c3dd806b04121b8c3a9806d0fce16bc3ef402780d21f643f18665004e1f5c04184eb00621f4a034c02709d21f5a013c7e7004e01b403587df0b5e1dec381806901020b643e3408180de0292013c0270fbe01b403585af0b7a1dd4032c7812235009e013806f104601bc3f184f113822092013c47b015e02143f182ef00de01940348067004a0064013828d025613dc8b98a930102162464e80ad057a059a042c0af0fc6182c864808305de16dc7ad806f00ca01b403580ab04e20214015880909be0b848298e7f1d36037405387dc815f020c17787e30b6e3d6c7ca84e107ce019405786110c321f7405580dd810a431c3ea40af89c23e543ef83e70fc6020c17785b71eb601b40358e9705ea202404287e301060bbc2db8158810b02142db885d159a0e2c4148414814f170c2dd882c814b203c16d87f6810721a45b1406f800a1f8a021c2e723fa22aa01ac145114d00863158034801b0034038906d00420d3400a88ce801b029c26085b7065a00840068393080a19dc7c884ac801b01c401080a70982293407c80a50a0e0b7c000923104e201bc1af84770a0a020c05780dd06c216dc00a8a3702da003427e8b18801b189452680210c1e453c0218f8d00190296053832d081609c42608a4d004201c4239852d09520294428862502ea21ac145886c81f301c406e80a70b6e000430784130a4e1e8206ec6450f09029e526802100e20cb482380a7002a030c46740a780e2005481a40a5895a1fcc254404380e20004239860f0c4a3e1c147818d0b0900c6000836100422ed440f40218eaa00c40388043046a0cb41c18021063a173c16388ee8087010c5264073a14208ba021c32d00620e0c0398705070a0dd401080f901ba10640218aee8137030c280812680e72934010832d070a03e406e917f07061c1436540438ef20622018c32d004201c423980050c4212ac1e082c10c7d0086196870500620624021800500420654467402180420dd4239916d0002386440281f109c5010e010837508e645b400080730d9a29340ca8705006206241c1836501360004239860f0d26029425584a900860f0427a864f0ede079a052c705032a062431088ce80e700c41ba88dd250900c60108375070611cc8b68001006239d4402403181360e0c239916d0c1e25b43108705032a01c41c188cf046a1b2a015c02b218e47ea010c70500e20f0c8ad803100421aec08540218786456c0188a4d0e0a06241c18071000204440108073014a029c8bb81130ba618140028b451eaa24f4405882b03ba1ffa088c0f506ea11cc8b6809b00e2494486381f1077e0442089c31f167e4a0a088cca50446066a018c4730d262934088803107960f0c8ad838308e645b40388113022e1aec18c87c90a19045e36381bc822703d401883750706026c239860f0f82133c7d5411180620f0c1c18ef50b3900c652681110efa0f0c8ad8375070611cc8b6809b0e0a01c4000860f01ea04e42fd8fc9037a2e2c0c5811700b20f5c25690df0d2a044c125822b068e0054018411380e20c8405783970515044608d8a4c82173f545878685168e089204dc32d0bea0f0c6244071a3e60cb41e18071020a034c4af818503d501c608291f300e218a42398705065a126c24083790236024c159404b8096028a021c09b0085034e069924500b6190c3238473149a12641be83ef0026042c8c483ad145e05746f487012029042e2398fc52311034e196807108e6034c0804107800a01c431484730c1e04145bc8173057a0acc3238fbf03d50416526847323d20cb4051c0ad01f1026e00d850280e30cb49188289050e00040518a4d01f207ac04d80a500e248fa051c62908e648c4143828901463d9c01540a38f82028c26e40ad8c52042c00fc01f0032018200fc027003e0094928810502223e5c33f80ad023611fc14480251756041a056c019003e0094056805b0d1d0446314810b87860fda082c11b033a0412083c0d322d104161448545004e0064012801f24a218a41fb84e7087a46dc8b483a9021502b6306842f0aad022660581a724d500ce3128c76800b2dcc15f86671f5e182c002861f0c72165c63b80330112492c8cb8c2100c6018463e81e90eb643fc04f80a1003600642ba80ad1142083c08281111fae041c423860905ba0892088d16b18621f0a083cfd70c120a3c16e8e3710f1041623d89cf0a122272056cb73057e199c36d8638813315fc787408996e60afc7d7861f0cce18e42c9859711ee20c4925919700c62fc40308c7d03d21d6c04f801b1816277410f81cf097208f40ec8d2e80670014333861f0c72164c2cb8b73057e3ebc01988f70112492c8cb806317e2018463e875b013e006c10f81cf047a07646978d27077234b2044c6670c3e18e42c98b73057e)) (q (ReplayFast.packedGroup 6 0x17c404c80670382020c12e860b18320cec15c8b9916b201f442480af0f321b4c0ef407d8caa1934329810f062e0792033c07d0c1a02540dc8083009a182c30780911112033411a879b00ce1e9405540678c1a182c01a85a500cd01f630680950372182c30782c71752222403e82350f3612ec609409581062e44026860d0bde17ac30580950b4a306416380a704de0eb47da858e814f183c90c80aa812b01342f886928123183430585f1177e1a4c2d240838122020c04a870d0ca6195417e90b3049649da048c0830e1a013430582c3181218342f786550bda19343298015146e02448cf90eb228d0256859860b058618340dc8ba9038a251c59f809505fe3022041c5f31bbe092c180404d8c1a182c2ce804c80f71834307858700861e5a03ac60f0155019e25b8c60809b173c635804d0dba24ea026c5bb032d01164448b26806b00d400288db0106226401a80450cca38d4033826b11ee17943888781189a45342ef4045814e01143fc80ab006a182c02680a7020a02aa022c07b11b60114041404d82c62de2022c0450156029c03a803501b646842c9853d19be0134341918b02ca13c41ac40db80ce011447b826b0bca1c443c086790bbd019e03a8035033a468406d4045806a029c0228aa9015601d403388f719be14f41c4838f06fa2a6c0b2833880cf22840338a71155a06ac2f28781223616f45554067814e0a6403340a780f6236c05388fe81b706ac47b40a791620bfc05388a1015603941b4847520ee046447b40a791620bfc227826b20f21c5434085130bbd020e02288f880cf00d47d78a0e808b23fc02280db008a231c03a80351fda39dc46d4045810600d40228067000a25ca033c08300ce011494a8968808b029c02288b10ad603c44e0803481e300d41dd825517de3a14923811e81cb0a7447a40a7806a1994022c0450155019e0418075006a182c7f680a712e627fc385866500cd029e2e18c3d04d6177417a87830da222c40ef80350c46070407840838b8622640538075006a020c7f688da8107226404180e50b8600d48798265034622c43c087830efe3ecc3688f4522ba0a440ed8e89147209f40e082f5055d039644c85c3014f05f487940838c32070c2e190f30f061dfc3b28f450ae6311c1cc8afc80eb226403d88db0cae192403a88f70c9e2ed44408657006a192403a88f704ce23fc2d9864f176a01ec0d1827506d2057c4588b79014e38d42ad85cf155e392203ac08300ea261c03d8a75006a03947258aad0e221e0484380171e7901d6041807b0cae042c4b981af14e616f48848b8904fa178c140875f00ea28e2085c0830222260c2de810a822308ec2de88fa821715bc89640a784361902041c5b7010611ac04185b700f606ac77d87630f02029c2de877322360e7a053ca75153e0694556408391fe23ec041829903fa441c2f185bd03560fa489691252246052c0c340838b6e01ec0538a0b153e2a744138a6f04fe16f429c90e705fe3c4c08587a90f5e06c40d08fb30e2e41cc041410ba1ce454452740a7814e00d427984ed13822a82053c0350a9216dc40f407b800a00d647e803511fe23ec82587990d02143c87785bd1e922afc11b90d5083e02f43e8807b0e7e11641f986df096900d644c88fd014e23dc0558101006a011603888b0806b029c47b80ab11fa00d405787931f6622641b48881008a03a40d18296806b029c47b80ab11fa22c430b862f0f321e443408f450202228401a89d482032cf40bf8122814f23f40808235015e1e447a287990d0215240218983014e05144c0410180ce08d203ac7770f5609ec64440238046117c03a40f98b66438c098845303ae0e2410840e59c96078206ec599237903663ba887516362ae205bc0b70a7a0a1491a86450c1a02c41b840d78c4646f2064d18b24a215042b080b50ac502de0d981be80b7016c91e40b3850a48d44048029048502be3178615209602bc038832d016626a44f691fd02022bd2059c0af065a0d9452680e900e218bc2f185e1209602cc05b89a70a961da437980710526256205bc0b3209622ac8fe8938816702bc825906d022a24a4825816e816306d47478046815f412c05580ad8d4a0722053c8f70086261a052c32b064e082c09e8450812743443f840858b6645ea028c20711ad009e01380508107009c06c4081804e499203fc027141101ee013835c80df009c1ec406d804e29a202ac4790b2a126a020c5011fc100f60d78bad1f8100b631787931f66419c466401d8b6a1834385401982ae3ee200bc15b220100468de80aa800f001c101820517b9001e5d082011749000e4cf8ccb000e02c406580c9018e3bac7578017021a01540088e131b2a3bbc2918ccb027609cc661800312ed005e00380c71c260324757899f199631f45f88e4f1a6a01ec34590291a863652008c1fd040a2f3c84e8e4e800f017c926803d1dba34d40038ef100223b8477780b71b2900460038ef100be00f400c924d09f6018c4cf8edd1a6a3bbc248810d199600446ca91b50d561cdc3508e071bba053409780e509963ba41fe834b084a0f72008cedd1a6a3bbc2488ccb1c2604fc28c8d5f00820fcc3d981251dd23d8c21891b914c6246a003c02700be00f469a924d1dba13ec727802d003a005c00d8063021a0044770916303a2365477790db0126013c06a8491133a) (ReplayFast.packedGroup 6 0x14ac22285de805b09ac0074017802e20fa011c36b006900860078929090e2492007c00f11c100762a48020802f043400e8035002e00b40118705031201244904023804600b400e8017003200d449089110aca3d0c25d83d3124637fc492402d803a00d401680370e0a147a01bc7b5005b005c00e8035005a1c14124402d802e08d4494906b110e02bc3cc86810f26244403c8ab0802f005c4938887003a24a401a801908c2248c30c800f11c2227c2e18267047600e449088b70b32035a00bc01d006a006449384611252003c47089230c32170c01688cd05f2343400b8862805b249c0078019021a007401a892908c2248c2e181a912422384332807b120624941fd8064803b00741d8889f124e31cc26186310f261d24016804d122231b45de819d0046179c24a836506d610ec490402d803a249c63984c30c621e4c7d9889f021a2934196923101d2028c7cf88b6803b0064739801d1246003c470889f07620434160810904d603ec0268911125212e42e18d2f1eca353200ec00f11c2227c00c86651c6a00dc4904019801e414482a801d00322334494828101560be4038888701ce249200cc019003b003c470826b116e24947fb892880330064494891f003a24944938623001e238444f85bd005a0af4135883f21ae13bc3888715122201cc34089211ed207ec01a402d850a0ac200ec01905ea249449489270b7a00b400e8886805b227c00788e104ce0c9c85480ab0e22178c7d98d590525007608380aa8033003c315866b0032001c44f892123fa09248648886803318ac00c800f0cd6007200cc887015e1e7438b87990d02003c470912f123d003e02e891f005a249400c800f00ea019c4378207244500b601689250cd2003c0228059124e02bc3c88f450f261dd44948645050a0bb458a85150e7a078c6448b1b15c900b600c800f008a016449380af0f263ecc494861303120674148802d04fa0bb458a818b0d1e054a03ac019001e011402c8927015e1e4c7d980751336457452c40758032003c02c89270ab21bb200cc8a700b2249c007895121a224a2007c0750cd2003c03d8019113d01ee00390c88033011400780750cd23d6415c8b151f720a1432282f100b2249c05787911e8a1e4c7d98189033a083410a8297029a033c00c86fb016e0362007c00f113e0164493807500b606240ce89290c2600b2007c921008a016449380af0f321a043c987631252003c03cc5b7072a249203ac05d123d01ce0d585e480cf016449389290c2600b40ce80f90311017602c89271252143c02e8035097a1154029906480bb02ac38280c480b33ebc022404d81d62442022c005124e0134022805900ba1ed4080886080bb03fc02d80e920aa048c1a040598156016c011404d800e0114494804d0156016428f87f5004609fc2d98c8b244605244924059809a21ba02bca530e0a03a4047819d01c10136022804d20da2182026c045020241b43da4045846a2482011cab11221003e0c482d10fe1002614c82c8800f001c32a864d0c1e194c00480fb0f6e01f2004c0090bd617c459c808302360642004c873174600247be8190801300d40038009012221cc61b83b918ad002601a800710e6310c1db8c56800f183430582eb000e31940268bff18c20f442ec8c50800f17c42f584a90106194c32a80070c1a06e401f83e103160e9408d804d00e602fc5c58a17011600242f585f30e520adc02b4007801e01e4003800f241603a40048083009a183432a860b0ca62eec63083d107920f3c6288c3f186622241178227017e20348a28253172604345aa813b01aa017462e872900ce15ec2c1400f801217ac2f88b390c1e003c07d8653009a1954011822f000e1834305804480474514007c0830caa1934329811b03c9002602686550ca62ebc0c9899f0106003c08d80070046002404680070c1a182c4444009809a2c9c59482050011008e305888e801f001c041804d0c1a1954305860f0ca631f4610822f02c2025402240078106008c08e80c7009a183432a860b0ca6001c0538231228a003c16580cd082e0f446304007800e020c011811d00ea04d402c875a80eb001c0418023142e047402685eb0caa194c2f8807b242612941178227087e094c34b40598bd617c47fa8134800f16e427a8abf009a195432980830046285c06381510946089c08e860f00b201d4406800680eb215c25d899880b301640118463166101660418023142e031c0a884a309ea047402c85b900f235ba02cc04d0caa194c113860f00f22ffc5dd8bed03fe215c4cc80eb12b1008e30785b900ea13d404c8abf058a01d4220804d0caa016407980230101016603a809901d2029c02b8083057201642dc84f5157e1ca44768079009a309c5ff83251725015e02c804d0caa193430580570f7a0862053c09900f20134306860b17fe31842d08baf0af62eec0ec8bd28133020c30686550c9a182c3298099014e046c2d281e4814f194c63e81470311026604180950bd6195432686530be22ce40f240958c1e046c07d407580ea193429740918c1a183c3d340839746117460c40818bda48ca003c04d000e2c4458381ff161901f603c81e480471834305860f0ca6008c0c487e480cf2d545c98c5117a6309c61f8b31053602ec120841d0101013603e8067010601342f585f305660cbc904407d809a))) (q (q (ReplayFast.packedGroup 6 0x16c061808080870204321803700ee016c2de8b89225a1d8c3c090f3008e00e40244027804e41b4032805b010200542e780c3011614ec2d1803507a62a147888f21076e3cd2013c0430116016c1f9850f076215943d283d3002a01945f087750f021ddc3b2853b1e22177405e80790c322f9c567857119b610a40a580270c69010e02d906d010216cc02e838108be010a02ed06d0b4601942e780fb00da354202dc08d0156016c382805d08ea29540748389005a01bc330829680df023402e805b0156005401b85bd0e0a11d4265803514aa03a4016806f003a034c024807d0de101be2de827f0c363e7c37886eb0d023d1437a813721aa177432f865d0542115422b8237060a01ba046c03700b602ac382803500ba000c00a831119261154046408f81f605e421c8c0b19fd000e001893680a3000c028408d800624c2034c00300d1022e001893c810b000c4674081800614c203cc003152901de001845a80db000c0b0406580060c7202ec00320bd016e001903480af000c3f2404d80062a02024c003111d011e00188ea8083000c46b403780062512016c0031151007600188c0802b000c4a04013817208e401b400984d62572001c003001202ac00980c48013000c055906d0011000e016800920da000c0048015005a00743c980af06ae18ba00ecfb30dca22444a18265039624fc7a1821711560104319915d202e230c0d688d903c62c544764015805a002402d8015003a000c056402d805a127401680090c86005491e80471f9a05ac00a402d800605bc0074003805a0134024800300120134007906d09d6237c2438918809b000c35280148007000c0b8904b0f321a043c98fb30dca002402b804d04ca43440d185df0806082c14b844500ee1bec042890a809b00b4446904b0f223d143cc86810099015e82587911e8a1e6434088a7009b42dc86a84f5088a2942001c669000600b482587911e8a1e6434087931f66019485b88f321a9012604985be800719a401680090c8a0bb41198751008e1a3c02a855f00ae013402480031f7201e4097404d8cd2095c026405780da09e2026c0031406015a016c009005a016c2da82f100ba1fc400485b5005a016c82582f100ba003c33490ef22e2097406081e3214500b6004904b0f3a1c5c00a808d011e1214275808b0102003c0168487245614f43e780b10099023e046862b011e121c00688de811f412c3ce8717010102360048015016e00b6016826b090e050449d408b8ee2121c3a7406da1a21dc2032c88d114e457446a404396a214048bf852d14a205ea016c8e9059e239a009c0130012007438280030c521604047401d8e0a0072009c009248a0024009801d81a6000a009c009008e2b343e086430026000c3478fcd06ed004e8088009803a0024445893921a224d2004c009003a24e2004c01d126a004c17782cd0086412c3c88f450f321a04309862b216e43bc86a85bd1602121c136825f083e052c016830705320024334851d22e100b600e90b50fb601b2009c04300260004016801d21de121c12e88e50cd245c409690fe8027004c17884870119004e009801d11a206240ce904b0f263ecc00e90671145004e382845f00260194045408d803a2392032c6430f8a1404314917f08f60194930408b803a120a009c5b7002a19a402e844700723d2c00a845f14a2211427a8ec90025010e090892b003b08d400e804304410076038801c81071f140074043a3f2010a040c94311aa0e8c474407f97162372021c235015e1e4c453801d0f3216dc34083951155007600e8235015e1e447a287930eea1d8c14c832300860e1c29c8b89098e184c2de913119122c048a184f50296061c1e985e908de135c270800e80fb1a048794079861a1d7201cc5b7007101d64e0800e800f001c0594067800e058a032c0070a8d017600388e280b3001c4234055800e322a029c007031d01360038e80808b001c6df403f800e1c2a01cc00717e500a60038198804b232c0758894800700e463e800300721d6401f802d002a06dc1788bb300a9000e0268039007e00b43158025005206cc077805f0142032c0298475008a293408d800280a70fc423680c4809b00e401f804d00be032c3e48014809b31f401c4045800e2e5c0db85a3031a44e201cc02d008e00e487185c10bed010623888aa8073001c01680470b660054055805b19160ef406f402d846a00b400488ba806f10b403f402d806a00b401b8039046a1adc02087931f66302c7cf88ba80833eb49374037846a00dc020802d149a03a466688ba806f01140208235006e00b401a84bd14b603a426082468083011402080aa808b08d42418039846a00b452680e9066500de0668235006e00b405580390c5a28b201cc039005a00dc0558235117600d425e84491f5900e60168037015608d43168a28806f08d449c802d046a22ec49a827f20961e4c3c88f45055a001c37e86130cd20bc42db807b11c623440078b9f1f4e0c0c8f385a709b100b611a862b0b4a00b44f5904b0f223d1401b88a11fc213d485b88a6806f00d425e82350c56169401689eb007222843e48445006d00e601a8455006f014c453402d8c560b1c0014021829e311a00cc0730375005e13f82ff0ddd003e0078021124d003e00b8019221622dc007892905fe0064332802d064e310438a84f50d02) (ReplayFast.packedGroup 6 0x6ac0118b208007001c015803d0082000c011803300020112001c00f007a06ac2a987690de6001c0d582fb052e015c00d8046800300340008003000a0a6400985b5008600fc02a81ec8027007c0094005803e0014009c00100790016003802f000201042b58047003600dc03480fb008600742e188bf1a99000600180010036001400988c30006000400d8005002600ec4a14013801a16d461e803f00a90016000801b021a007c007800b0a1e008445d80050025008600f89388003001c0558021005a000c00f89390ad600a461e82f505f2234414280270001008600380ab005600bc02c4003800e003c01c8003003600844268046804300e400788650072098c00781a3006200ac02d8020807300e4024802f00ca012c00d887b039a2242025c007110a00c407d804d00ea20ba024c01f111500860038048803f001c00f80410042170c00781c71f250126024801b11690086027801f801e017c010801b1dbe001c2e186190042006c007805f01d606ac01b804d1e9a13cc00f883b0c8a0bbc2db805101550086007805f01d603b40d580211186011c30c85c31e9a13cc45680071166011c0d58f930ed202ac27787170dd2012c03d887b04c6029202fc2d7001d008600785370356008415281c3035609fc24582948053167c015400f800e2274003802900be446c3c480ab09d61c5c626815b001d017e15188aa80bb00cc015400f801e01aa02dc05b052e123c2498e4510323ada02dc00701561bc47d986810e22177c195844500d9013e003891c809b001c001926a8093001c00188848043153c7e0401b809a008200bc89d00322452008c021002200cc4524011800e012400840058042001402681ab117601747fb89348027005c88a85c51e26402c09f804f0025000e01080fb00b607f402f8071015600c4133807703fa000c4cf806100c631f41e2801b013e07d203bc1b91b3a341a03ac01d1a5d01c60558041004b13ac012405f80d201c47f1826303fa02ac02f8c0b01123874901407180424954038805b0156012c00185f880e3098c0fe8c0b01123874712406f800e0102036c15b00a501ae025852e801b001c02580aa800b00140064069800a04ca033c005011d0026002800880cb0014390400381ba000a02fc85b0005017600281f880b700143f440598db6000a02bc00509a5015600280fc80a7470400140519eb6000a026c2bd0005012e33280028093187c0014047800a22ba022c00511cd010e00288ec8083001446f403d800a239201cc00510fd00de0028836806b164c00140338b2e000a018c00504e9004600880028057001c01580aa805f00bc0014019800a006446f402d800a0b04010402b95d2000a014c005112d009e0f88096804b01d40014021800639cc0054005800a000a006c1ab11c9002e00380aa8003002c0008c290c520adc2cd83a901060fdc8eb400b8c5200048b982e9062a317c63d40078006001c5264009927222ec62088e4800f001c01285b0800f00940108005001a00240038665103e42ac03d80310a0a0c64109400788e6002c787800500420024005807f01ea03dc2398621075612a400380e3008a0cb2003c4730c4212a400280210012002c03f83ab24a20eb407a80f700020094006802b063245ac0298029004e001c7c7832d0b6e0e4c116402781520274859808700b1002e23980250c42002c1388fc280170094010881e801300840058d9d0012046c01081b904ca38ea005c00504e9002601081b901ee00943108005001a11cc08d805f09561df471d831f001635040044025865a00941e7877c804b046c3108005001a312419683c105821df2010c1830042188471a85930a7a00cc3278647149a303c2b08563043a02d2010c621000a060c71a85930a7a193c3238651149a03242b182fd172d00365268003065a012c0068b7923e631e41e08066803f009441a401d897200d200ac4b10069003e280800e801b39c40b9400796fe1432001c021000e016c526923108e60cb431280e906ca009c001803d0e0a1304138800f00ae00dc0068645218e01147c3801f005a14d400a801d1f3e186c13f86eb0bd2134453b400d800e016c0138003065a0d940208015007200340248733005900e602d8007004200f40208043002a009c001832d06ca2934074862520d200b41408551009200e4034866e8087001c02d803d098209c4010862508e63faa01ec02100b612340424027800e016c196847307121b241be88670109008602d802101360212010c00720da001c38280210116000c29b8049021200b401e801c8043001c02d80270c8a008401c800c8043016c0138007010a11d401b808b00860bd40238021093247a403540218006022c01a802109ea0cd2023c05b000e009c3228046808711d432280430006011e91e800c808728f42884027800e009c0688084804f010400380370e0a00d404580270006053c1f580710039001e00a805b0086000c03b80270a7a01a40408643006e013401c8e8f008e09ac7fb8c71003a0bd417c8627000e0102026c05b0086000c03b80690b660124879802d00a205f402a80468087005402181a7009201dc02d80810c8600e402385b7002a00dc2de804d2236117c2668780809b00dc00a85bd00ee016c0408643007214e401a805d07a616ac53b877506d61e0488d804c80bb)) (q (ReplayFast.packedGroup 2 0x41e43878f45127e22f4873893a8013002c02c802a800f001c00c4005800e2b5a001c0070056001401480130006006c02c80668007001c001826b002202ac00680088027001c0068003000a00a41358011122a007400a88431256006c004c52f09ea0022002c029001a001c0058003001e00442998445002e) (q (ReplayFast.packedGroup 1 0x1c440818052801b00940054009805e000e001802b006a000402280090036000c01580350002003449f800105fe22f2006c0030012006c01580350002) (ReplayFast.packedGroup 0 0xc02e800100160034004806f000a003c0038073088a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30281 : (runProg 6 (evenMask 217) (s30281,get4 s30281 0) p30281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h52 h56 h64 h68 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s30281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4313,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1079,Z5433,Z1079,Z1079⟩,⟨Z1937,(R Z6520 u108 108),Z1937,Z1937⟩,⟨(R u121 Z2960 121),Z7428,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4925 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u57 Z1242 57),Z5615,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6893,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,(R Z7639 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5002 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1563,(R Z6036 u75 75),Z1563,Z1563⟩,⟨(R u107 Z2428 107),(R Z7080 u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3594,(R Z7787 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),Z5251,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z6304,Z1750,Z1750⟩,⟨Z2652,(R Z7239 u75 75),Z2652,Z2652⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4421,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,Z5468,Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z6576,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7468,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),Z5664,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2226 107),(R Z6928 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3413,(R (R Z7683 u52 52) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R Z5030 u14 14) u78 78),Z599,Z599⟩,⟨(R Z1605 u127 127),(R Z6094 u52 52),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u46 Z2469 46),Z7107,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3637,(R Z7832 u52 52),Z3637,Z3637⟩⟩,⟨⟨Z873,Z5296,Z873,Z873⟩,⟨(R Z1791 u43 43),Z6354,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2716 u84 84),(R (R Z7261 u75 75) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4744 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1146 7),(R Z5517 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z6644,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3123 u108 108),Z7516,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4964 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5734 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2261,(R Z6988 u108 108),Z2261,Z2261⟩,⟨Z3470,Z7718,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R Z6178 u75 75),Z1655,Z1655⟩,⟨(R u121 Z2542 121),Z7158,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨Z917,(R Z5345 u90 90),Z917,Z917⟩,⟨Z1847,Z6400,Z1847,Z1847⟩,⟨(R u56 Z2829 56),(R Z7303 u108 108),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R Z4795 u90 90) u117 117),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R u56 Z1191 56),Z5570,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2071,(R (R Z6694 u52 52) u108 108),Z2071,Z2071⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7589 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4983 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R Z5819 u117 117),Z1487,Z1487⟩,⟨(R Z2342 u110 110),(R Z7029 u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3525,(R (R Z7752 u28 28) u52 52),Z3525,Z3525⟩⟩,⟨⟨Z778,Z5216,Z778,Z778⟩,⟨(R u65 Z1703 65),Z6240,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,(R Z7197 u75 75),Z2607,Z2607⟩,Z3775⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R Z5396 u90 90) u127 127),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z1897,(R Z6456 u28 28),Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z7366 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4108 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4356 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5442 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1957,(R Z6534 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2964 121),Z7439,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4930 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5631 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2143 46),(R Z6897 u108 108),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3373,Z7654,Z3373,Z3373⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5007 u14 14) u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1577,Z6048,Z1577,Z1577⟩,⟨(R u107 Z2438 107),Z7087,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3610,(R (R Z7792 u52 52) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),Z5260,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z6320,Z1755,Z1755⟩,⟨Z2659,(R Z7243 u75 75),Z2659,Z2659⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,Z5488,Z1125,Z1125⟩,⟨(R u7 Z1995 7),(R Z6588 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7481 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1374,Z5688,Z1374,Z1374⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6944 u52 52),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3422,(R Z7691 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z625,(R (R (R Z5035 u14 14) u78 78) u127 127),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6126,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z7121,Z2489,Z2489⟩,⟨Z3645,(R (R Z7838 u52 52) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z878 20),(R Z5306 u127 127),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u107 Z1799 107),(R Z6362 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2735,(R Z7266 u75 75),Z2735,Z2735⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4749 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),Z5534,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2032,Z6656,Z2032,Z2032⟩,⟨(R u126 Z3197 126),Z7521,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4968 u14 14) u78 78),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1445 u84 84),(R (R Z5749 u117 117) u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2267 u43 43),(R (R Z6997 u28 28) u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3501,Z7722,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z5195 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z6192 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z7165 u52 52),Z2560,Z2560⟩,Z3708⟩,⟨⟨Z954,(R (R Z5351 u90 90) u127 127),Z954,Z954⟩,⟨(R u68 Z1854 68),(R Z6412 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2838,(R Z7322 u28 28),Z2838,Z2838⟩,(R (R Z4068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4809 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1199 20),(R Z5580 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2079 u120 120),Z6708,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3306 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R (R (R Z4987 u14 14) u78 78) u117 117),Z440,Z440⟩,⟨Z1498,(R Z5828 u117 117),Z1498,Z1498⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7042 u75 75),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3534,(R (R Z7757 u28 28) u52 52),Z3534,Z3534⟩⟩,⟨⟨Z783,Z5223,Z783,Z783⟩,⟨Z1723,(R Z6256 u28 28),Z1723,Z1723⟩,⟨Z2612,(R Z7203 u75 75),Z2612,Z2612⟩,Z3783⟩,⟨⟨Z1044,(R Z5406 u90 90),Z1044,Z1044⟩,⟨Z1919,Z6472,Z1919,Z1919⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7383,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4120 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z5448,Z1105,Z1105⟩,⟨(R Z1972 u110 110),(R Z6552 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3018,(R (R Z7449 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4936 u14 14) u78 78) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5648 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2151,(R Z6903 u75 75),Z2151,Z2151⟩,⟨Z3380,(R Z7671 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z550,(R (R Z5013 u14 14) u78 78),Z550,Z550⟩,⟨Z1585,Z6058,Z1585,Z1585⟩,⟨(R u46 Z2455 46),(R Z7091 u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3615,(R Z7806 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z5267 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,Z6332,Z1760,Z1760⟩,⟨Z2665,(R (R Z7252 u28 28) u75 75),Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z5502 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z6608,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7491 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4954 u14 14) u78 78),Z334,Z334⟩,⟨(R Z1390 u75 75),(R Z5701 u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2253,(R Z6961 u28 28),Z2253,Z2253⟩,⟨Z3428,Z7699,Z3428,Z3428⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5040 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1638,(R Z6154 u108 108),Z1638,Z1638⟩,⟨(R Z2504 u110 110),(R Z7126 u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3654,(R Z7848 u52 52),Z3654,Z3654⟩⟩,⟨⟨Z884,(R Z5314 u90 90),Z884,Z884⟩,⟨Z1818,Z6374,Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7279 u75 75) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z3898 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4774,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5541 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2042 56),(R Z6674 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3203 126),Z7533,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4973 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,Z5768,Z1461,Z1461⟩,⟨(R u46 Z2300 46),Z7010,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3510,(R Z7729 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z740 71),(R Z5200 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1677 1),(R Z6212 u75 75),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7172 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3730⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5356 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1863 68),Z6432,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7337,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4073 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5591,Z1222,Z1222⟩,⟨(R Z2105 u43 43),Z6885,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3319,Z7599,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4992 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 Z1541 126),(R Z5846 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z7051 u52 52) u75 75),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3568,(R (R Z7766 u28 28) u52 52),Z3568,Z3568⟩⟩,⟨⟨Z803,(R Z5234 u127 127),Z803,Z803⟩,⟨Z1736,Z6272,Z1736,Z1736⟩,⟨(R Z2635 u52 52),(R (R Z7211 u75 75) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3789⟩,⟨⟨Z1054,Z5420,Z1054,Z1054⟩,⟨(R Z1923 u117 117),Z6492,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z7393 u52 52) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4397,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R Z5460 u117 117),Z1113,Z1113⟩,⟨Z1977,(R (R Z6562 u28 28) u52 52),Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z7458,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z5655,Z1341,Z1341⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z6913 u75 75) u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3386,(R Z7676 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z584,(R (R (R Z5017 u14 14) u78 78) u117 117),Z584,Z584⟩,⟨(R Z1601 u127 127),Z6076,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2461,Z7100,Z2461,Z2461⟩,⟨Z3620,(R Z7825 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R Z5276 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z6342 u52 52),Z1765,Z1765⟩,⟨Z2706,(R Z7257 u75 75),Z2706,Z2706⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4739 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),Z5509,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6628,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3118 u108 108),(R Z7510 u52 52),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4959 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1426,(R Z5716 u127 127),Z1426,Z1426⟩,⟨Z2257,(R Z6978 u108 108),Z2257,Z2257⟩,⟨Z3445,(R Z7710 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5046 u14 14) u78 78) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1644,Z6168,Z1644,Z1644⟩,⟨(R u57 Z2512 57),(R Z7141 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5333 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1829,Z6384,Z1829,Z1829⟩,⟨Z2825,(R (R Z7290 u52 52) u75 75),Z2825,Z2825⟩,Z3997⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4787 u90 90),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u71 Z1175 71),Z5560,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z6684 u52 52),Z2052,Z2052⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7572,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4978 u14 14) u78 78) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5779 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2308,Z7022,Z2308,Z2308⟩,⟨Z3519,(R (R Z7739 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5207 u90 90) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1695 65),(R (R Z6226 u52 52) u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,(R Z7185 u75 75),Z2598,Z2598⟩,Z3756⟩,⟨⟨(R u20 Z971 20),(R (R Z5372 u90 90) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1885,(R Z6444 u52 52),Z1885,Z1885⟩,⟨(R u56 Z2888 56),(R Z7356 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4095 u14 14) u78 78)⟩⟩,⟨⟨⟨Z259,(R (R (R Z4921 u14 14) u78 78) u90 90),Z259,Z259⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5604 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z6889,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R Z7619 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4997 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1557,(R Z5868 u127 127),Z1557,Z1557⟩,⟨Z2404,(R Z7066 u52 52),Z2404,Z2404⟩,⟨Z3579,(R Z7780 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R Z807 u78 78),Z5241,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1743,(R Z6288 u52 52),Z1743,Z1743⟩,⟨Z2645,(R Z7232 u75 75),Z2645,Z2645⟩,Z3806⟩,⟨⟨(R Z1074 u117 117),(R Z5427 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1928,Z6508,Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z7407 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4268 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4316,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z5435,Z1082,Z1082⟩,⟨(R u46 Z1939 46),Z6524,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2961 121),Z7436,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,(R (R Z4926 u14 14) u78 78),Z289,Z289⟩,⟨(R u57 Z1248 57),(R Z5616 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6894,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,(R Z7641 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z514,(R (R Z5004 u14 14) u78 78),Z514,Z514⟩,⟨Z1566,Z6040,Z1566,Z1566⟩,⟨Z2429,Z7082,Z2429,Z2429⟩,⟨Z3596,Z7788,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R Z5254 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,Z6308,Z1752,Z1752⟩,⟨Z2655,(R Z7240 u75 75),Z2655,Z2655⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4427,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R Z5472 u127 127),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z6580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z7472 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1368,(R Z5668 u117 117),Z1368,Z1368⟩,⟨(R u107 Z2232 107),Z6935,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3415,(R Z7684 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5031 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1606,Z6100,Z1606,Z1606⟩,⟨Z2472,Z7112,Z2472,Z2472⟩,⟨Z3641,Z7834,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z875 20),(R Z5297 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u107 Z1793 107),Z6356,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7262 u75 75),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4745 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5519,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R Z6646 u52 52),Z2024,Z2024⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7517,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4965 u14 14) u78 78) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5741,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2262,(R Z6990 u52 52),Z2262,Z2262⟩,⟨Z3471,(R Z7719 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5053 u14 14) u78 78) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R Z6180 u75 75),Z1656,Z1656⟩,⟨(R u121 Z2547 121),Z7160,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨(R u20 Z926 20),(R Z5346 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u68 Z1848 68),Z6404,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2830 56),(R Z7305 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),Z4801,(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨(R u20 Z1193 20),(R Z5571 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2074,(R (R Z6696 u52 52) u108 108),Z2074,Z2074⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7590 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4984 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,(R Z5822 u127 127),Z1495,Z1495⟩,⟨(R Z2344 u110 110),(R (R Z7032 u52 52) u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3527,(R Z7754 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z779 u14 14),(R Z5218 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),Z6244,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2608,(R (R Z7198 u75 75) u108 108),Z2608,Z2608⟩,Z3776⟩,⟨⟨Z1023,(R Z5397 u90 90),Z1023,Z1023⟩,⟨Z1898,Z6460,Z1898,Z1898⟩,⟨(R u57 Z2941 57),Z7367,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4364,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5443,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1963,(R Z6536 u28 28),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7440 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,(R (R Z4931 u14 14) u78 78),Z296,Z296⟩,⟨(R u121 Z1279 121),Z5636,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z6898,Z2145,Z2145⟩,⟨Z3375,Z7659,Z3375,Z3375⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5008 u14 14) u78 78) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1578,Z6052,Z1578,Z1578⟩,⟨(R u107 Z2440 107),Z7088,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3611,(R Z7793 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),Z5261,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z6324,Z1756,Z1756⟩,⟨Z2660,(R (R Z7244 u75 75) u108 108),Z2660,Z2660⟩,Z3833⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4688,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1126,Z5492,Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z6592,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R (R Z7484 u52 52) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R Z5689 u117 117),Z1376,Z1376⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6953,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3424,(R Z7692 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z644,(R (R Z5036 u14 14) u78 78),Z644,Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6128,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7122,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3647,(R Z7839 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z879 20),(R Z5308 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u107 Z1805 107),(R Z6364 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7270 u52 52) u75 75),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4750 u14 14) u78 78) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5535,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2036 56),Z6664,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3199 126),(R Z7522 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4969 u14 14) u78 78),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5752 u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2295,(R (R Z6999 u28 28) u52 52),Z2295,Z2295⟩,⟨Z3503,(R Z7725 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z5196 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z6196 u28 28) u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7168 u52 52) u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3725⟩,⟨⟨Z958,(R Z5352 u90 90),Z958,Z958⟩,⟨Z1856,Z6416,Z1856,Z1856⟩,⟨Z2839,Z7323,Z2839,Z2839⟩,(R (R Z4069 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4819,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5583 u117 117) u127 127),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2081 u120 120),(R Z6710 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7594 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z456,(R (R Z4989 u14 14) u78 78),Z456,Z456⟩,⟨Z1499,(R (R Z5834 u117 117) u127 127),Z1499,Z1499⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7044 u75 75),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3563,(R (R Z7761 u28 28) u52 52),Z3563,Z3563⟩⟩,⟨⟨Z790,Z5224,Z790,Z790⟩,⟨Z1726,Z6260,Z1726,Z1726⟩,⟨Z2613,(R Z7204 u75 75),Z2613,Z2613⟩,Z3784⟩,⟨⟨Z1046,(R (R Z5407 u90 90) u127 127),Z1046,Z1046⟩,⟨(R Z1920 u117 117),Z6476,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),(R Z7384 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,(R Z5453 u127 127),Z1108,Z1108⟩,⟨(R Z1974 u110 110),(R (R Z6554 u28 28) u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3019 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5649 u117 117) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2154 46),(R Z6905 u75 75),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3382,Z7673,Z3382,Z3382⟩⟩,⟨⟨Z553,(R (R Z5014 u14 14) u78 78),Z553,Z553⟩,⟨Z1590,Z6060,Z1590,Z1590⟩,⟨(R u46 Z2456 46),Z7096,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3616,(R Z7808 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z6334 u108 108),Z1761,Z1761⟩,⟨Z2694,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2694,Z2694⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4736 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z5504 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z6614 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7495,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4955 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1391 u75 75),(R (R Z5704 u117 117) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2254,Z6962,Z2254,Z2254⟩,⟨Z3430,(R Z7701 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5041 u14 14) u78 78) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1640,Z6160,Z1640,Z1640⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7131 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3656,(R (R Z7849 u52 52) u108 108),Z3656,Z3656⟩⟩,⟨⟨Z897,(R Z5320 u90 90),Z897,Z897⟩,⟨Z1819,Z6376,Z1819,Z1819⟩,⟨(R u126 Z2815 126),(R (R Z7281 u52 52) u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z3973 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4777,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),Z5543,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2044 56),(R Z6676 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3204 126),(R Z7553 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z387,(R (R Z4974 u14 14) u78 78),Z387,Z387⟩,⟨Z1464,(R Z5770 u117 117),Z1464,Z1464⟩,⟨(R u46 Z2302 46),(R Z7014 u52 52),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3512,(R Z7732 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z745 71),(R Z5202 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z6216 u75 75),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7179 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3732⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5358 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1871,(R Z6434 u108 108),Z1871,Z1871⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7341 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5594 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6886,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3320,Z7606,Z3320,Z3320⟩⟩,⟨⟨Z464,(R (R Z4994 u14 14) u78 78),Z464,Z464⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5852 u127 127),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7054,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3570,(R (R Z7768 u28 28) u52 52),Z3570,Z3570⟩⟩,⟨⟨Z804,Z5235,Z804,Z804⟩,⟨Z1737,Z6276,Z1737,Z1737⟩,⟨(R Z2638 u52 52),(R (R Z7217 u28 28) u75 75),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3801⟩,⟨⟨Z1070,Z5423,Z1070,Z1070⟩,⟨Z1924,(R Z6496 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z7394 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4408 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R Z5463 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R (R Z6564 u28 28) u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z7459 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,Z5656,Z1358,Z1358⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z6915 u52 52) u75 75),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3388,Z7677,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5019 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1602 u127 127),Z6080,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2463,Z7101,Z2463,Z2463⟩,⟨Z3632,(R (R Z7828 u52 52) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z859,Z5286,Z859,Z859⟩,⟨(R Z1787 u43 43),(R Z6344 u52 52),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2713 u120 120),(R Z7258 u75 75),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4740 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1141 7),Z5510,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6632,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3119,(R Z7512 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4960 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,Z5725,Z1427,Z1427⟩,⟨Z2258,(R Z6980 u52 52),Z2258,Z2258⟩,⟨Z3446,Z7712,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R Z6172 u75 75),Z1649,Z1649⟩,⟨(R u57 Z2518 57),(R Z7143 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668⟩,⟨⟨(R Z913 u84 84),(R Z5338 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z6386 u108 108),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u56 Z2826 56),(R (R Z7292 u52 52) u75 75),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R Z4789 u90 90),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1177,(R Z5562 u117 117),Z1177,Z1177⟩,⟨Z2058,Z6688,Z2058,Z2058⟩,⟨Z3231,(R Z7578 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4979 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5782 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,(R Z7023 u108 108),Z2310,Z2310⟩,⟨Z3521,(R Z7742 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z758,Z5208,Z758,Z758⟩,⟨(R u65 Z1698 65),(R (R Z6228 u52 52) u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,(R (R Z7186 u52 52) u75 75),Z2599,Z2599⟩,Z3757⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5375 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1888,Z6448,Z1888,Z1888⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z7358 u28 28) u108 108),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4097 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4922 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5611,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6890,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3325,Z7620,Z3325,Z3325⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4998 u14 14) u78 78) u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1558,(R (R Z5871 u117 117) u127 127),Z1558,Z1558⟩,⟨Z2415,Z7068,Z2415,Z2415⟩,⟨Z3589,Z7782,Z3589,Z3589⟩⟩,⟨⟨(R Z808 u78 78),(R Z5243 u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1744,Z6292,Z1744,Z1744⟩,⟨Z2646,(R (R Z7234 u75 75) u108 108),Z2646,Z2646⟩,Z3809⟩,⟨⟨(R Z1075 u117 117),Z5429,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u46 Z1929 46),Z6512,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2957 121),(R Z7413 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4269 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,(R Z5439 u117 117),Z1088,Z1088⟩,⟨Z1951,(R Z6528 u52 52),Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z7437,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z292,(R (R Z4927 u14 14) u78 78),Z292,Z292⟩,⟨(R u121 Z1274 121),Z5625,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z6895,Z2136,Z2136⟩,⟨Z3341,(R Z7646 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5005 u14 14) u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1572,Z6044,Z1572,Z1572⟩,⟨(R u107 Z2432 107),Z7083,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3608,(R Z7789 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R Z6312 u28 28),Z1753,Z1753⟩,⟨Z2657,(R Z7241 u75 75),Z2657,Z2657⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,Z5483,Z1123,Z1123⟩,⟨(R u7 Z1992 7),Z6584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7474,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z5671 u127 127),Z1369,Z1369⟩,⟨(R (R u107 Z2236 107) u108 108),Z6940,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3417,(R Z7689 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5032 u14 14) u78 78) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1614,Z6108,Z1614,Z1614⟩,⟨(R Z2479 u64 64),(R Z7116 u52 52),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3642,(R Z7835 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z876 20),Z5301,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u107 Z1796 107),Z6358,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7263 u52 52) u75 75),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4746 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5520 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z6648 u52 52),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7518 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4966 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1443 u90 90),Z5745,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2264 u43 43),(R Z6995 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3472,Z7720,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5056 u14 14) u78 78) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1657,(R Z6184 u75 75),Z1657,Z1657⟩,⟨(R u121 Z2548 121),(R Z7161 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨Z935,(R Z5347 u90 90),Z935,Z935⟩,⟨Z1850,Z6408,Z1850,Z1850⟩,⟨(R u56 Z2833 56),Z7314,(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R (R Z4065 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,Z4803,Z194,Z194⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5576 u127 127),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2077 u120 120),(R Z6698 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7591 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4985 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,Z5823,Z1496,Z1496⟩,⟨(R Z2346 u110 110),(R Z7034 u52 52),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3528,(R (R Z7755 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R Z780 u14 14),(R Z5221 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1712,Z6248,Z1712,Z1712⟩,⟨Z2610,(R (R Z7200 u52 52) u75 75),Z2610,Z2610⟩,Z3778⟩,⟨⟨Z1032,(R Z5401 u90 90),Z1032,Z1032⟩,⟨Z1899,Z6464,Z1899,Z1899⟩,⟨(R u57 Z2946 57),Z7377,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4369,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,Z5444,Z1103,Z1103⟩,⟨Z1966,(R Z6546 u28 28),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7442 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1280 121),Z5638,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2147 46),(R Z6899 u52 52),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3376,Z7661,Z3376,Z3376⟩⟩,⟨⟨Z546,(R (R Z5010 u14 14) u78 78),Z546,Z546⟩,⟨Z1580,Z6054,Z1580,Z1580⟩,⟨(R Z2451 u127 127),Z7089,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3613,(R Z7796 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R Z5264 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z6326,Z1757,Z1757⟩,⟨Z2661,(R (R Z7246 u52 52) u75 75),Z2661,Z2661⟩,Z3835⟩⟩,⟨⟨⟨Z35,(R (R Z4719 u117 117) u127 127),Z35,Z35⟩,⟨Z1127,(R Z5498 u127 127),Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R Z6596 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7486 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4952 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1388 u75 75),(R Z5692 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6955 u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3425,(R (R Z7693 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5037 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1634,(R Z6132 u28 28),Z1634,Z1634⟩,⟨(R (R Z2502 u108 108) u110 110),Z7123,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3649,(R (R Z7844 u52 52) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z880 20),(R Z5312 u127 127),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u107 Z1808 107),Z6368,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7276 u52 52) u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4768 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5537,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2038 56),(R Z6668 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3200 126),(R Z7525 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4971 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,Z5763,Z1447,Z1447⟩,⟨(R u46 Z2297 46),Z7003,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3505,(R Z7727 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),(R Z5197 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1668 1),(R Z6200 u75 75),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7169 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3727⟩,⟨⟨Z961,(R Z5353 u90 90),Z961,Z961⟩,⟨(R u68 Z1857 68),Z6424,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2842,Z7326,Z2842,Z2842⟩,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4828,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5586 u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2082 u120 120),(R Z6712 u52 52),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3317,(R (R Z7595 u28 28) u52 52),Z3317,Z3317⟩⟩,⟨⟨Z460,(R (R (R Z4990 u14 14) u78 78) u127 127),Z460,Z460⟩,⟨(R u126 Z1530 126),(R Z5837 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7047 u75 75),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3564,(R (R Z7763 u28 28) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z791,Z5227,Z791,Z791⟩,⟨Z1734,Z6264,Z1734,Z1734⟩,⟨Z2632,(R (R Z7205 u28 28) u75 75),Z2632,Z2632⟩,Z3786⟩,⟨⟨Z1047,(R (R Z5411 u90 90) u127 127),Z1047,Z1047⟩,⟨(R Z1921 u117 117),(R Z6478 u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2950 121),(R Z7386 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4392,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1109,Z5456,Z1109,Z1109⟩,⟨(R Z1975 u110 110),(R (R Z6556 u28 28) u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3020 57),Z7455,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5652 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2160 u58 58),(R Z6906 u75 75),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3384,(R Z7674 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z559,(R (R Z5015 u14 14) u78 78),Z559,Z559⟩,⟨Z1591,(R Z6064 u28 28),Z1591,Z1591⟩,⟨(R u46 Z2458 46),(R Z7097 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3617,(R Z7817 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R Z6336 u108 108),Z1762,Z1762⟩,⟨Z2695,(R (R (R Z7255 u28 28) u52 52) u75 75),Z2695,Z2695⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4737 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6620,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3106,Z7506,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4956 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1392 u75 75),(R Z5707 u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2255,Z6965,Z2255,Z2255⟩,⟨Z3441,Z7706,Z3441,Z3441⟩⟩,⟨⟨Z651,(R (R (R Z5043 u14 14) u78 78) u117 117),Z651,Z651⟩,⟨Z1641,(R Z6162 u52 52),Z1641,Z1641⟩,⟨Z2507,(R (R Z7135 u28 28) u52 52),Z2507,Z2507⟩,⟨Z3661,(R (R Z7851 u52 52) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z909,(R Z5321 u90 90),Z909,Z909⟩,⟨Z1820,Z6380,Z1820,Z1820⟩,⟨(R u126 Z2816 126),(R (R Z7285 u52 52) u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4778,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u71 Z1172 71),(R Z5547 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2047 56),Z6680,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3206 126),(R Z7561 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5773 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z7016,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3515,(R Z7735 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z746 71),(R Z5203 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z6218 u75 75) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,(R Z7182 u75 75),Z2590,Z2590⟩,Z3753⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5362 u90 90) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1873,(R Z6436 u108 108),Z1873,Z1873⟩,⟨(R (R Z2876 u120 120) u127 127),Z7347,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4084 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5597 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z6887,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z7612,Z3321,Z3321⟩⟩,⟨⟨Z470,(R (R Z4995 u14 14) u78 78),Z470,Z470⟩,⟨Z1553,(R Z5856 u127 127),Z1553,Z1553⟩,⟨Z2401,Z7062,Z2401,Z2401⟩,⟨Z3572,Z7770,Z3572,Z3572⟩⟩,⟨⟨(R Z805 u78 78),Z5237,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1740,(R Z6280 u108 108),Z1740,Z1740⟩,⟨Z2642,(R Z7221 u75 75),Z2642,Z2642⟩,Z3803⟩,⟨⟨(R Z1072 u117 117),Z5424,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1925,Z6500,Z1925,Z1925⟩,⟨(R u121 Z2954 121),Z7400,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4416,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,Z5465,Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z6568 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z7462,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R Z5659 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2187 u110 110),(R Z6922 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3390,(R Z7680 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5020 u14 14) u78 78) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1603 u127 127),Z6084,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u46 Z2465 46),Z7102,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3633,(R Z7829 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z864,(R Z5288 u117 117),Z864,Z864⟩,⟨Z1788,Z6348,Z1788,Z1788⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7259 u75 75),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4741 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1143 7),Z5513,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6636,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3120 u108 108),Z7514,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4961 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1430,Z5727,Z1430,Z1430⟩,⟨Z2259,(R Z6982 u28 28),Z2259,Z2259⟩,⟨Z3447,(R Z7716 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5049 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,(R Z6174 u75 75),Z1653,Z1653⟩,⟨(R u121 Z2535 121),Z7146,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5339 u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1844 u4 4) u52 52),Z6392,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u56 Z2827 56),(R Z7297 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R Z4056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R Z4792 u90 90),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1182,(R Z5565 u127 127),Z1182,Z1182⟩,⟨Z2061,(R Z6690 u108 108),Z2061,Z2061⟩,⟨(R (R Z3232 u61 61) u64 64),Z7582,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4980 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1484,(R (R Z5785 u117 117) u127 127),Z1484,Z1484⟩,⟨Z2334,Z7024,Z2334,Z2334⟩,⟨Z3522,(R (R Z7746 u28 28) u52 52),Z3522,Z3522⟩⟩,⟨⟨Z775,Z5209,Z775,Z775⟩,⟨(R u65 Z1700 65),(R Z6232 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z7191 u75 75),Z2602,Z2602⟩,Z3762⟩,⟨⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z5376 u90 90),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨Z1893,Z6450,Z1893,Z1893⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7360 u28 28) u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4923 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1235,Z5612,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3326,Z7622,Z3326,Z3326⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5000 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1559,Z6030,Z1559,Z1559⟩,⟨(R Z2423 u43 43),Z7076,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3591,(R Z7783 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z810 u78 78),Z5245,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1746,Z6294,Z1746,Z1746⟩,⟨Z2647,(R (R Z7236 u52 52) u75 75),Z2647,Z2647⟩,Z3823⟩,⟨⟨Z1076,(R Z5430 u127 127),Z1076,Z1076⟩,⟨Z1931,Z6516,Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z7414,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4289 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4340,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5441,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,Z6532,Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z7438,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4929 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5628 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2141 46),Z6896,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3372,(R (R Z7650 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5006 u14 14) u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1574,Z6046,Z1574,Z1574⟩,⟨(R u107 Z2434 107),Z7084,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3609,(R Z7791 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),(R Z5257 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1754,Z6316,Z1754,Z1754⟩,⟨Z2658,(R Z7242 u75 75),Z2658,Z2658⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4469,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R Z5487 u127 127),Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R Z6586 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z7477 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,Z5680,Z1372,Z1372⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6942 u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3420,(R Z7690 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z5034 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6114,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z7120,Z2488,Z2488⟩,⟨Z3644,(R Z7837 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z877 20),(R Z5302 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1797,Z6360,Z1797,Z1797⟩,⟨Z2732,(R Z7264 u75 75),Z2732,Z2732⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z5525,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2031,Z6652,Z2031,Z2031⟩,⟨(R u126 Z3195 126),(R Z7520 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4967 u14 14) u78 78),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5746 u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2265 u43 43),(R Z6996 u28 28),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3473,(R Z7721 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),(R Z5193 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z6188 u75 75),Z1658,Z1658⟩,⟨(R Z2556 u117 117),Z7162,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3703⟩,⟨⟨Z943,(R Z5350 u90 90),Z943,Z943⟩,⟨(R u68 Z1851 68),(R Z6410 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2836,(R Z7316 u108 108),Z2836,Z2836⟩,(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4806,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1197 56),(R Z5577 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2078,(R Z6700 u108 108),Z2078,Z2078⟩,⟨(R u126 Z3303 126),(R Z7592 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4986 u14 14) u78 78),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1497,Z5826,Z1497,Z1497⟩,⟨Z2347,(R Z7039 u75 75),Z2347,Z2347⟩,⟨Z3531,(R Z7756 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z782 u14 14),Z5222,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1715,Z6252,Z1715,Z1715⟩,⟨Z2611,(R Z7201 u75 75),Z2611,Z2611⟩,Z3780⟩,⟨⟨Z1038,(R (R Z5402 u90 90) u127 127),Z1038,Z1038⟩,⟨Z1902,Z6468,Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z7381 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4119 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4371,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1104,Z5447,Z1104,Z1104⟩,⟨(R Z1971 u110 110),(R Z6548 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7447 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4935 u14 14) u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1282 u90 90),(R Z5639 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2149 46),Z6900,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3378,Z7667,Z3378,Z3378⟩⟩,⟨⟨Z547,(R (R (R Z5011 u14 14) u78 78) u127 127),Z547,Z547⟩,⟨Z1582,Z6056,Z1582,Z1582⟩,⟨Z2454,Z7090,Z2454,Z2454⟩,⟨Z3614,(R Z7804 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z6328,Z1758,Z1758⟩,⟨Z2663,(R (R Z7251 u28 28) u75 75),Z2663,Z2663⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4734 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R Z5499 u117 117),Z1128,Z1128⟩,⟨(R u71 Z2007 71),Z6600,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7488 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4953 u14 14) u78 78),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1389,(R Z5698 u117 117),Z1389,Z1389⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6957 u52 52),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3427,(R (R Z7695 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5038 u14 14) u78 78) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1637,Z6148,Z1637,Z1637⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7124 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3651,(R Z7845 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z882,(R Z5313 u90 90),Z882,Z882⟩,⟨(R Z1814 u67 67),Z6370,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7278 u75 75),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4772,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5538 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6672,Z2041,Z2041⟩,⟨(R u126 Z3201 126),(R (R Z7529 u28 28) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4972 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1458,(R Z5767 u127 127),Z1458,Z1458⟩,⟨(R u46 Z2299 46),(R Z7005 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3509,(R (R Z7728 u52 52) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z739 71),(R Z5198 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z6208 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7170 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3729⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5355 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u68 Z1860 68),Z6428,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7328 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4072 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4834 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,Z5587,Z1210,Z1210⟩,⟨Z2083,(R Z6884 u75 75),Z2083,Z2083⟩,⟨Z3318,(R Z7596 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4991 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u126 Z1535 126),Z5841,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z7049 u75 75) u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3566,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z802,(R Z5231 u117 117),Z802,Z802⟩,⟨Z1735,Z6268,Z1735,Z1735⟩,⟨(R Z2634 u52 52),(R Z7209 u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3787⟩,⟨⟨Z1049,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1049,Z1049⟩,⟨(R Z1922 u117 117),Z6484,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),Z7387,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4393,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1110,Z5459,Z1110,Z1110⟩,⟨(R Z1976 u110 110),(R Z6560 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3022 57),Z7456,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5653,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2171,(R Z6911 u75 75),Z2171,Z2171⟩,⟨Z3385,Z7675,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5016 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1600,Z6068,Z1600,Z1600⟩,⟨Z2459,Z7099,Z2459,Z2459⟩,⟨Z3619,(R Z7821 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),Z5275,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z6340,Z1763,Z1763⟩,⟨Z2700,(R (R Z7256 u28 28) u75 75),Z2700,Z2700⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4738 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z5508 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z6622 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3115,(R Z7508 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4958 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1393 u75 75),Z5712,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2256,Z6976,Z2256,Z2256⟩,⟨Z3443,(R Z7708 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z705,(R (R Z5045 u14 14) u78 78),Z705,Z705⟩,⟨Z1643,(R Z6164 u52 52),Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z7139,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,Z6382,Z1823,Z1823⟩,⟨(R u126 Z2818 126),(R (R (R Z7288 u52 52) u75 75) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z182 68),(R Z4783 u127 127),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u71 Z1174 71),Z5559,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2049 56),(R Z6682 u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3208 126),(R Z7568 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4977 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5774,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2306,(R Z7020 u52 52),Z2306,Z2306⟩,⟨Z3517,(R (R Z7737 u28 28) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R Z5206 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z6224 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R (R Z7184 u75 75) u108 108),Z2596,Z2596⟩,Z3754⟩,⟨⟨(R Z969 u67 67),(R Z5366 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1879,Z6440,Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7349 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4091 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z4900 u117 117) u127 127),Z247,Z247⟩,⟨(R (R Z1231 u84 84) u120 120),Z5601,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z6888,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,Z7618,Z3322,Z3322⟩⟩,⟨⟨Z481,(R (R Z4996 u14 14) u78 78),Z481,Z481⟩,⟨Z1554,(R Z5864 u117 117),Z1554,Z1554⟩,⟨Z2403,(R Z7064 u108 108),Z2403,Z2403⟩,⟨Z3575,Z7776,Z3575,Z3575⟩⟩,⟨⟨(R Z806 u78 78),Z5239,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1741,Z6284,Z1741,Z1741⟩,⟨Z2644,(R Z7227 u75 75),Z2644,Z2644⟩,Z3805⟩,⟨⟨(R Z1073 u117 117),Z5425,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u46 Z1926 46),Z6504,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2955 121),Z7405,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4420 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,Z5466,Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z6572,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7466 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R Z5662 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6926,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3412,(R Z7682 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z5029 u14 14) u78 78),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R Z1604 u127 127),Z6092,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u46 Z2467 46),(R Z7103 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3635,(R Z7830 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u20 Z868 20),Z5290,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1790 u43 43),Z6352,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7260 u75 75),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4743 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1145 7),Z5514,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6638 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3121 u108 108),Z7515,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1439,(R Z5731 u127 127),Z1439,Z1439⟩,⟨Z2260,Z6986,Z2260,Z2260⟩,⟨Z3469,Z7717,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5050 u14 14) u78 78) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1654,(R Z6176 u75 75),Z1654,Z1654⟩,⟨(R u121 Z2541 121),(R Z7156 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5340 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,(R Z6394 u52 52),Z1845,Z1845⟩,⟨(R u56 Z2828 56),Z7301,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R (R Z4057 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4793 u90 90),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5568 u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2067,(R Z6692 u108 108),Z2067,Z2067⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7588 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4981 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,(R Z5788 u127 127),Z1485,Z1485⟩,⟨Z2336,(R Z7025 u52 52),Z2336,Z2336⟩,⟨Z3524,(R Z7748 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z777,Z5214,Z777,Z777⟩,⟨(R u65 Z1701 65),Z6236,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,(R Z7196 u75 75),Z2605,Z2605⟩,Z3763⟩,⟨⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R Z5377 u90 90),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨Z1894,Z6452,Z1894,Z1894⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7364,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z4924 u14 14) u78 78),Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z5613 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6892,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3333,Z7637,Z3333,Z3333⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z5001 u14 14) u78 78) u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1560,Z6032,Z1560,Z1560⟩,⟨(R Z2426 u43 43),(R Z7078 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3593,(R Z7785 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z811,(R Z5246 u127 127),Z811,Z811⟩,⟨Z1749,Z6300,Z1749,Z1749⟩,⟨Z2649,(R (R Z7238 u28 28) u75 75),Z2649,Z2649⟩,Z3826⟩,⟨⟨Z1077,Z5431,Z1077,Z1077⟩,⟨(R u46 Z1933 46),(R Z6518 u108 108),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2959 121),Z7417,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4308 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30281 ok30281)
