import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 130854232637544) (lf 90117)) (node (lf 125905692565637) (lf 1035940071326973992) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 8412724213885960978504) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 1130525563401519142) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 119852807553035) (lf 614411) (lf 614411)) (node (lf 11068532859376786243596) (lf 8633995055385167888428) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632368042000) (lf 9150612004428334268512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056439) (lf 16442392656) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 14630469684) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 134699570200588) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445858999802391134396) (lf 693631313797922828) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 120409073868947) (lf 9150638986443679940632) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 7527172404258653405242) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 134702523695130) (lf 15772475619) (lf 15772475619)) (node (lf 3375405) (lf 747682206444732442) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 1026943867054456872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 8634031101774372962380) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726093) (lf 1130507971886301232) (lf 15906726093) (lf 15906726093))) (node (node (lf 139271) (lf 123154362794036) (lf 139271) (lf 139271)) (node (lf 8707709976289488437388) (lf 9150638997438796218412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972369429) (lf 138002266234954) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 693629115311538184) (lf 2040053) (lf 2040053))) (node (node (lf 116558434312324) (lf 10200875032) (lf 116558434312324) (lf 116558434312324)) (node (lf 9076653869361651925158) (lf 8043618185729653817398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761947) (lf 1130485979774369812) (lf 761947) (lf 761947)) (node (lf 3178761) (lf 738678309751390228) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 102258474123304) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 116560715481146) (lf 55530505150531) (lf 55530505150531)) (node (lf 134156258156770) (lf 137999850668070) (lf 134156258156770) (lf 134156258156770)) (node (lf 3391803) (lf 12349341776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 900814488306352172) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 8265123246295321624660) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943791) (lf 16443179112) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433759) (lf 1053944574500093963) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 112155286831156) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 134702523547656) (lf 16577716423) (lf 16577716423)) (node (lf 1693419988264583272) (lf 891787497708224520) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6715326495144419672198) (lf 7822257240352062128152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11585104751532957909018) (lf 8265060179407863906358) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 81372115402772) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195157) (lf 855785094202769428) (lf 3195157) (lf 3195157))) (node (node (lf 123705863905425) (lf 1026920777309929512) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893181639) (lf 1026932871938015296) (lf 13893181639) (lf 13893181639)) (node (lf 135805726941351) (lf 16845635688) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227973) (lf 101166210383910) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 9150422824656682041388) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6375989319) (lf 9150639019429028773972) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 16442523716) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 1053958870097805396) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 1026932871938015284) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 666609718516678668) (lf 66526963769417) (lf 66526963769417)) (node (lf 893021) (lf 828743704692031500) (lf 893021) (lf 893021))) (node (node (lf 101715631349897) (lf 8412670144302153367576) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244535) (lf 8486511180285328752694) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212065) (lf 1130507970141470742) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522845) (lf 909808495569223700) (lf 3522845) (lf 3522845))) (node (node (lf 12013854883) (lf 126450682822696) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 15704342592) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500509225) (lf 1130525563267301412) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211601) (lf 104465953521726) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 6980042820) (lf 155659)) (node (lf 125355399856260) (lf 981901273039798312) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979607107) (lf 123158724870216) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234301610) (lf 138001058709546) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167751181) (lf 819749693805658123) (lf 5167751181) (lf 5167751181)) (node (lf 103915460059301) (lf 8634031084182186917932) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107586579) (lf 9150639026026098540640) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 138004682096720) (lf 2056419) (lf 2056419))) (node (node (lf 46732801155093) (lf 15704580202) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 15033172020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 1103492968776024076) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 738667310608580620) (lf 3162371) (lf 3162371))) (node (node (lf 119859250946194) (lf 819749693805658152) (lf 119859250946194) (lf 119859250946194)) (node (lf 1597507) (lf 8633977048683239768122) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 137999044608026) (lf 15772442787) (lf 15772442787)) (node (lf 3178801) (lf 855768597501820954) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3342697) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 15033172008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398221003) (lf 119860458373196) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1941677) (lf 138000521166896) (lf 1941677) (lf 1941677))) (node (node (lf 647179) (lf 1105972) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 954863182198259764) (lf 4228259887) (lf 4228259887)) (node (lf 51132995510293) (lf 1103463281693196296) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 87970057879560) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256524826167014998022) (lf 8412490000317058220056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653868811560468630) (lf 9150422830154240180278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 87970863341588) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 855771900063236116) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 119852807651368) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 119859250413626) (lf 55531042086981) (lf 55531042086981)) (node (lf 134156258156708) (lf 16845832352) (lf 134156258156708) (lf 134156258156708)) (node (lf 3244351) (lf 10738073668) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1026915279751774252) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129756131049612) (lf 119860995244116) (lf 129756131049612) (lf 129756131049612)) (node (lf 131407411994799) (lf 1130514569895690302) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 524299) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 136347495432244) (lf 16040452263) (lf 16040452263)) (node (lf 135254830104774) (lf 1103490769484300296) (lf 135254830104774) (lf 135254830104774)) (node (lf 1153058410315284664) (lf 891787498379329544) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48929945346057) (lf 10201071640) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399583387) (lf 8043735279319965663286) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321435) (lf 134700107169812) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 101165002522644) (lf 3277079) (lf 3277079))) (node (node (lf 123156108132496) (lf 12214255656) (lf 123156108132496) (lf 123156108132496)) (node (lf 15503843527) (lf 981901273039798336) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720846502) (lf 1130500274499485732) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227975) (lf 101166210547750) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605869319544422404) (lf 125353386082315) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 1116987273641459756) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 8486511200076538052698) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 138001997496390) (lf 1007715) (lf 1007715))) (node (node (lf 1812111379) (lf 14227767307) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 13690830900) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210304249880) (lf 1130485979237498892) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056413) (lf 7453151215494289850380) (lf 2056413) (lf 2056413))) (node (node (lf 828746454143238280) (lf 116558433779736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356211743) (lf 8486529194683838267446) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214564941984) (lf 1130514567211335702) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162407) (lf 81370840498196) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 918844280247222312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 8412634141893413404744) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 1130534359360454692) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342675) (lf 12348686404) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 108858631127110) (lf 548883)) (node (lf 56628540153895) (lf 1053958868151468072) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 125357748158536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 1130514568553513002) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552868493) (lf 981879282806915083) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 8412724198492798189612) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 126459138850916) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 138003608305758) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 774702701744554008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 15301640244) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 134699570364428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 101164465651724) (lf 3260675) (lf 3260675))) (node (node (lf 6241345549) (lf 954857684640038952) (lf 6241345549) (lf 6241345549)) (node (lf 5033746499) (lf 8633995063081749282874) (lf 5033746499) (lf 5033746499)) (node (lf 59930430971941) (lf 137999044706330) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391797) (lf 792724804620124198) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 15301640232) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 123158993305676) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 134702926594110) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 954863182198259723) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 12214255668) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400518164) (lf 134700912934920) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2040055) (lf 828759097586614280) (lf 2040055) (lf 2040055))) (node (node (lf 87421443301523) (lf 954846689523826712) (lf 87421443301523) (lf 87421443301523)) (node (lf 136351858475160) (lf 1116992771199598646) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853205) (lf 1103473178103300116) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 999887088139354132) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 128649974415400) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 9150611983537613340730) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 16845635652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 828753601907441700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 7527091331768779194412) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 17181819116) (lf 1130525565012131902) (lf 17181819116) (lf 17181819116))) (node (node (lf 3288473609) (lf 981896874993221643) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 981894675969933364) (lf 35737416605737) (lf 35737416605737)) (node (lf 135254830006422) (lf 137997836746760) (lf 135254830006422) (lf 135254830006422)) (node (lf 1007723) (lf 74773770731528) (lf 1007723) (lf 1007723))) (node (node (lf 84122774184073) (lf 9150485864056349065240) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029098) (lf 8634031089679745056822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070927) (lf 1130488178931875862) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 855765298966937620) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 981886979388424232) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 14630469696) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 1103490771363348516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162443) (lf 855775194571587622) (lf 3162443) (lf 3162443)))) (node (node (node (lf 684626317392527492) (lf 10200743947) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964965) (lf 8265042159511796252716) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040845519) (lf 9150612001129799385178) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 138001997692998) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 1026943867054456843) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 1035944469373550644) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1103472078054785036) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 666609717644263436) (lf 2105565) (lf 2105565))) (node (node (lf 3959676955) (lf 8486511163792654336024) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309487) (lf 9150639002936354357302) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 134700241584150) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 828753600967917590) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 1035937872303685672) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 112163608428616) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 1130507971215212582) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490133) (lf 108864000032838) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 1026940568519524392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 136352864600136) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693613) (lf 138000118513706) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401540) (lf 102258474123275) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 8634103141776224976940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 128658296356966) (lf 1728659) (lf 1728659)) (node (lf 991349) (lf 666607517547266056) (lf 991349) (lf 991349))) (node (node (lf 954846693886673028) (lf 954846689523728408) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 15704342580) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 137998105378828) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935))) (node (node (lf 156136825323532) (lf 1053936877918584872) (lf 156136825323532) (lf 156136825323532)) (node (lf 15235342531) (lf 8412670162993851039802) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280612) (lf 137999044902938) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 104465953980478) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 15704342568) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 126457528238156) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493358686254) (lf 138002266783818) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 918836583665713163) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 981886979388424244) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653364884) (lf 1103473177297993736) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023607) (lf 101164197216264) (lf 2023607) (lf 2023607))) (node (node (lf 10671562903) (lf 10200973336) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 8486403093894271664182) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 101165002874900) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 828755799856988180) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 900819985864507432) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 136351925076026) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526599) (lf 16845635664) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522881) (lf 828755801064947750) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 9150404810258172526636) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 9150611997831264501844) (lf 7449747535) (lf 7449747535)) (node (lf 17181819056) (lf 16442327108) (lf 17181819056) (lf 17181819056))) (node (node (lf 10805715085) (lf 1008922871206674443) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 1117002666804314164) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332377) (lf 1130525561388253192) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056411) (lf 6051198665889813790732) (lf 2056411) (lf 2056411))) (node (node (lf 101715094462601) (lf 8412634115505134338072) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227823600260169882) (lf 8412697182392592056374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 1130496975025029142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375389) (lf 891794095985967124) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 1116994970222805032) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 15301640256) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500754985) (lf 134701180911652) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391821) (lf 101166881767472) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900803498022609030) (lf 102258474024971) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403915789) (lf 7822338316140471222316) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553310987325458780586000) (lf 128657491050586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 138002265997386) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 15033171979) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461588500) (lf 1008926169741606964) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 1103475376589717516) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007229) (lf 828747003226963980) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897410068490) (lf 8486529178191163850776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192414) (lf 954865381221597242) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 738678310154043418) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275589) (lf 954875276826345512) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490503816) (lf 8634031099575349706824) (lf 13490503816) (lf 13490503816)) (node (lf 109412288176133265261412394) (lf 134701315129382) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3277145) (lf 12348751952) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 104459510874174) (lf 155653)) (node (lf 94569074278532) (lf 1053954470104891432) (lf 94569074278532) (lf 94569074278532)) (node (lf 50032947060803) (lf 8486511190180933402696) (lf 50032947060803) (lf 50032947060803)) (node (lf 129207851638955) (lf 137999850209318) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155085) (lf 126452897726504) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 9150503889449974857772) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 125359358771296) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 138003608223824) (lf 2023651) (lf 2023651))) (node (node (lf 3556941843) (lf 15435874315) (lf 3556941843) (lf 3556941843)) (node (lf 65425170161703) (lf 1026943867054456884) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610379350171) (lf 76974068891660) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105593) (lf 738678309214519308) (lf 2105593) (lf 2105593))) (node (node (lf 102265185853586) (lf 128653061865496) (lf 102265185853586) (lf 102265185853586)) (node (lf 21475369022) (lf 8043681238323460374586) (lf 21475369022) (lf 21475369022)) (node (lf 15504007363) (lf 138001058578458) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 7453250302382673575962) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 1035951066443415592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 9150539935839179931724) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726061) (lf 1130512369932877872) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 125351036878859) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 128654404042796) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 138003608412254) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007269) (lf 738678308946083848) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 774702702281457688) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8264979114614571089974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 1103466581033435156) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 747685509006147604) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 109955995041832) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 8265123232001670463546) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260004) (lf 138000119103530) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440955) (lf 12349341784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 918828887084269612) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 8412697198885266473044) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 12349038696) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 12482723847) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 116553870213172) (lf 12819226795) (lf 12819226795)) (node (lf 14966907031) (lf 138001058430984) (lf 14966907031) (lf 14966907031)) (node (lf 1693419988264583256) (lf 74772159954952) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1253401) (lf 8264979098121896673304) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 8412634131997808754742) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913153249393756454942) (lf 1103490770289606676) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162391) (lf 101165002424340) (lf 3162391) (lf 3162391))) (node (node (lf 88521290481808) (lf 1035927976698888232) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486189767) (lf 1053954470104891456) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 138004682506350) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260741) (lf 891813892429758502) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79790579942186610048679940) (lf 3506557) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578930204834) (lf 102266124582956) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731143) (lf 128657088397396) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 16845176900) (lf 974947) (lf 974947))) (node (node (lf 792721505079361672) (lf 1053958868151468043) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3557187603) (lf 1035940071326974004) (lf 3557187603) (lf 3557187603)) (node (lf 53332287234073) (lf 1103463281961631756) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711434936395595868) (lf 7010429357724455305228) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6789122479188201341064) (lf 8486457120597125791768) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356244527) (lf 8634085132875273601078) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345490593) (lf 134700241289238) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178789) (lf 81369766690836) (lf 3178789) (lf 3178789))) (node (node (lf 15235080355) (lf 128649974513704) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 16643981376) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 134701181108260) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244369) (lf 1071961177267748926) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 909835981749305414) (lf 286731)) (node (lf 1026915284114751620) (lf 1008922871206674472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224435015574619766954) (lf 1130507971483648042) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 81000834017446539126980612) (lf 837764092583575563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 116559775957036) (lf 95119232770189) (lf 95119232770189)) (node (lf 12470404363979179180050) (lf 128657893703776) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056403) (lf 138003608223832) (lf 2056403) (lf 2056403))) (node (node (lf 3556941829) (lf 15704342539) (lf 3556941829) (lf 3556941829)) (node (lf 11437512780695877238806) (lf 1035953265466703924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 1130514566540247052) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952621714) (lf 837764092583575592) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4765294659) (lf 109963645616186) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 1130512368456482842) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211569) (lf 84669375381530) (lf 3211569) (lf 3211569)))) (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 1035953265466703912) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173263995074) (lf 8412724216084984234060) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906676941) (lf 1130525564072607792) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 425995) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 1008906378532012084) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 1103464381204840456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 828752500516749320) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632912558071889926) (lf 837753097467363352) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136901614297241) (lf 102266795671606) (lf 136901614297241) (lf 136901614297241)) (node (lf 761941) (lf 137999447916564) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 87970862891028) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 123151745187880) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 8486511182484352008250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 138001461280830) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 10738139204) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 1053936877918650412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097464460) (lf 8412724220483030745172) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1076488969238724782) (lf 138001460625470) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 13422878792) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 524340) (lf 16040583343) (lf 16040583343)) (node (lf 122059885166742) (lf 1130512367248523272) (lf 122059885166742) (lf 122059885166742)) (node (lf 136905708437688) (lf 891787498916200456) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48929945329673) (lf 7822320290746845429784) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276715) (lf 8265096208204882935862) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195727) (lf 137998642053140) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 101165002588180) (lf 3293463) (lf 3293463))) (node (node (lf 1008894837821472912) (lf 102258876825640) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486430125394151096454) (lf 1053958868151468096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 134702523777060) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260743) (lf 999900283486847014) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869320014209030) (lf 128651921014795) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 11543248940) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 8634085152666482901082) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 134703462678598) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 1026940568519524363) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 981901273039798324) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601361141784) (lf 1130488178260787212) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2056381) (lf 666609716033650700) (lf 2056381) (lf 2056381))) (node (node (lf 828750302635278472) (lf 9150566928849641881624) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638576148527) (lf 8634103147273783115830) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214564941984) (lf 137998776270870) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211559) (lf 1071938082557329428) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 954873077803057192) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 8486421118188385828936) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930565173291) (lf 1130496976098770982) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391829) (lf 12348751940) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 108858631192646) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1117009263874179112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 8634112164368642523208) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742797) (lf 134701583564842) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835717) (lf 1008900880973791243) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 8634085127377715462188) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 9150639028225121796196) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1130534363252768862) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 83566373699608) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 1117019159478976564) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 1103503963892465676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 101164465717260) (lf 3293443) (lf 3293443))) (node (node (lf 156136825372692) (lf 1008900880973791272) (lf 156136825372692) (lf 156136825372692)) (node (lf 5570617411) (lf 9150503897146556252218) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 134700509888538) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 101166211137574) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3506539) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 1053968763756265512) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 8634103159368411021388) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648378493627318318) (lf 138001461477438) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1187975) (lf 1026920777309929483) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 102258876825652) (lf 4228243495) (lf 4228243495)) (node (lf 134155184283858) (lf 137999447818248) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712130743) (lf 855785093397463048) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615582834835) (lf 1026904284635496472) (lf 100615582834835) (lf 100615582834835)) (node (lf 136351858475160) (lf 12214337590) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853197) (lf 1103475377126588436) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 87970863185940) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 136347495333928) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 125356808634426) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808136231) (lf 138001998151750) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 828759099465662500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 7822239236948668891180) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 123159530176596) (lf 5436465227) (lf 5436465227)) (node (lf 140753462198448) (lf 138001460822078) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 5435957257) (lf 13690830859) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 1008916274136809524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568218308758) (lf 134699301928968) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007707) (lf 5534689831825006821388) (lf 1007707) (lf 1007707))) (node (node (lf 101715094462613) (lf 109961363914776) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029082) (lf 9150539923744552026166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070879) (lf 137999447932950) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 909808493555908628) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 1008908577555300392) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1053965465221333056) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 1130512369127571492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195211) (lf 792726998811541546) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7379382255801213173892) (lf 9060122664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 8486403088396713525292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998051014) (lf 125358956118106) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 679987) (lf 1130534361642156102) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 1053965467167572064) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703204) (lf 1053958868151468084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52233044189211) (lf 1130493675819008012) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105533) (lf 8781316788803793485836) (lf 2105533) (lf 2105533))) (node (node (lf 6107160603) (lf 8634085116382599184408) (lf 6107160603) (lf 6107160603)) (node (lf 105015911309471) (lf 128655075131446) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 137998776467478) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 765694405930991638) (lf 3326247) (lf 3326247))) (node (node (lf 55528357437477) (lf 1053952271081603112) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745161) (lf 8265096218100487585864) (lf 57730333745161) (lf 57730333745161)) (node (lf 58830516477995) (lf 137999849914406) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539285) (lf 1071965575314260038) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1053962166686400552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 8265096220299510841420) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315497005) (lf 1130525563669954602) (lf 7315497005) (lf 7315497005))) (node (node (lf 112161729937549) (lf 116557292929076) (lf 112161729937549) (lf 112161729937549)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 136354877866086) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 666607518621007880) (lf 958565) (lf 958565))) (node (node (lf 116558434312338) (lf 1008889885857480728) (lf 116558434312338) (lf 116558434312338)) (node (lf 135802505322663) (lf 16643981364) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321755) (lf 1103512759985618956) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 675621313871790100) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8486457139288823463994) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 1130534358689366042) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359031) (lf 12349341764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 16643981352) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 9150639015030982262860) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 16443179088) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 954865381221548043) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 1026922976333217844) (lf 11879702695) (lf 11879702695)) (node (lf 134155184283796) (lf 1130494775062216712) (lf 134155184283796) (lf 134155184283796)) (node (lf 2039929) (lf 101164197281800) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 8412535036313332006936) (lf 12282175639) (lf 12282175639)) (node (lf 34638576050203) (lf 9150485880549023481910) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1103486372243030036) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 765693306419363860) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 918834384642424872) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 1117002666804314176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 16442982488) (lf 131407143526567) (lf 131407143526567)) (node (lf 3547567) (lf 765703202024013862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 100067101294636) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 125358553464916) (lf 5302214727) (lf 5302214727)) (node (lf 17181802672) (lf 16844980292) (lf 17181802672) (lf 17181802672))) (node (node (lf 11879456909) (lf 1026937272333533268) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 13422362676) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865737) (lf 134699302060040) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056379) (lf 6124985642184786214924) (lf 2056379) (lf 2056379))) (node (node (lf 88520954912905) (lf 9150503878454858579992) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107373) (lf 8634058111277509328950) (lf 12685107373) (lf 12685107373)) (node (lf 53332555800657) (lf 1130500273559961622) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391773) (lf 891794097059708948) (lf 3391773) (lf 3391773))) (node (node (lf 12013838499) (lf 112155286831144) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 1053968763756265536) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 137999715794980) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 855780692129726512) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106507) (lf 112155286634507) (lf 106507) (lf 106507)) (node (lf 11068262641749675245580) (lf 8265060173910305767468) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396576851988690042896) (lf 136354072559706) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 1130525565817438282) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 1053967666190827620) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1026940568519524404) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1130496974353940492) (lf 50033349713947) (lf 50033349713947)) (node (lf 1941725) (lf 693631312992616460) (lf 1941725) (lf 1941725))) (node (node (lf 102815008776339) (lf 125354526933016) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844126878) (lf 981886979388473402) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772459235) (lf 1130494776270176282) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 765699907918315546) (lf 3244331) (lf 3244331))) (node (node (lf 88253503491431971867082756) (lf 981896874993221672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490503816) (lf 9150539933640156676168) (lf 13490503816) (lf 13490503816)) (node (lf 109412288167125515646877738) (lf 137999850012710) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342681) (lf 122058139484248) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 5906235460) (lf 286725)) (node (lf 125355869642914) (lf 1117004865827602472) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 8634085142770878251080) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498250) (lf 1130534359494672422) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 24740152582149) (lf 327691) (lf 24740152582149) (lf 24740152582149)) (node (lf 103915728511147) (lf 112161729380396) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107603027) (lf 8634112177562782056544) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 16442523728) (lf 2023635) (lf 2023635))) (node (node (lf 3556974613) (lf 1117021359509012586) (lf 3556974613) (lf 3556974613)) (node (lf 65425170161687) (lf 1053965465221333044) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510733439179) (lf 1103490769752735756) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018081) (lf 101165808320524) (lf 17249018081) (lf 17249018081))) (node (node (lf 119857371898002) (lf 136349643374616) (lf 119857371898002) (lf 119857371898002)) (node (lf 175926223028272) (lf 8412616119798322495546) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1130507970409906202) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 792718202718519322) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 1053965465221333032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982156300482) (lf 116561923440716) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1941733) (lf 1130514568956166192) (lf 1941733) (lf 1941733))) (node (node (lf 647185) (lf 126450682724359) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 136350985551916) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076821) (lf 1103458883646619656) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007253) (lf 747685508200841224) (lf 2007253) (lf 2007253))) (node (node (lf 30238650343447) (lf 7527046284777389129752) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 8412553067204515938358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 1130488178797658132) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 792721505279934484) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 112155286732840) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 8412697184591615311930) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788370084) (lf 138000521756720) (lf 134155788370084) (lf 134155788370084)) (node (lf 3506491) (lf 12349341800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 954857684640104492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129757137707210) (lf 8486484175180238897236) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040911023) (lf 138004682702958) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 12483354682) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 125351036977204) (lf 16040452267) (lf 16040452267)) (node (lf 16577716375) (lf 1130507969201946632) (lf 16577716375) (lf 16577716375)) (node (lf 1693419988130267224) (lf 74772696825864) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 13745439023113) (lf 102264782405656) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559963) (lf 9150503894947532996662) (lf 105016045559963) (lf 105016045559963)) (node (lf 1576312652513787934) (lf 1130512368053829652) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3211543) (lf 891813891221798932) (lf 3211543) (lf 3211543))) (node (node (lf 1008894837821472912) (lf 1053942375476805672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503794375) (lf 1117004865827602496) (lf 15503794375) (lf 15503794375)) (node (lf 135805189808295) (lf 1103473179177041956) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 909828290939273254) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944579064422562) (lf 1026915279751872556) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449862223) (lf 136353669906516) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 138004682096708) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 1117009264881107028) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 1053954470104891444) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 666609718919331852) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105595) (lf 666609715228344332) (lf 2105595) (lf 2105595))) (node (node (lf 720660063086346376) (lf 8634031073187070640152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356244511) (lf 9150593966940080570422) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589668572) (lf 137998776172566) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195173) (lf 81370840432660) (lf 3195173) (lf 3195173))) (node (node (lf 12013887651) (lf 136347495432232) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 8043699260418551283784) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757233557544) (lf 137999715991588) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293521) (lf 108863999754308) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548875) (lf 3293535) (lf 8191264204709729747014) (lf 548875)) (node (lf 125355869642884) (lf 1026937269984591912) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 8634103157169387765832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444022773874507946) (lf 138000118349866) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 95117487743109) (lf 918828887084204043) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511141) (lf 8634058105779951190060) (lf 103915728511141) (lf 103915728511141)) (node (lf 1745107) (lf 136354475212896) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 16442523736) (lf 2056371) (lf 2056371))) (node (node (lf 5704425477) (lf 16644104312) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957927) (lf 1053967664244621364) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 134699570298892) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 101164465553420) (lf 3195139) (lf 3195139))) (node (node (lf 1812111373) (lf 94562295316520) (lf 1812111373) (lf 1812111373)) (node (lf 5033730115) (lf 7822338323837052616762) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1130514567479771162) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 101166076919844) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1053967664244621352) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212802) (lf 8634085144969901506636) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906676909) (lf 134701986414640) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 837769590141796359) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1026920777309929524) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 1130485978969063432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 828753600028393480) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856673923078) (lf 83567179104280) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416630936) (lf 900819985864589366) (lf 12416630936) (lf 12416630936)) (node (lf 761933) (lf 1103472078591655956) (lf 761933) (lf 761933)) (node (lf 3178765) (lf 891800697082265620) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 125351036878888) (lf 12819112095) (lf 12819112095)) (node (lf 97926681079912863791333380) (lf 123157785346106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 16442982468) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 122056528871492) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 1116987273641361452) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097464460) (lf 8486511196778003169364) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960177) (lf 134702925807678) (lf 16040960177) (lf 16040960177))) (node (node (lf 3288473613) (lf 13422362635) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 918844280247222324) (lf 1450033) (lf 1450033)) (node (lf 135254830104726) (lf 1130514566271811592) (lf 135254830104726) (lf 135254830104726)) (node (lf 140754200461496) (lf 74772696924168) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1261056275853246472) (lf 8265042148516679974936) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911211163) (lf 8412670160794827784246) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321423) (lf 134700107235348) (lf 15101321423) (lf 15101321423)) (node (lf 3326231) (lf 101165002719252) (lf 3326231) (lf 3326231))) (node (node (lf 123156108083344) (lf 918836583665713192) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646665) (lf 14227767360) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 101166076616740) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293511) (lf 101166210678822) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110511187370117) (lf 83571943833624) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416811) (lf 7527172396562072010796) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972615) (lf 9150593986731289870426) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 138001997561926) (lf 1007667) (lf 1007667))) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1008922871206674484) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987383320) (lf 134700912967692) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105589) (lf 666609716570521612) (lf 2105589) (lf 2105589))) (node (node (lf 828750302635262088) (lf 119856968712216) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96111964126363120197550110) (lf 125356540198966) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140752589668512) (lf 134700241453078) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227943) (lf 693636811892932630) (lf 3227943) (lf 3227943))) (node (node (lf 29139809902627) (lf 1008916274136809512) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333810761) (lf 8633995070778330677320) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930564976683) (lf 134702523793446) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424597) (lf 108863999836230) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 999910174259544138) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 14227767336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 126457259802696) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 138000118448170) (lf 7315742765) (lf 7315742765))) (node (node (lf 94567664820356) (lf 11543085067) (lf 94567664820356) (lf 94567664820356)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794259) (lf 128658162139236) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 5460866824533992112136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235077) (lf 837753097467265048) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 15435874356) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1130525561656688652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 855760900920426508) (lf 3318163) (lf 3318163))) (node (node (lf 156136825372684) (lf 1026915279751708712) (lf 156136825372684) (lf 156136825372684)) (node (lf 13624729795) (lf 112162668904506) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 137999044771866) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473717) (lf 91270203375654) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 15435874344) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 9150611993433217990732) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 16443179076) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 918836583665713204) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364884) (lf 1103472077786349576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023655) (lf 101164197117960) (lf 2023655) (lf 2023655))) (node (node (lf 10268893331) (lf 1053925882802372632) (lf 10268893331) (lf 10268893331)) (node (lf 136351858475160) (lf 7822320307239519846454) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305045) (lf 1130496974890811412) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 828752501322055700) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 426024) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 126456320278586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 138002266587210) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 101166076461092) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 8264961094718503436332) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 8486529211176512684116) (lf 5436465223) (lf 5436465223)) (node (lf 15973843120) (lf 1130534361105285182) (lf 15973843120) (lf 15973843120))) (node (node (lf 5436219409) (lf 981901273039798283) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 1026930672914726964) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287332425) (lf 137997836812296) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007675) (lf 5682263784414951669772) (lf 1007675) (lf 1007675))) (node (node (lf 88520954929289) (lf 7822338305145354944536) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227824150619963546) (lf 116560447045686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926708908190) (lf 1130493676490096662) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 81369229721620) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 1026922976333217832) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 15033172032) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498665) (lf 1103492970386636836) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244363) (lf 93464394596394) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900799099506311300) (lf 3489988619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416805) (lf 8633977040986658373676) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395977) (lf 126458467762266) (lf 53331750395977) (lf 53331750395977)) (node (lf 111830139851395718072385586) (lf 134703731048522) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 1053965465221333003) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 1117009263874179124) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398212635) (lf 1103473177566429196) (lf 51133398212635) (lf 51133398212635)) (node (lf 2007277) (lf 6051225687487578062860) (lf 2007277) (lf 2007277))) (node (node (lf 6107127827) (lf 9150593950447406153752) (lf 6107127827) (lf 6107127827)) (node (lf 860289795624386718) (lf 136351656640566) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 1130534358420930582) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 101165136805910) (lf 3457321) (lf 3457321))) (node (node (lf 55528894308389) (lf 1117002666804314152) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646790) (lf 8412670170690432434248) (lf 1646790) (lf 1646790)) (node (lf 109412288176133265261609034) (lf 1130512369261789222) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3178841) (lf 111063023091786) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1117012562409111592) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 8412670172889455689804) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941739) (lf 138000118644778) (lf 1941739) (lf 1941739))) (node (node (lf 112161729912964) (lf 116553870114827) (lf 112161729912964) (lf 112161729912964)) (node (lf 8707709976289488486540) (lf 125355869110316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 136355146301546) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 828744803935240200) (lf 958549) (lf 958549))) (node (node (lf 954846693886673028) (lf 1026904284635398168) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 7527109351664846848054) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869909) (lf 1130534357749841932) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 828747003763834900) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 11543085096) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8634031091878768312378) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 134701181567012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 108864000491590) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 819749693805723692) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 128656551526476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943847) (lf 16845832272) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433735) (lf 981886979388424203) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 1053944574500094004) (lf 12819243183) (lf 12819243183)) (node (lf 14967005383) (lf 1103475376321282056) (lf 14967005383) (lf 14967005383)) (node (lf 66528440295513) (lf 101164197412872) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282159251) (lf 8633895965198249279512) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 109963377180726) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 1130507970007253012) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 828759098391920660) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 954863182198259752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 113812943986883) (lf 13422362688) (lf 113812943986883) (lf 113812943986883)) (node (lf 127008828350631) (lf 138003608764510) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178821) (lf 828759099599880230) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 7527109346167288709164) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 958563) (lf 16442392644) (lf 958563) (lf 958563))) (node (node (lf 10805715081) (lf 1026937269984591883) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 954875276826345524) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 137997836943368) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007725) (lf 6272559594774731063308) (lf 1007725) (lf 1007725))) (node (node (lf 101715631349909) (lf 112160387203096) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685099180) (lf 119858981978166) (lf 12685099180) (lf 12685099180)) (node (lf 1585320401457348696) (lf 134702523662358) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 909808493958610964) (lf 3440925) (lf 3440925))) (node (node (lf 15235063971) (lf 116553870213160) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 15435874368) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738601) (lf 134701180977188) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490125) (lf 891817192172601406) (lf 3490125) (lf 3490125)))) (node (node (node (lf 221195) (lf 116557292929064) (lf 221195) (lf 221195)) (node (lf 11068532859376786292772) (lf 8412634126500250615852) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502292496) (lf 8486529217773582450784) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007251) (lf 138002266128458) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 15301927012) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 1053962166686400564) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961290) (lf 134702523580428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1941693) (lf 7305604284502109274124) (lf 1941693) (lf 1941693))) (node (node (lf 120407194820755) (lf 9150620972045170425880) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015575691422) (lf 1116994970222854202) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 1130496975293464602) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 909815095994433562) (lf 3260715) (lf 3260715))) (node (node (lf 88255274378863047984037892) (lf 1008918473160097832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490503816) (lf 116561655005256) (lf 13490503816) (lf 13490503816)) (node (lf 131407411962059) (lf 134701315194918) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359067) (lf 12348883032) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 6979977284) (lf 548869)) (node (lf 1026915284114751620) (lf 13690830888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 9150593976835685220424) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234498218) (lf 1130500274902138922) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5167489029) (lf 94561490010123) (lf 5167489029) (lf 5167489029)) (node (lf 97318390292621) (lf 8412670155297269645356) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 126458870415456) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 16845176912) (lf 2023603) (lf 2023603))) (node (node (lf 5704458261) (lf 1117021358502264843) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503578662) (lf 1117015860944044084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733373595) (lf 1130512367516958732) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105569) (lf 828752500785184780) (lf 2105569) (lf 2105569))) (node (node (lf 119859250970779) (lf 94561490010152) (lf 119859250970779) (lf 119859250970779)) (node (lf 21475369008) (lf 8486403096093294919738) (lf 21475369008) (lf 21475369008)) (node (lf 15772442819) (lf 134700509724698) (lf 15772442819) (lf 15772442819)) (node (lf 3522861) (lf 101165405241370) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 1117015860944044072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576194228418) (lf 8265123241897275113548) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1941709) (lf 138000521101360) (lf 1941709) (lf 1941709))) (node (node (lf 253963) (lf 425991) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 918834384642424884) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1130480481410842632) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 101165808287752) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 7822194189957278826520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 8633913996089433210934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 134700913033236) (lf 794717) (lf 794717)) (node (lf 3260681) (lf 101165808386068) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 116553870114856) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 8634058113476532584506) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 16443179168) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522875) (lf 130854233047150) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1008900880973856812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027404) (lf 9150566961834990714964) (lf 120960038027404) (lf 120960038027404)) (node (lf 131407411994831) (lf 1130512370872401982) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 927837191354318982) (lf 12482723851) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 128649974513716) (lf 12819226791) (lf 12819226791)) (node (lf 16577519767) (lf 134699301765128) (lf 16577519767) (lf 16577519767)) (node (lf 140754200477940) (lf 74773770567688) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48929945346069) (lf 954846689523925016) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399648923) (lf 112162400469046) (lf 103916399648923) (lf 103916399648923)) (node (lf 1576312102422429726) (lf 1130514567077117972) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227927) (lf 909828289731313684) (lf 3227927) (lf 3227927))) (node (node (lf 123156108132504) (lf 1116992771199516712) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503777987) (lf 13690830912) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846534) (lf 1103475378200330276) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211591) (lf 101166210482214) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 1053936877918748716) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 8412724223781565628506) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 1130514570432561222) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 1117004865827602484) (lf 12550856883) (lf 12550856883)) (node (lf 66526426767385) (lf 1130484879725854732) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056429) (lf 7305577262904345001996) (lf 2056429) (lf 2056429))) (node (node (lf 828750302635278484) (lf 9150539907251877609496) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738356211759) (lf 123157516910646) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709958095008) (lf 1130512368188047382) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227941) (lf 999880487445659668) (lf 3227941) (lf 3227941))) (node (node (lf 15235113123) (lf 524328) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 8265060189303468556360) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 1103512761596231716) (lf 1925227) (lf 1925227)) (node (lf 3342673) (lf 111063023042628) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 108857557385286) (lf 286739)) (node (lf 1368103) (lf 1035944469373550632) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 9150611991234194735176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941613) (lf 1130512369530224682) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 954857684640038923) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 9150621013826612281444) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 138004682096728) (lf 1859795) (lf 1859795))) (node (node (lf 5704687637) (lf 16643981323) (lf 5704687637) (lf 5704687637)) (node (lf 105015777091751) (lf 1117018059967332404) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 137998105182220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619))) (node (node (lf 6241345557) (lf 918828887084204072) (lf 6241345557) (lf 6241345557)) (node (lf 5570601027) (lf 8043699252721969889338) (lf 5570601027) (lf 5570601027)) (node (lf 59930430971973) (lf 134700509823002) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375413) (lf 90170691747876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3441003) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 1117018059967332392) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 9150593979034708475980) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1130534360165761072) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 837769590141796363) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 1116992771199516724) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726246480931749908) (lf 1130488177992351752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130791) (lf 765686709349597192) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 918817891967991832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16644513974) (lf 1053942375476887606) (lf 16644513974) (lf 16644513974)) (node (lf 15101305051) (lf 738671711003901972) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 87970862989332) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 126450682724392) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115943860034904068) (lf 8486529196882861523002) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 10738425924) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 10738270296) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 11543150636) (lf 129204361732267) (lf 129204361732267)) (node (lf 129757137707148) (lf 8634085149367948017748) (lf 129757137707148) (lf 129757137707148)) (node (lf 17248936113) (lf 138001460691006) (lf 17248936113) (lf 17248936113))) (node (node (lf 5435957261) (lf 954875276826345483) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365801) (lf 954873077803057204) (lf 26941189365801) (lf 26941189365801)) (node (lf 135254024700054) (lf 134699301863432) (lf 135254024700054) (lf 135254024700054)) (node (lf 2056315) (lf 74773770665992) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929301) (lf 8486403077401597247512) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816351084699) (lf 8486457137089800208438) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321375) (lf 134700107366420) (lf 15101321375) (lf 15101321375)) (node (lf 3408153) (lf 1071957876316946452) (lf 3408153) (lf 3408153))) (node (node (lf 1335331) (lf 954865381221548072) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1053962166686400576) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 134701180813348) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342663) (lf 1071957877524906022) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110511187435657) (lf 954846692946640920) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 7822320301741961707564) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 123159932829786) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 1130525565549002822) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1026943869403299936) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1026937269984591924) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297449857048) (lf 137999447851020) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2105581) (lf 8191020978444014092300) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 8412724187497681911832) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 126456051843126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140752589652128) (lf 1130525562327777302) (lf 140752589652128) (lf 140752589652128)) (node (lf 3260711) (lf 101165808402454) (lf 3260711) (lf 3260711))) (node (node (lf 55528894275619) (lf 1026930672914726952) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852041) (lf 9150503904843137646664) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076801067) (lf 138001058676774) (lf 61030076801067) (lf 61030076801067)) (node (lf 3473749) (lf 108863999901766) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 6980042832) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1008926169741606952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 128656283091016) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315693645) (lf 134701583630378) (lf 7315693645) (lf 7315693645))) (node (node (lf 112159850864772) (lf 100059182432267) (lf 112159850864772) (lf 112159850864772)) (node (lf 6936768500368374268044) (lf 8486529189186280128556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728707) (lf 136354743648356) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 828743704423596040) (lf 2007157) (lf 2007157))) (node (node (lf 83572884127876) (lf 900803493189976088) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015642841255) (lf 1117021358502264884) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224362949183415074970) (lf 134699570495500) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326211) (lf 720658413683654676) (lf 3326211) (lf 3326211))) (node (node (lf 1279072873453092876) (lf 1035922479140667432) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161600707) (lf 8265096210403906191418) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1130525562596212762) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 96767761514544) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3260783) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1117021358502264872) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 125358016593996) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648378493627121710) (lf 134703463465030) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1433745) (lf 12214255627) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 954865381221548084) (lf 7449600047) (lf 7449600047)) (node (lf 134154714497172) (lf 1130493675550572552) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577781943) (lf 891813890416492552) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985504407) (lf 1116976278525083672) (lf 100615985504407) (lf 100615985504407)) (node (lf 16644513944) (lf 8265042165009354391606) (lf 16644513944) (lf 16644513944)) (node (lf 15101305037) (lf 134702523645972) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 828753600833699860) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 100059853537320) (lf 12819095703) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 128655343566906) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214755541699262988326) (lf 16442982480) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506497) (lf 90166933356580) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 8412535047308448284716) (lf 129204361715875) (lf 129204361715875)) (node (lf 6376005711) (lf 8634103163766457532500) (lf 6376005711) (lf 6376005711)) (node (lf 140753462198448) (lf 138001997414468) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 9731940489) (lf 1008922873824018516) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 1035937872303685684) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 1103503963624030216) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 720657313635139596) (lf 2056427) (lf 2056427))) (node (node (lf 101715631349911) (lf 8265060162915189489688) (lf 101715631349911) (lf 101715631349911)) (node (lf 9224218816401005428890) (lf 8265123229802647207990) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 81370840334356) (lf 3293467) (lf 3293467))) (node (node (lf 11208532131) (lf 1035930175722176552) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 1053967664244621376) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 1130514568150859812) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342667) (lf 855785096081817648) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900803497552822404) (lf 100059182333963) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416781) (lf 109962706092076) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750363153) (lf 9150639022727563657306) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023669) (lf 138002265931850) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 15033491552) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 14227767348) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909905947) (lf 1130494775330652172) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007261) (lf 6272586616372495335436) (lf 2007261) (lf 2007261))) (node (node (lf 6107389979) (lf 123155503644696) (lf 6107389979) (lf 6107389979)) (node (lf 105015844192430) (lf 900822184887844922) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181492323) (lf 137999447965722) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 855766398478565398) (lf 3162411) (lf 3162411))) (node (node (lf 55528894341157) (lf 13422362664) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490503816) (lf 8486457146985404858440) (lf 13490503816) (lf 13490503816)) (node (lf 109412288176133265261609002) (lf 1130514568285077542) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3227993) (lf 111063023157322) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 14630469672) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461699) (lf 8486457149184428113996) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726117) (lf 1130534359763107882) (lf 15906726117) (lf 15906726117))) (node (node (lf 139275) (lf 119852807651339) (lf 139275) (lf 139275)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 16442679364) (lf 1744981) (lf 1744981)) (node (lf 958517) (lf 693629114774667272) (lf 958517) (lf 958517))) (node (node (lf 116558232961156) (lf 1035911484024356888) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 7822257256844736544822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 1103464382010146836) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 693635712381304852) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 100059182432296) (lf 4228112411) (lf 4228112411)) (node (lf 1017928978064261315) (lf 9150539925943575281722) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 107598678076773038304034852) (lf 137999716450340) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359035) (lf 111063023747146) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 837764092583641132) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344827939109294114897932) (lf 136353133035596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943823) (lf 16443179096) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695879) (lf 1026922976333217803) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 12482723892) (lf 16040468655) (lf 16040468655)) (node (lf 14161600663) (lf 1130496974085505032) (lf 14161600663) (lf 14161600663)) (node (lf 13872496543863466164312) (lf 855758701897170952) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282224791) (lf 100065759117336) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957909034) (lf 7822338321638029361206) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034719) (lf 134700107071508) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326223) (lf 792714904183635988) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954585) (lf 1008906378532012072) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490512067) (lf 954875276826345536) (lf 13490512067) (lf 13490512067)) (node (lf 135805726941383) (lf 16442982504) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195205) (lf 855785095410728998) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 8633913990591875072044) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449731147) (lf 126458065109076) (lf 7449731147) (lf 7449731147)) (node (lf 958547) (lf 138003608223812) (lf 958547) (lf 958547))) (node (node (lf 11879456905) (lf 1035944471588290644) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 1008918473160097844) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 1130534357481406472) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007709) (lf 6493920523659648335884) (lf 1007709) (lf 1007709))) (node (node (lf 101715094446217) (lf 8265096191712208519192) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 8412724203990356328502) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 138001058545686) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490077) (lf 909808494495481876) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 125351036977192) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 1117021358502264896) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 1103503965503078436) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178833) (lf 104465953390654) (lf 3178833) (lf 3178833)))) (node (node (node (lf 352267) (lf 116553870016523) (lf 352267) (lf 352267)) (node (lf 11068532857727317475340) (lf 8486421102795223040044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 8634103170363527299168) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007219) (lf 1130534361910591562) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 15301640203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 1117012562409111604) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961242) (lf 1130507969470382092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1810621) (lf 7453178237092054122508) (lf 1810621) (lf 1810621))) (node (node (lf 120409073901723) (lf 126454038577176) (lf 120409073901723) (lf 120409073901723)) (node (lf 860289795624386718) (lf 12482773050) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 1130500273828397082) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 828753601236353050) (lf 3309867) (lf 3309867))) (node (node (lf 125905692565667) (lf 1026932871938015272) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646728) (lf 119860189937736) (lf 1646728) (lf 1646728)) (node (lf 131407411962027) (lf 137999850078246) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391835) (lf 130854232637528) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba433c86d70d1612d44b251a38dae2c628d0c1df058209928cfcd7b046235fa49ac965126a041c5794965820a043c4b2519d857608828cdc6c123271b8c424885d10b51dd641f8774a19f1a0434584c886f3462c1bc46c38d32121426f851d0d85205615d90ce89a320542ae437986f2464c6c286d90db6061c091868b036a13423ffc85d0ffd466634584cc8f3f44dc3bd471f8e3e1e7a8cbc6d71471212e426884aa32b1cf405851939b0a08346b047eb90ba1faa8c8c69f05c20bd28c7c2651c15462e8c59048a31b35ec6c2868d0d021b5c36d8d5106520c04593918b8dae462c1b08be0a3171b5c5b9518985c20bca8c3c1b306fd46160d490e2a307174c818420d836208328c0c6d90db603bc0c450d981b243628bfcd7d0be236328bec0dd02aa01c281fd03f195d45ee36d81b706220dfa894c0d7225145e611e8d98a2ef02d486c51758dca1b9c32d5173824e03ac0738d24a20b02c488287788eef21543bb517181ae01c28b7c6d90dae384483e8e0ea2db21143b6516b81ba070a8b4c8450e49459e0288128a2cb1b6436b845f08c637dc83e8df4a2630144898516390ce1e7a8b0c6d90dae41f4734478b8d3e0bcc85b86c08e5f1e2c397515f8ef21e2e3c582d280e70114039515d9bee16cc733515b90ae1cba86ed0dd05a5456636c86d71af636342d9907d1b1540d633a86e3206a21028abce6909863a0a8aac8570ef144d689a876ca2a7014c8a351518e6a2154396512f819a09cc169471988be118c73347158f9e02c438c873e8e171da43b8870b0e2a1c843e6912ea29f1ce4058470f81621cd439c870b0e1e1c843e4912fa25e019a8a6c8450f91452e02980551be945260e78264a28f075410a51458b66450e1c883baa2830094132513fa0fa39ba89ec0630006049a89dc72f0f17215c3c55139835a36a2899d133016144de4228746a26b211439c51338e7641c4093513181621ce43878747025d1e3638a878ca25f001c1da512d80fa01fc6be512b90aa1d0a894c043012943e602890f8a24f018c86dc0b121b61c82892c2c700b60c3c110475590721d52891c6db061e0dda890c2c306f5447e163837aa1d343a43b4511d833a049a88dc2c70649446642a8768a22f015c03851158db60dea889c8570ea1444637586e70db61b5c14e82a10586443e0ec8264a21b21543e2510b88aa01540d0910981621ce438787c90765441e0588751220b215c39b5103835a440636d90ff857a0dea87ec6db21f706b41bd50f981d643de05887390e1e1d1c09450f580960252879c0ed028143c63a490ef90721dba876c12700c643ae3a190e990aa1c823a0c8570e81439e38a8770a1cb41f4269482d90ba20b286fc77101621c5439e420d8db61b6486f4205840a006c10650e38db61b640c350e183aa084a86fc0f503154376058878921b7215439a50d98092025286bc6d90dae118422e90d59ce641f473f50d38d161342868c05b058e433e0eb822080ef015c03b50cd816a02dc1bd485990b21b8a865c6e70dca1942864c68b0d020f2c23684cca18f11b42b250c58d161a0426743798db60dde1bc80c106ed430e36d86d70596192c061837aa1831a9429c84b2a14f429c3cf471d83c2078c34a46c3895a1fc4361871d10a142fe293855ca17b04ec19250bb8d52175c35f50b982ee064a85bc8490f2321743c8471b90961c6c3da8380a16b0b341c050b38f6e0e0a858ca9b215f1ae4856c6a10e061b1a855d06500551c7e38f87b107050c261c1830921531ec43cdc8670f351e4e3c983830e361ed2853c8670f1d429617a90678dc6419c3c950a38d321b0a850c75d0fdb21343f647fd8ffa219c3ac4207809a081a3d2c80510321e9284fc8670ff942763fe8867108d426e07082daa1331a8436350978db60d4c1aa82ed04bd42563ae9093909a1e4a848c2c304b9423e160825ea11b14e431584448913121424483ab002a1ef442a8708a1171884299841d08892056425884d1029422635185a10df612ca843c1db03b241da842c35320ee0764841c2c304bd420626184bd01fd41fe02b80df00e1410e1ca9042a0fb119c1ca842ca0f703b408b46cd8e0a1b3283cc117004a08221abc6db06b60d5a83bc6db06ad41d605a80b90aa91b2e35886ca80e7015c06e815b00e541ce3e5907190721d22837c1af0aa941b605f802aa0d71a6c2cf90698dc62074833c84d10bd41960ed81dd0d29418e234842ca0c31ac4363505f81ba06ac0aa81c2a0bb194432d82bf20b711c406350598a6e112a82bc6830d1e133282ac45308f9414e06e81ab02aa0712828c0dd00ae0584038504f82ba0482826c537089d073605980bb0391071e0e680b5038d29a6534835b16f9412e06081c8a0931b5c36d8bb6a08f015c06f8074a08b1f1442a87dea087119c21244d18d021332265c4d10d0a132a820c6e50dd215ba81fcccd09f2336281ec6e30702216c42e87b2a0771aac27286c2a073147c36984050c2640de27e86e30ffa40d64338858a0671b4c30984050bf140c634c86c10b3240be424881b90ba206a816c6e30f0a20fc430502b8d1619f431790298a6e1c02813c6d30a3e101428050258b864062811c51b09fd408607e8184a03f1a6435586c2a03b1244249802aa0371a64361866705e50cfe36a82e506c20cfa80cc1df058208a235fc6990d7d) (ReplayFast.packedGroup 6 0x38346f5830322dd27ee2328ba70336013c03e80b10e7221143e4873d035606dc06186d90dae27ec83e842d0712013c6d08db31b620c0e2d991dc85fb0c0c17e903493f71b6436b86db13f636aa5d3c73d0356478a4fdcdb5067617c427c8ba68e7b45244fd8d2b0336030402786d70db635446ab8d6f00fa43bc8e1873d1ab209940ec8d55045a34846ba82b51abe1dc406880cb238a356a6afc5af1ae534864fd8d2b1aa245246b780c30dae1b6c060873d1ab209946ab81d91aaa08b48e190ef00fa066c027864b0b5643f43b882b31abd1dc686f82148e7b27ec8a48d6f2386355c8778d2b1aa201f40cd80c30182013c36b82ad1a4235d432585ab239608543b8880f0e7a02c487ec0d31ad534864fd8d57229235bc8e18d2b1aa21b6436b8d211ad213e46b2c5f118f1357e6b090fd1aa534868778d2b1aa201f4061804f0db21b5c83e8429085a359c2178027003a0e242d98d65006a0f4c1da87c50f8e215442b87bd0e1a0eac00a849f01d234846a98d5f02ba04628e5c2351ae545264fd81b9035e354a877c0c10dae1b6c0e781d504ca3562872c6d90dae117c23191d2a1af0ad402780d1239536961328da293f734ac06090e516f627ec6c290fd1aed2dee0d781bb1b5527ee8728b7b018227ec11a8e5321fa37024fdc0c1024643948ef8b7b01861ba436c868d0d021b9c36b86db1b4a0ca487790d7054e0ab48878e0b04ca46dc0148cff085a392c2258e49086613e44fd50d7a1ae03ac03e819b0186030405d804f0db21b5c72580d308ae02c439a87370e72215442b88450e421c343e9876d042a16ac3258e550b66391c83e8e4909f245241c4800723d30f2c1e68066a29302d40278015081600b4017842f012e33fa421c85d108619d2877d0d701d6066c02790ef23ce084a877c0c301821ba436c86e70dae1b6c15382ad1c42382c13291b7005233fc2168e4b0896392421989ba9b4b03ac5bd80c1009e1ba436c86e70db643f41bb82fb21de36d427c9149054e0ab46d28da3236e33bc6dc844b086627ea8a4c04f01d6066c8a491e78ee2203c3a5812ea1df066c06180c10db21b5c36d842d005209940978da30e920ab487790e0a3bf394487e8dbca1cb2dec0918d2b0d1a1a041af8301065243948e391df139208d474851df86020acc0d780eb0336013c097874910721dbc8a491d5846a37028e3cd97035e35da872c53b0246434a5bdc1231a56030436c868d0d021b5c3458d7b1b4243f40d783291be238045bd90e523831b6436d91d506c22ea25bdcda1035e38040608d2b1af6030c36c86d70db62dec6f58265005210b46fb84f9237f1b645e84b7b9b4206bc70080c1024643f46f88d2b1af61b6434086d70db61a2c19d8b7b21cb13e48728df6a31f013c116803300c5435e06086d70db6073c0ea918e9bd3387c8d78de88d8f1b1c6bf4d2ba38206a40da820d0186030436b917323ce46fc695846508c2435c8ef864aa37f1b6434086d70d1601fc04090e51c2134ae8b981a91b4606a41068d2b23d246fc8e381b30336030c06080bb009e1b6436b86db0312009401380e5085a049c3a488390e761f2c05882af0562088c7248e550b56170c8a18e46a3d306a48f151e7835206d46de51bf835206d48df8dbca3c3030c06086d708b6117c7378e9323b3170c32551bfa37e47068e081a91b4146fe06180c10db21b5c36d91bf08ba119423090d70c96170c8ec8e66a37f46fc8b981a923c2368a8f2c2b71c3d47868f087c9108a1ce40d4819b009e01fc15780b123c7034c6dc51e1a3c20bec0d480c3018202ec36c86d7044200a42168db4a3c345cc0b78965035247842f88da2a3c306a406180c10dae370c325804f0b56450c8efc5c31b6547761e983b4a3b716ac11151d9885a009c0c4514981821b5c36d90e1042644f68a48da2a1db013c89e880f0ee2084c007800521d944f602787290e9644f28ebc46521ad47068eb91c1041a06cc3468681041e0ca44e45135a26a08628ebc235035237028eac6d916b9474e6da907d1b6547468d78e1ca39f20e43d551cd9b4646bc6cf51c1a382471a8e5c0b10e6a21543c482d4a393099c16d51c7841a06a46a951c5a36e33a28e1c6d90dae11742308d6920fa359a8e0c1a903660c046d551bf836606a46d5510f9c420c046ad477f901e1dfa6e4c6d70db637248878e06a37b0afc32551af83b246ba3e0c8450f8146ee0ec829ca3731ebc3e751b78dae1b6c1438260a2a3454405851b58e6e02c28d9c2bf0ca146c68d18386a35f1b5c36d828304c544960eb9124a35b057419b51ab831a33fa8d4d1690e61469e0758126a34b0cec122519f80b620528cbc07f0489463632190caa30b1b6436d82bb05b602d40c3518185a20e1a4b2c379230a25928bcc2a1053e0ae413251738dae1b6c8d0496586f2017c4b2820d230205923d0c85d0f4125961bc8965041a34ae6a98145230234aa6cac7e71a4b1ebc3994743805e00cc67586c79af212d606d828f05b50de61bc8d250cf21a0437286c71b060cdc0ae8d7686f30de417d9197020212d40a18d831aee055c0b08d51195e36540288031233e36148c681a322e61d0c42a872122f235fc07082bb05b6469403280cb19d60a3c6bc823b1b3146961f98d98a33f0c3c881919ea1eb036c14790f4a347212c3da49658dae260a25ad1a30202)) (q (ReplayFast.packedGroup 6 0x43f436b86d9229241f48e98e55209203ac0bc833b1aca392272acd7521be39528e9d16f1a42386a8a4cd671c1e391c86fc0eb067605e286bc33b1b5541266b08d6921ca45626d8c30305fe45cc5c28da31b561eae36c86db0e7f0cec5d443058e7e02c217fc36b1a560c0c8b9912d0336030c06080bb009e1b6436b8305035606b40d78e211b5236c489c80b10e7620e43d590d721be41f48a491cb06761b3c290913d1cf6328427b904905fe0dba89ec33b0dae1b6c89e51cb9ade13e46b451499d2613e486a50dfa2e636c419d86d90dae39bc27c8e6706de10b417d90dea1af34ac1819173225a0304061836b060a06b46d4819b009e06bc89c80b10e6a21543ef86d90dae43f47388e6f1cd20fc427c847b2392399a6e1cd7508be35a26d4cda9055e0ac472390fd1ca936a68b98e0b1c1e43f48a443059b52435c1828dc29b53474c0dd830322e6435c8e591491b51472e8e990d702ee0dac695830322e644b40cd80b5009e1b6436b80b10e6e215c3a887790fa6472c6d9907d1b862dec6da90e50be21034124842f0112099c04d8ceea3a736f41b586d90dae13e48e951398186030436c86d72272475c73791e11b9144e687e8e6f08ae39a286ac6d90dae435286bc36b0606030c06090fd1b65388636c86d71c8e394483e84f91c9136c68b784f91c3536a670582b11ca90dae1d886810d1638841b58303170b448c6d4436b9b560c0c1b58d2b22e644b45c2819b009e4524058913921ae36c289ccb8506d60c0c69580c3018202ec36c86d722fe10b489c8d88a39310bc2144db19b6234ac1819173225a2e140cd804f06d64524058873710ae1de43a891cb067605e400791c8a3970c0c2f7d1731b450bfe2f485ef05fd470e0a281289b6305dc181917306d645245c291751a5644b40cd80b5018202ec6d191c31b614726122826722ea471605a80c105b5470e02780b10e7221143e4873710ae1de41e9838b076a16ac11181cf239209128bfc30322e634ac4b28d9ba2fe366a8acc5f10821452615791e4a2731ce442287c9071200a402783d323b60ed25c2c36b08c6118474981af1b850dae1d89175060645cc69580c300be1ba433c86d90d121b9c36b86db06d6118422d84551d0638546c88e871cee06ec1ef84291c960cec1fc85a11cb6113c5c2859321ea376a1b5c0c30dae030432585ab060634ac8b9912d0336013c36c913906d6387474382af07b202c48a4873908f6211421787c908520ed41c88e7c86d744e406186d70182192c2d58d2b060645cc896819b009e0f7c8a49159077244b40cd80c30db21b5c36d87c90f96211441c87390e9202c41578da31afa38540d5847b1ab210bc0758429025e38441b584f91751456602780c303360c0c8b98d2b225a030436b864b0b5644e41ef91c3035e456470d51c3809e030c0cd830322e634ac89680c10dae192c2d5913907be368c8acc2af01621cfc8dc804f0771452636c86d70fc61f9c42287af0f921cfc1da80b107120e44157842d1c2144e61818d2b227236148918d82a27344e472981ad1b8144e606186d70182192c2d5819b009e0f7c89c8dab1c9606ac6b080eb07721f143e5885510721f7c3a4847f0252155c0a181c6a2730c0c8919138a27f45a43f1513d8be22eda87ec6d723b14396157833b0022004c0bc84090495437e0148220a1af0ec4340868b1c4306ac0d784d28e1f013c387430588be1b6436b90e508ca388217fc30505fe40d2710c463035e35ca6e4d07d1cf51c6638c8e7308b639fa39ec73501610c0e39e81ab1b421cf40d59149060636f26d2c0c30dae030432586d90d121a042e68e8320fa114c73d43038e7a06ac69583031aed2e9e8968d7d03aa1dc2181cdc9174e030c06086d70606192c2d5873d0356066c02786d900fa36948f1877108ba11848e94da581821b5c36d81cf03aa36926e4c73d035647526afc3d908fd2e9e39e81ab036e2e9c1598daa974f1cf40d58da086071cf40db830313f727ec15a82b71be127ee70282b31ca90c0e39e81ab1b862e9c39e81b7229234ac36c86d7060638047288d9713f6386c19d8d5f08be118c6b9d13f1cf5357e4fd8e1b03aa34ac6cb807d0336030c02786d90dae02c439b873910ae21143bc87c9049617c473d907d085a39bc1c485b323ba397a4fdcd2b1b2e01f40cd80c3018202ec02786d90dae1b6c1328029039e07642168de11cf608b4019845f0ee202c42d585b30e6a39bc42a8d7286072e9c39e81ab0336013c2328d5f13f6437c03e80b10e7221143e483031b42030486b8e21046208b46e450d78356030436b86db22793886232819b009e01f40588739108a1db439a88550f1206dc0d5821305f6388486b8db509f24702710c0c10dae1b6c7058e2104c243be13382d2a1af01f423286d917a2435c27c8e24a1bf1cf40d58d2b1aed27ee39e81ab1a5627ec6bb4d5f88ca2e9c695819b0186013c36c86d71abe25946bd90df225a35f48bf80b10be241f4216873922b2362c1c488451b121f248ee50df9a56066c06180c10176013c36b86db04ca46dc8d78029039e33ac6bc807b005e08b405887710e6a16ac2d988551b1635ce39091e89abf11945d3873d0356066c027807d01621ce439d884510721f2440589fb060636d4690c4f90a8d0c0e06180c1009e1b6436b86db080210b4014838904ca) (q (ReplayFast.packedGroup 6 0x100e03e804f01621ce442287c90722100c1d983dd1bfd100e1c8804f01621ce442287c91c5505d603e804f016209b417f86d70db60ae48d78e5504c209941338021039e05d467984031ccd33ce37486d90dca11b4737855488071cdc42b870d0e6a2154396807d009e374c6838033080505d603e804f01621cdc42b870d19e600cc8808df7072205d2880c04f0b6608b43b84cf38e6e215c386807d009e375c6798391005e05d2822c2b700fa067c02780b10e7221143e48e111bd6411470784c32291411602791448e3309b4822835f0d1a1a0436b86db1c3e39fc8b98e0522021c6420384c3065235d41808177164d440670f91731c0a0d7c4fd819f00fa013c0588739108a1f248808e730986398c6ba5101872244048ecc3dd1d1d440602783b29bd31ce4422876d0e6a21543908e1f22e638141af89fb05fe013c36b86db1bd20ae411681d1231e099410981430042009417d8301028235d2822c19f00fa0bfc36c84710aaa155c8229173059243f470791d9220238743e283df10aa1f7c23f8e14a3b70c0487651d9a2f6399c8dbc4531cd145ee22d84551ced411617f904522e945267318d58a20311c402786d71aca0e441dd83b30b560f7432582c51c31411636c84710aaa1ba434486810dca1b5c15f864b0b9a0174737c56f1ccb03840634e6381d6397e18091309cab0ae48db4e2f85fe4402715c5b30775100e651840302e936f601980669b530dec7234d2b809e38147398e2f1cca08c401a83d300cd328e017808a8be7055c0e144fb901e20ec31c44f38576195a17ed1031b6909b686586d90dae13cc136907d08d610a42168e6f085e0e2472f803507a60bf474144f5a2d21dea17ec07d009e034c22a82fd05460afc16482cb1c5638047288231033e0daa17ec45501a61b5c32585ab08f6411472a426d89e639ec27a84fb194605dc03e804f0d9e3a0c06984531a560a8c15f82c905960b147158e011ca2386c11881d5033e02c439b873910ae21143bc876d21ba092c870826d0be60bf2695c4f31cf63a0c22982ff0db634ac6de8e1b1b52067c1bd8e509b531b5c32585ab09e639ec22980d300fa013c7318e511b52388473790fd1c023a4415681d5228f08d43b84e2188a6013c1c88e209cc71b5c32585ab08a6034c03e804f055e02c439b873910ae21143a887790f921db48728e551cde43f470091471d2139560278e2187b20ed26dec6d709e63a0c069807d05fe013c36d917304c209947008267004207640638de105b208b471582a702e64372695c4f31cf63a0c6958e511b631b6c17f837a9b5339ec22980d300fa013c3e488450e7202c41528e2b220636f20bac175002934ae279846f1cde0f6422980d300fa013c0cf8d0b1c360abc058873510aa1f7c23d84311cbd342e02786d70db645cc1328e0103b20acc6958de089ef0f7c1e98e6289e7342c16582a3018a13e436c86d709e638847248e4b085a0e246d844f39a160b2415f82a3018a13cc27b84f9034205dc03e804f0db21b5c6d48e5520fa10a4216842f071245246fd8e271cd2396c11880d108c200d41e9836b86d602c28a4c1a100fa013c06984571b6202c472b873507ca442e42a87df08f5395602786cf194239dc7128df701a6115c0ea823101621dc439a87370e72215442b88450f121de43b682d30496084c30a857705f936a668582c5017a13e40d08da89a170bfc37486d90dca1b9c36b910b1caa342c27c82ff0db60dec724510b9a1613e4340868b08de11ac8a484d29a170bfc37486d90dca1b9c36b8d0b08d63956214842d00464762685ce55055e45ec27c81a102ee01f402786d7239639dc069845701621cdc39c8857108a1de43e4876d1a16192c2d591d51cce43f46fb830103aa086a685ce7708ae02fc6854e5589f2068403e86d90dae442c72a846b004610b28bdc05902ee0bfc37486d90dca1b9c36b8e55055e45ec235842923b3031c22780db0cb545ee27c81a100fa013c36b8e7701a6115c0588739108a1f243b6917b0c9616ac8ea8e6721fa37dc73e9147846a451a8eac45723a7013c1ec83b8a2f701f427c8e7701a60684027845701621ce442287c90e6e215c3bc80591a1702e42378e6707b245ec6858244a2ff00441d9517b809e073c00981d5076a476c6fb4d0b8dd21b9c1338d0b088a026a685c6e90dce1b6c2258d0b01122e5272ac4f9034201f488591391b5345bc6d48e54a2171b5c36d8e771c22115c8b982651aca073c0ec910aa2933924165917b1c7144e636d86d7058a099401486d908d610b2885c04f0dae399c73b8df71bae11bc0698457056608b432585ab0ee136a623084f900fa0bfc37486d90dce1b5c6b2846b085210b40148389089e36a406c8db1018e0b1470a4d65809e1b5c36d8e111cee45cc16280d31ac9437e16290d38b9a192a72ac4f905fe1ba436c86e70dae1b6c6da846b085210b40148389089e36a46d88e151c0f0b141324db180fa034c1ec910a9b531b5c36d82a30552031c13280db1c0d359613283d91bee07641598dd71a5702c4116803306d71ce48b48066860743f473442ff85fe06bc0d590d285ff478c1818d2b0186030436c86d706d60bfc6c5907d21fa45fa17fc36b1a560c0c8b9912d0336030c060804f05fe36c40d581ad035e36a489c80b10e6e1cec42b88390ea21de43e9880b2292) (ReplayFast.packedGroup 6 0x1940bc842f02860cec23c8de90aae16cc0e28da08ed311ac0cf80c507b2115403e804f0dae1b6c13680b1055e0acc6b28deb0722395413083b319ee099c3e784331a4a328a136c04f0e6e1ce442b88450ea21f241d9819f025201f4008839102f20cec6b2412985fe1b6c094826d01a2034c72590ff1c4d0bf686582cb1b6109b6094876905fa09b486582ff0db60b247148da884db09b48654e4f9c8e130c6b08e4f01d606740a490f684db09b43b491751ce30bfc737c481057e017467942fd85fa45d272dc2c91cb50bf636c826d05fe1da42aa812905fa39c48204e2386320dfa17ece6f05fe1b6413687690aaa38940948e2305fa3922711c04f0ed209b436c82ff0aaa155c1ec84551c45396e22a86d70c9616ac72d4e71a206392a737c3b10ed2355624090ca8e33118c1d8804f0e320e241c88e6322ba35541dc4e638db21b5c216471988c61c6272dc7c50771388e1c883b30f8b1f1442a8df38fbe11fa6abc3d9009e0e441d9476984da05d623890ca825309b417f81290192034406580d31c4e1c2419d817509ee1c948b08768970f0c042f88b268ed313dc1af853b0d1a1a0436b86db1cd239dc8ab8dbd1bf60174194830104c62c9c2f88e8889ef11b473441758252032c06980d11c4e1c2419d80c905fe017c34486810db60ec40ba872509023a242e88dfb0b6613dc1fb8b868e4b016c15d80c682eb09b423481748e13343c72a8e1489031a2434086d71aad05d609480d30196034413684031cee389c6878e55227a3852094c26d05fe1b6409484690aaa37cc0ba84811c4a45d2240c6d90dae09b4234842d20fa395c17f85550aae008c214842f1bea1c241318e231cd208c401a804f07ca019c39288450fc61202384c6d70db241f420090d508b239a20bacdf30db209b417f812908d215540ba86e50dce118c22a8e890e12389432d47098db21b5c234842d0712009c01182ff04c60abc03e82ff009e37ec7138e5b03aa08c401a83d300ce1c8442a87090ed2005487080e901d60bec6a58d6b0282054c71e4df38db209b417f812908d215542ab86d7085a0e24214842f20fa05d4157819f00fa013c05887350e72215442287df0f9237cc72b91611c570f9423c4e258db21b5c216802308521b9c15d80c701b641326f9c04f09ee0eca094c175067609b4094845122f637cc73384c31c4a38a473f84591ced38a616490fc9c4b35a41af868d0d021b6c6fb83291bff0c045954df384da04a48bd845108be114c2038df31d120b241814df386be1a343408e6909860ca48c542638d121a0436b82bf0c9633cc2e6412982ea0abc0cf826d00fa013c0588739108a1d1c1318df3227a399c2618d6901d604a40a48e789be7098c0ba82af00fa067c02780b10e7221143a3873510aa1f7c13685e91abe37fc3c48df31ab6399c2618d689bff1b6417f85550aae37fc8ba4d5f809e357c075812902923a3a6ffc2bb060643f423f83f11ce137ce36c826d05fe17a42aa855702ea0abc03e819f009e02c439c88450e8e1cdc42b87790e6a21543ef833b0a761e240ea824b080a356c82a8dbda2ae35aa6afce73098635d26adc19f00fa398a650c04f0dae192c2d591471d0d17a623684711ce5098e0ba82af00fa067c02780b10e7221143e4873710ae0cec136853b0d9e098c89e8ca11aaa17a41d94d5587ba39e22f4c77900fa004c1c9824b0a4217a481b4d2b8172031416d42638dca1b9c32d8175055e01f40cf804f01621cd442a87df04da0bfc36c8d550576098c73f84710aaa39dc2ab8d5e84c705d4157807d033e013c0588739108a1f2439b88570ef21d4413690e504c634aa6aac3b104da1a2434086d71aaa39fc2388d57857e434a6aac175055e01f40cf804f01621ce442287c90e6e215c3bc875104da43941318d2b057e47641d94d2b809e1b5c20183b307760f742d5864b1d1d100e2388e8884c7013c1314175833e09b403e81750802100c69591391aaa435422c91609aab118c22a8e889a5710048b784551c29100e36c84690dae10b41c48023005241f41af804f0db6100c8b9913904ca27ec15c80b10e6a1ce442a88450e421f2469587191c5637d238cc04f07660eec1e985b31be5100e36c82ff08d215542ab86d7085a0e24214842f080245bc706840307a61f1442a87df08f238520bac71902ea116422f8e7682eb1c6415b819f04da01f402780b10e7221143e4874702ea45cc7088d551c1e130c6ac80eb0252052470c4d55a2e60e44201c04f07660f7470c426387b20eca0bac719056e067c136904502ea100c136819f056e01f402780b10e7221143a382630f13013c6fa84c31aae03ac09481491bfd098e15b804f01621ce442287470e6a21543c4835f0dae1b6c71280bd1c56130c6ad82311aaa43bc1314d558e7221143b6873510aa1c840278029039e076410a82130b560c048648d55079a36f26adc04f221e38a46ad8149025938ae39c88450eda1cd442a87890e420adc17f804f0dae1b6c71182311c56099c1318025039e07641098dd305f60c048c78d6702860502715c2b705a5389617f86eb0dd21b6437286e70dae1b6c130826504ce00840ec82a11c4a11b42aa80c701b215ba712c73510aa1e2415b8e2304620b4a201c2b700fa067c02780b10e7221143b687c90762100c6fb915d1c4a08c410a80130775)))) (q (q (ReplayFast.packedGroup 6 0x5d417f82bb222909b627b90cb04da05d438cc2bb00b60bfc7148e651b6517a61ec82ff009e1b642aa85571cb513de13681750576016c17f84f71cca36aa27bc175057609b48b9805b05fe39941ec83b10252017c36c86db1b460cec1fc8b8284db05d41369103170909b6865817522e604a436c86db08e211bc239826d1c8e1cfc7074473833e0684728426d80fa013c13680b108e613dc1578e3289ef05d48b984731c1109b6239846b07b209b4719447388de11c40ba82bb00b61a043458643044e0c4c269417585fe1b6c87f8174880744d40584261855a43820bac1751c9605d409482ff0db21a3434086d704c211442018e6f08e639a483e84c30652370c744916506022d72239c4631d11100e22886d90dae100c8eb8e9308c6117c6e48e028807114436c86d7090241f4741845d1ced09860cf817500fa0bfc0278261080639bc4fd80b10e7221143e4874708e61c643c4826102ea100c0cf807d009e0bfc73789fb01621ce442287c90e8e11cc38c853b1ab636f2239c04f1abe47643b4440382521b64344868108da11c420184f71bf617442f44261833e01f4027817504c211cc4fd80b10e7620e44058e83033e04a42a3447385fe120415f805d1cf237ec70a82b303aa3282130c19f02ea04a403e804f0db21b5c36d80c508e627ec058873510aa1c843b18dfb17520cec70a8709235e0994130802f1bb6006c01281cf04ce08b48c781fb0286041408b8d4a8bd316cc63a4473833e05d403e804f08d611bc73b8dfb1cd20e4415980b10e7221143e483bb081f16c4743417588e605d4228845508b2114c73890d482eb103c239807d05fe013c36c81750aaa39c42ab89fb1c9e0f643e285e88e5b215c3e9440f88e60bfc207845108aa11642298e6f21a9103e0cf8473025201f417f804f0dd21b6437286d7081e155473789fb01621cdc39c8857108a1d443bc87d30f921d1c2f4872d1abe1e2402e907d0986356c824856f1b5241123e7c2b9018d1cb636c82ff1cde01f40cf804f01621ce442287c90bd21cdc42b87d30ef21d4439a88550fbe1c842aa85570dae37d47398e6d07de11e4217872d0852399a396c12900fa1f3c21991591a0e395470745e9809e0f643b4440f833e11cc03e804f08da11c423489fb01621ce442287c9081e37d46ab8df6881f01f40cf804f01621cdc42b87d30e6a2154396846908da031409486d70db6342c1ec85e91cce33dc207840b0be2001c6924d0b80fa067c02780b10e6e215c3e987790ea21cd442a872108e211b423481291a16399c67b87cf0815342e03e819f009e02c439c88450f921cdc42b87510252342c19d917f02f1342e03e819f009e02c439c88450f9237a482285b3235e1c3c710822d1bad11ce03e86d90dae11cc6858d651a3239446f88e470342017483e90cb05fe1b5c15f864b1cf216ac7298e0b07e20ab46f24d658db21b5c22b84531ae53466685847302520bfc36c86db1a3227ec701805d1aca2ea419d8deb1b4236a615c8e649acb01f40cf804f016235941f7807d033e013c058873b1072202c0948dd29acb1b6409486db1d161cfc36b86d920fa017439d883910161cdc42b87d3033e04a403e82ff1aca150c2ac8da91c313a2e39b88570ea21cd442a8721033e04a403e82ff009e001c008806500ce05e40a1822d0676473473fc0e10385380e36c86db175223b419d8e0f1b530ae473c4d1982520bfc36c86d70db6120415f864b00ba41f42d58e791b5234647018deb07e20cec1e28b829a33067c094807d05fe013c15980b10e6e215c3e98de507e239f420584331a32036c0634de5809e02c439a88550fbe11ec7248235045a39f46f28433096a3462724c04f01621cd442a872100ce00143b84da9833e01f402780071b52380c1f88deb1c920abc0584e798dae1b6c1308e5785b2031a724c2ff009e1cd442a87210fbe019423f81430aae36846d8c0e1038936a6009819f00fa013c15980b10ee21cdc11a822d10ae39f46f287510ef243948e84d0b88e6342c723846f2195359673d8e1b081639542198d149a1711cc02781291aca114403e819f13f602c46d4873b1072202c6d88d0b07de067c2288dd38a8e3a2a6d8c19f08a2151c7004d0b9b621b5c36c907d0e7620e4405873710ae1f4c09486db1a1637a419d83c11705342e0cf8451018a04a403e85471a1639ec8ac8e1a9b631cdc42b87510e6a2154390819f017204a403e82ff009e001c008806500ce05e40a1822d0676070c8e64da982521b6436d8df517520cec70791af1ba608b450f4d65833e1144062807d0dae1b6c235846f1cce37d415980b10e6a1cdc42a88570e5a1d443bc87d319ee102c00390e51a4b383c72a82611a0e099c0454cf78862395a3e7c19f00fa013c00390e500ce383c11691af1ba511ce03e804f076211541ec8473090227ec67b8e5103421f3a67bc3b108e612044fd83d908aa01f4027819f0f9f02c439c88450f921da61d883b307720e241c88e6322ba39fa239c4731ca237c40d090cb08aa04a403e804f08d639241c887691c4216c472947698f8e1f2442b88450fa61ce420580b108660ab467f8e551c1511ce22a83b100fa013c0cf876913f611cc0588739108a1f2439b88570ea21cd442a87df0e42067c05c83d908aa04a403e82ff009e1b6436b83b307720e2400380110856) (q (ReplayFast.packedGroup 6 0x86a042c68d0d020ca4207833b0e12037c04287430602098c8c5424589f2472c1808e00810b0cec36c86d70db622b45908b27080e098c2f8840901d638140ea8d5b025e1d2441c87110efa0054122802d010a099c04a8d1c8e87381439fc5f123151c2609486d70db632ec6568b8719bd1206136837902ea103c7058e111bd6356470f845f1ab604a465f86e90dce38540678cfb088a010c06f809684db05d409482bf04da1c24657426d857e05d439f848100ba11bc67982bf0e721a34340832902521b6436d8cbb195a331481f826c8e7f0afc0948cbf0e13015c06f84810d8f11bc06344818d021a2c17e84d286f3366c1bc4175a196016415f848101c2031c240812902ea417c65744778e1205020bac471090204a423b817520be336223bc12920be33320bac46f229611442408175081e44b427c86c710ae1cdc3e38807016211dc2a0855720a51c2600c917c88ef13e4237914b08a204a46688ccb072211dc2a046c789f211bc22880590fa61c240aa873f1c96391c1c8840b08661b1c67f473f89f21eaa384c4f902521b6436d873f198912066bb82bf02ea016409487690902130c3848cd90e73037c06347098e1213e46da47098dca1ba4261856b21ae0afc02c81290db21b6c5d180c701be33542ac8cd088ef11dc1d945e9825232ca0bac059081e44b40948cbf1c2237ac02985e91c3e117c6d1815502ea1c2405841759c22387c22f8deb00a61ce439d884510721f24405874302ea386a3a1ce111c3e117c6908d7c8e131c2470a471982a201c20bac4c31c1e0e440ba83ba8bd304a465f80df00b20afc6d18155018e384470a84531bd6014c0948cbf081e44b4238846f0bd202c4384c0cf19f61b1e02191708bd3384470783911afa386c27c8453225a1cdc42b87d3081610c4706440f881e0abc1568df0881f259470542fd88e21202094c2fd0251098e1318d74825304a48ba42ff80fe44c2094c1292195098e2f88d5882eb387c2d98dea825304a417f840f02520bfc6858175057e0bfc2f487190902098c02e8cf31ac9098e36b82bf02ea192c2d582631a4a04a417f804f0d1a1a04240805d19e639e44fd8303065208346bd8d99056608d45d345e98762120409482ff0e4a038416c91851aed05d609486810d1611c423786c702ea17a46c846c7825211c44fd846f08a202fc69282bf05fe013c36c86db170a362c03f82af041a062c0588d6701ca03bc39c8d45108a05143a381271a320c046fa4175825211c4237846b0d021a2c0ba8d8d0bd3083426941758bd245cc094847113f6114405f8d25057e0bfc02786d90db61b1c106818b004a039407782230b5638840ba87cb055e20e46ac8d350e92470a363c0810bd245cc1ec812908e227ec2288d25057e0b340278d7d055e1f1405884330e6a33ac42a87211b321d0c363823b00cd17a6094847113f611ac2288d25057e0bfc36c86db0bd237dc6508d8d056601fc68345e9825211c44fd8451057e0bfc36c86d70db617a40c5802504ca1c241578965856637aa384c39101020f64692804f221117a6094847113f611446928d7b056605d42d88d9884c704a417f8263081f438c6c2426382520bfc6858d25081e04a417f85e904c638a48718d8a84c71b5c36c8d25081e120483e805d0bd20afc32585ab0e120abc03f812905fe013c13180c713f6359407080b10e6a21543ef89651bee39f41f88de492cb34940948965080a11ec1f88dc08bd31b5c15f8d25081e192c2d58709055e01fc094804f0db20ec422a83d9090217a44fd80b117061cd439c8855108a1f7c3e491d508f6472473d4d2582520bfc0698d0ba1c63642207c12908e227ec237846b08a202fc38482af00fe0bfc02786d90db602c439c88450e8e103c68c8d0b1b2208340c58d6b01ca03bc8e18d4a9a3304a417f804f0db21b6c6c5820d0316359c01280e501de35140a2812705f64672685c12905fe013c36c86db17063634106818b1ad2039407791c31a8d103e384807f055e04a423889fb08a2013c058873710ae1c34237846b1a32342c6fd840f1ced346603f812912ca0bfc02786d90db6362c6fa8e670316075420480e501de00540188d449a1704a423889fb08d6114417f86d90db62e0c6c68df71a0f08340c58d6901ca397a384c12905fe1c248b990e31af933de88687208e131c2415f812905fe1b6436b8cf70902192c02e83b120fa16ac73c916f1c2a37ac70e808108a60acc1f88cf313f6379267bc709057e04a4235847108de33dc5c28ca113f60acc20747098196034c384440f8102114402780b10e7221143e48b83081e450a5c2c12905fe1b6436b86db1b162e147074cf782520bfc36c86d70db635ec5c28dea994304a417f86d90dae1b6c6c68e11170b45040c54b838252259420287c493f7068c0d38d6f041a365a3e2c08107b2013c3c4c0b122161cd238ace11235e375a0bac04f01021c54710412982ea03440698e271c5e04a40ba80d10196034c36c86db1c4e392c39f87088ed311c423790ce89ef0b2c1bd4303a38246fa136c33b06022c820bad17505fe05d415d826d08a213dc3b4830321951da627b845108b6118436c8e831cee38942aa44f788a21b6422a845908a6359486a85551c523894733426d84da05d427b91231c7913de136817522e604a436c86db1c961cfc70a426d84da) (ReplayFast.packedGroup 6 0x213440e47d790ba1f5a3ecc85d0fb11e0e42e87828eb721743ad47d1908a1fda3b3c8450ecd1cf642a873c8f7721543e847b98f761ee23d3c7bb0f4d1e663dd87988f0f1eec3c347618f761d8240bc819102d201640c88048fe320643f847dd90321f723afc8190ebd20a641f8830904f20fc41347db907e1f6a40fc83f103d19d64338674904b219c41547af90ce2092245c7af091520563d7883c90231ebc414480f8f5e20423fdc7af0ff51f9e3d787e69017203c41d48079072202a3fcc8390ff11c3642b870c8f7f215c3df476590ae1d92371c8650dc51fa643186e28faf216c37147d390c21b8a38bc85f0dc519d6420867489171fa424540158e2e0052389c71300291c4638880148e1b1c3400a47c98676067c157836c84c3014c13047c581d6014488e47ad81ae010c88b47ab80b646723c2c69f23111df602b917c8d9b1a84366477980b64092110c05b0441181e36b86068453016c114422580b60892111c05b0445089e02d822686a71b6c1a945138db2144a305c6d70c15145636c85148a2f1b6428b45118db214421e5c05d0795050602c814080f3015c03c45a18d4616822d4c6a30b51169635185a48b4f1a8c2d344bb8d4a12ea25bc6a5096d12ce35284b289731a9425c46098dae1822306c6d70c19181636b860480eb015c03a46c98d421b221acc6db06b10d5636d835486a31b6c1a8476d8d5e42b23b4c047208d1d4602d90188e930164021917c8e8f01640d5815702811d0e0d58059029e43ca39fc58700551cee3ca8737907e1e1238cc7070ac91a060d581c282ab01640d58155028119e6317829888ef01640d5815508ed17be0cf80530602469a2f4c74b05fa0dba1bcc555092a145a17ec80f0f590836159819f067643841b7876d108a1ea2094c7af0fad02c6023907e810b011438c40718252330a016c02d041a1a0434590e3036a1332016c08522e602c46c683790902362c02a845b05fa35dc6bf8d851b0604a465780dd22e635f4157912d00b6058413180711af20064016804304d2168c6758d891aa2033421a81a302e90bf6058808522e60de40948caf00b6037c6bb8679008601c40b08d8281630bf471982fd010a02c40948cc501ba016c0b08071008a010c8d58d3c8b47016c0d5831302810bf68ba80b1010a45cc02d86eb0d1a1a0437380e105fa17a42f785a30e6e0a7c021917d00e205841918e450e7e38e239bc0e10e6b0aec16d45ef8252333489e8cde8b47098c2f742fd81620384042805b0252168c666867900860bf403845a3810a1204058805b0bd2168c33c804322fa431233cc0e1057645cc37586e70cf2098c14f82da8cf3038415d805b0d1a1a0433c801b233a088c191918d0e2b06ac06346798902038402d83f500e917be02d868d0d02011c40a917d0645168e19d84810e2a04a466585ef072212040948ccb19a233741eb805506760abc07082bb22e644b433c86d90d121b9c36b86db05b612d41338cb70b46074c8d2877b108a1f241da85ab0c9611c481f89d10baa2e922f7c12919a2038437486d90dce1b6c653844b08662e3c81f81af08e21c922f4c085016245cc0948cbf0bd201140218d35031a33ea2f4c12922e632fc070805b00e2058470440b1a2ea02c48654543878a133a058cdab1b6a021415d86d70a8611c432585ab090245cc89685e901be1c5416d82670bde0abc39d80b11b7236cc6e080cf07220f5c67783b5096a1f1c6cf885703a61de48d240b186760abc1338715033e02c439a873710aa215c3ef87510ef209248d2800f000a074c0bc840502ea1d0c23d8db307ae37023a1cddb051e343a39dc48108e2014402a8d6703721c9238ac45b236d102605884090e75150e2a190ca8e1344141254543810a433c240c46f1c5111ce162864a881f015c0238074881320e44058542880708ac86e4303835606bc26642fd82c238e2136c73b01610216042917484c7011c828424581b20252042c6810d16021412291c71aee14ec0d584cc848b0914042868d0d02103c1948b7b025233140de8e3302c20cb2122d0cb010a066c06180c10d1a1a0436b864b0b5609146fb8e7d04da0ca46b4830104c61c5411789c884c70c0407582b300a60754131426d835636d2122c08501861b5c060864b08e602d405d81290dd21a3434086e70db61c241948409235e3954132844b00360c0c12281af04da0bf43b48cba84db0c0c0bb8480848b13e406080c30dae192c2d5807d033637841368d15048a36947008e831d2208bc02882b3019e100a204c68d0d021c24194808508e602d409486e90dce1d0c0d784090e8e0cec3a48cbb0086111404b47498182030c36b864b016a02ec0948749060232b40218769878a01d23a4c6e90dce11142404747835e368a204c6e90dce112c6d1833b081212023a1c68123321c2604284730356030c36b80c10c9602d405d85e902720f1403c44818db21b5c36d8b271642101458e4473810a030c6aa440f835636aa204cda105fb0c046a94085a19602143b486db0dae0ae413280211cf109b637386e908961b648e58d6b19d210cc6144175a2a2022a042c085219609b46c281a313f605d46a8426d833e06742398d6102eb130c17e4085a25a04a40ba826d06f212040428cc51c6636ac06f816103850216346868106521b6c19d80851bee37fc6b44263a3ce))) (q (ReplayFast.packedGroup 6 0x1a7c3c887d704f20be20f2c1e503ce1a52827c69503ce41da824c07f054a4652823c1d7044541162d983b8a083109c216903f8a6636f281bc23d1f993eb60a4812c8a8b15642a24fab9f5615647d6502f83660d340c1502581c206b4063502381c240660d780c69fd73fac1f28ff8a02b0ae4141900d83b209725d3c0dd174d402e81786c09d270efc0154e7d80b239f2748c5750b393a3e21984311dc93a0e19a86b1035a3a0a745ceed02923b4a306c60d0c421092741c1cb0e0a3a0a744c7051d0f1ac4741c32d0d9139f602e84ca9cf703647754cf799ee0ee2590c5f1164139e6026811c9cef170c1144e73902e1fa2738c0d308a6397a737c5f10c6d39b616180c69cd341f48218e678c42181a075c0e701d63b52732c7b30705397e02890f69cb7074c13791969caf160c35b86949cab024414e472f8e5e022a715c4671c55394e16183749ca3424c3da4e4f812e0a72725c2bd06fd391e2b985989c8b177435f4e3d8a6a12ca090c0ef0305046e0908019023538e624790c09c670b0c1be4e2f8c3a1c02715c395079538a63b081969c4f1fdc4174e258c4a196a70fc7030e01387616f8e1b8f320bca70cc7f10fd138462988e109b1718446c54e158a520ea421e4e11891e12e2707c6150bf3216441285f89c1b04ec705c6b909a5382635c83229c0b123425b4e0381c215940d7905c9c031c1c2b74dff8fa620a42fd4dfb8d1e16826fbc53509751e0641287809beb10746ab4df18d7204ec1914deb84aa0d5a6f4c57b0c093796299841d0a2137863af87e89bb71ae409d84cc9baf1bf437986509ba720046e4c7ed0959370e42584ad0cca428a6e0c57f0afa00aa6dec4950a2536e616b8e569b6b0d6c3804db38a4214026bec51d1af936ae8d183829b53043c0cb4da590521f4a6d1c3431b43458c3ac4d9f84aa181a6cdc6e30cc2428a6ccc85905c2458c1a14d9784aa0d426c8c2e1068536360ec825e9b17020403f8d7e9b13464c8514d839b061d726c2c52700fa01ec0ca4d839096428a6bfc5750bf535f624285009af70b0c1a691869af3014c3e6914d21ce453c00582149aef03640634d758032080a6b9c5330a2d35be82684289ad70ed467bccf700cd20fe028883f20e604ba6b4c6a30411359e01a80d1047a0fac0334d658b0218126b0c0cd086a00ec0ba4d5f806a0f4c1da8cf700c9356e021809682ab03d40aa4d598aa21254288456d836203d40c1450b8a1640822b3c56d0de2159a366c6cd0391082e34a9065005615f41054d57892a14bc2a485109aab03bc6a9c1a903053546067803b0872022a590c269164117ce07085f290af0ab40ea833b0602215a326c64d0e011cfe2c4873e8b7f16fc22b8461201516fe80a8455201916e62dc85bf0d29352e2c586949a8f08b41304d458182070a1cbc399072e1a52384c07f055e0cec3844d3d87be16c40348d35a1d208522f7c3010bde43c41094d25891a12ca690d0ad066d1e7e3cf824a90af215c1254d1d83a2463c87482129a330c441be4d15a0ce0bda687c059036e031a685c3ef00ca1cac3f3847e8be706ac2f94d078372050267fc6210c1533ee06f8cae998b18746624cf38c7e1822677c57b0b4132be0228cae99d7146c38b4ce982b202c266fc2bf05b51c5602c871499bb0df41739076999706ec665486183a6091c43081fc99b312348604cd587160eca668c63f018d333615385af0c69332e165905a998b15ec3054cc38c3a182a65fc539097132ee390912b170d0a56838871085270a541498700996f0bec1be4cb38dfa1bcc32d4caf82be445a656c77b033a03ac193433d867a40d2653d0650415328e8b4806690cf03441f78866994319d43c74ba7808e445a42bc8570ef52e961c583b49747188c14c4b8f81da05025c3c19d01d6459a14dc2cb0d8d0a5e14d86fd052d2e163108700970741a42ce4b7b86720dd2593c62305392c8615281d322be091a58ec6e313f71ee41c149d183421cf24b2c063115b43ac3e2486788b211ea432c2cb06f9218e390912b22cd07ee0fd88618ece1dea42fc0dd10bb056c022911690b71dbc838812e90af45b413048558d720ca2193d137025d0c7e18f8687064d2136075812e8ee3119431c417580f605d2244c0530ee1121e24384888e170154385420d80a60832422c07f234921060698e2a8a8f11942a3483f88ba450a365c6a10d9520f6026907890771b6c842483980f6328a418c04d040520ae026904e80cf013c0334063809e018a034c04f00d10196027806480d7013c03545f98da217e22fdc6d10bf517de36885f68beb1b442fa44fd8da613f22cdc69b0b35167634d859c8427014c109408b80f6022a123c07f048d05e603e8178876f01541db43b580aa0ed2206c08108190ece02a83b2877701541dd43b980aa0ee210bc053042d086e029821a842b014c10a421980a60862097c051025d04ae028812a825b0144096412780a2049a205c08108150bde34f82f685eb1a7c17a42f98d3e0be2258c69d096112be34e84ae895b1a7425642f38d3e0bca125c07f0495104604084108d831a6436045018da6140227fc6d309fd2076369902286871b541a143418daa0d02362c6990d8912ae34e84aa849301fc124459f8d36167a2cbc69b0b2d166634d859890331a84830408580b202122d1c1570b451e76426879c8fef) (q (ReplayFast.packedGroup 6 0x2ac2439c28710e6195255ec6d50da22af2439c287051621cc751c1a9039121ce162865b0dda192c93b8ea310e517e636885f8a50306c4269527f865e38fa93ec4d509ae2b6293dc6d1163149e62538f2ea4ef00ac35a81e4a2b314ac8ac51358a5644d28c5c0d3231510fe296843e9a7b08d469e4709833e1c22088c03f022148662e99218a1ab1bd486a400781a6001a93ac4951bb5151622b8544907f069441f45ef856617ba939c0e1039148f6308923ca447188c91151fd807247f28dfc2bb237d461e0d09186a2a31a948a8504588c64112812c2bd204949c6383865aa4df189c32d4845855e21122a3c1a70a8d102e229840aa45f06d49175215836a4852905cdf7241544f6311913c9d2318447484e23836e388a73bc2c91ced49b60dd88649073032c41c503b8d3240ea6f4c61f1bd145d602191748a1706d4285526ba4ba0264934c01b003a499e12f80c5084d49962d9870aa4c719bc28052618a261a4c83b525f80fa01fc6c8525d816e02e412f8029084d496e23882c5018d49663438350a4af07dc13f525582020be2929c1d7044149462a485648e8744e43a1524f891e38f2926c2bb044d04462538110a497009400c82089ad7075c11242179ad6085a924c6910b99491e2bd861f0b4d18363068606a48b034438552438d260c92385cd6b0e1549060dd85548cb3075432c523f809a047a91ec3a91d213c5678a8f88a47714d425c523981c2159a91bc6b70af2171a91ad077050620ea56acad5021e2fd2919d0f10259356e06b8d5a823301140768151023104860da8120a173148485c52318b0a00aa205c38d0862102a847c1df211d48be234850d0aa948b6310858708361812915c62905b548a600e8116a44f1ad42e35225836e0df2911c2550531488679e8e9701623cd290fc3e1087200ec0678455071646643e3914d0f7e1f8c1d584d908f148768a683b2a437185c2cb52198d5215cc8ae86c0a06b0b7c81a518d8b6646323b3c7310ece07f2255c51d090a12aa90bc1011bed48562868184a42719dc26952118406169a907c2fb1af5483643e810f10e5482e02c805d099602fc05d8e110aa9482634286930651481e0739166a40b06948b34d698a66112a010c05d002e00846b48dd0a4071a3c25c520180ba016c35a85cca3ff1ad426951fd84e6022a8fdc541101e1d3223ec3050fce11f28fcc05d00b21a3c34184d2a3ef1e6417c51f58d0e134a8f9c53b1cf9454e36090b7a16e0bd2765c0d104620a9c39e8e5f0e42000c0314ec19d823b2c1ec83d307ba4012807c1d509113b2e760805d201d3b2615691529a3b08b468e4ec180ba015c8f98ecb1d920f8476051f380ae47cc76683cf1d8947ce02b83d507a23b0a8f8c48d1c7947be82d90eea1cb14748725101a2024642809c66705e94046424879121dd403e80783ef07e2404a807d00f07e640428f6c7cb229a41c48a7800922cd47ae2ba86110b3147a62bc85a6a3cf1a3c34184cea3cb1ad47ca45cf8f220be22e5c5cf0d06172a8f1c3d31fd147862468cbea3bf107430250f9833a43e28eec84923b31e441794eb79fca3ada6b5c013000a35aa8ebc6250b4147562cc86690e2d3f961ec83e51fc9357e1c58d5ea3a3017402c84ce9943328417951cda1ee0bca7c8c0bf0176017402c8f910aa9472e35890aca2c31ac47cac05d00b212342674f91892a133a754c0591d4a015c7534ea59e4e05147b7485b90b6086a751c05b00ae3a8c7ca8ea89d47016c02b8f911d4a08bc7514f91846a08f47c8486da2c221b28e4d0d72321471e118822d1f65470e31685a8a38315e42e650d58df243528dfd117236f006c11040078e4e1f2c1ec83b3000e01928d7c6010c06171a8d5c6b9072d46a615384888e171c2c10a51a784ca097c8d2c2e7233b0d6c1a9519987160f441d9518f83a2463615a8214a31711e4651cca30fc53e5e23783ca9f2b3e5c1188f949c470b1c71151898e3a08828c3c4f902f10dbe0d382b706dd21360ce884ca30b125c1ce8694a2ff14348214659855a086a32ac6550dde19628bec1a3025d45ee29984151ab145d606b8074a2e736ac36251719aee35ba8b7c46b0bfa0e7421351658fa620a42fa48039052200a4b0d165020a043c4b051659266041c577486d90de043c4365161820e041444d515f80b6031a8aec8491036165a3fec7fd032945660449134a2af1aa435f5151891a452e35c8694a29315d42cb51478d721332871c6650cce438a8a2c1ad1cd9450e2bc85a0a2831f74410513d8af6093c303443f8c3602243e987db087d44e635c84c8a26b066485084aea25b18640f982d1050143ae34f90eaa24715e488ec3c50b9934d669a8066a22b1a6427085271b11443e35685772069442e16682809ce739cc2ae510583ee0bda881c2f522031e6442990a2a1fb166487bc81f0f2943ce16f810505e943be16f82f48a871ad42a14e299c521b8a875d0670f0943a62ba85989b87148c34c84d70fd21c5c3f88dc2a1cb121425650e3895a438617a90d78f321fca86acd69053d434e3e9881f0b2d433e41485f6a19715e434a4da59b4a17da864c6d50fad3c567a8818d1e29416e3cc905aa18b0b848525085892a145a83cc02f00ca46a441c43098d560b941b083089b93372438b50619c3212aa82dc8530d81415616081df0445414e15d904684f3) (ReplayFast.packedGroup 6 0x740c280c308594b1e34c869b161d4b166aa8568a5131b4434e87171bfe424c2b89288817f040417a4023804602fa961c2cd070d46c68d890a2a583132434792269aff18446bf52bf8d3e23ec64b52638bba28e246bc3371b9502fe05f842c8cbf0e74216417d82fa235c931865ea57b1ad426452bb8d6a1742956c6d5218b1a7c86252638d3e090420092a1255a23ec62d92a1255a1004120869f11f631cc20082410d3e23ec9318bb2a55b4ab463152b98a6e1c62956cc79048210045db926382ee35f43d28d90957b1fc4410480388d60b14956465f91ae05f49508abc8cbb498c32e865f0bf6200c280526390b237fc84f9262a543079c13280c5085a4a2e1ce85a083cf079c9504abd848210049458abca56f11ac32852ad84ca00a421652ab89ae3622952d0a31b3321243c887eb1b314a2633882f703d6169a6c1d1dd0d892d6e26b8d8303252cbe5ad8485165d4a1e3c990eea027417c26550118fae1c5c424909320261b0263bc16f03252d6e0878c7716b6135c808518588d6461421651f9821e066270cce19095d468e11085caa3271ac426450df86e60c8a357c6af0b8d427688b83f69f5315dc6ff48d791ae11ac7968f338de21942798c5cf10913cbe24c86949a331ac436484cb09921a4c8108d1923393cb62358e450ca93ca61be8af3893204f47054a25893203fa46bc17d04821004217842d0046009c00e839d023e2894579828705b20a0c6dc8d6f0b4e391437886f71e663ca434f88d706e645141978f2d11f6464c62d4f2da53e318a795c6310ca1235e0cd842d004e007408f839b00460944126907d0482100413391a704423cac57e869f11f6235c62d4f2b84a209348d38221033610b41cd802320fa099c57e88d718c53ca62008c889e4743bc728838691af043c7948f211e563b5c7988f2f1e5a3c8c02080cf08ae015446b4f33885a0e6c1ce86db20fa3ccc1a586950d5e11cc3284f3384a209348ce91a70d0e088486f86509c8b0a1c2274af382fa10b41ce85a104a205f4216801d04122bca57ec24d1c8a031a579c40102fa41f421680230736009c00e811f144a0d6c57982a1049a024457e80c69caf0d6c36d87070ad61c048a292a495fb0d6c150809115fa39168a281ab23ea467257ec24118ce06f41b9832f19121a7c8c98afd18c5322694b82412511319e0db919d0d0e1322579c7030cb528960be842d004e0e741cd86db048210040b7834f030a06a49558287050635bc2d3928f10032bcc34f85a70482113c37886f70d2a28944008afd91f6316a400ca250d4e1a7c013801d023e090447d8afd18ce35f40878801212643bc35c8b5e944b1a9c1668027003a047c5128c611796315c50885dd160b0e1c8d186c0944b1a9c32884731cae0cbc0878afd18fe322451285dd1e992bf67d4810f23f2064c7908f330b264ab2579c027003a047c1ce839b08024a5c22786f70d2a1a9c9438af315fa2c144d88b0d162e35f47d4909d1c894a3e216839d07361a8494752ab82fa10b41ce825106b64aac15085a125653fae7f58ebaa56b113c378865aa5674ac42164e1f8d42387a361c1070d854ac600e8208a55705f42168027030a06c41a7839d07360d6c36d907d08824aaa957c69f11f6316c6d492ad8eba1d64425909f1afa319c6388fa9214515ae383856aa557484c37686950caa1ad423952a98cee1c02953c24124261c0c94b9288a427484c38052a58cfe4672853cd91214e1e12951cdb9054105f6299817d1b794a860ec85a6965f135c08784ad0fe61ee43cc838321de2cba808d011203d4a7e64e929d99162dcc26b90b785be043c85b901ea53736ac80f52998402169a0bec17d09a71c1c2694f17a1260bd2269c533082a134c78b52978d321a7457a4f179e2e15ac0d48183004a007c13287cf113521ce0d480c689a7143c29984150db20d6c38084d310e64a56048844ea5271b4434f88fb0e2e37fc62590930ce2043c17a4dff8da237fa948c4d509ae303a947c6b10d294a3608782f8a5171a74944cb19250f23ec5885285821e12c486b82f8a5072bbc57992798d3623ea8fcc10f032642842585193821e3c9a78bc0b7016a099401281829b471c04142865a91e703bc08f48ef8572196a46bc2b302e905f60be88a18a66113a269c67709a505f60b7841508320904041828b012602440be88a110e62c246298da90eb2458c6c88bac914323cc45088d70da238a43088f1711dd226e162865690e709340bf80c682fb0a2c041817d113616a40b7824108022af434f91930da221cc6d18b98a3272e746d1c2e11b460652792c2c3205e06cc00f80c6957b2bbc5798abd0d3621ca44dc24108020604128802b11c2226c34f88fb11b63c5e8fc85a691f71b44439c61111f505f614585a902f9100e8fc802a82fb0a1c145808302de21cc20180ef02fa07247d4810f1b521d7484987ed1b3312b4484c67305e9100e08f840291fb1b546cc48fb8aea37fa201d02f04ce23ec0c1856d0176066c0d4802b03be043c7978f311e2e3c947918f211e52115c02882a901aa100a47dc16f049a05fc06381c911fa23ec8c9890891f7184447d810f1e42165479551938da238a634e810f1c51134e02c805d09a53eae8c986c490e70a1c28786d910e600940c08265058a19527d4cfa90ab23eac2538f309f5349e47d452778d56))))) (q (q (q (ReplayFast.packedGroup 6 0x4a9447d8b030a5e36f41a485d0a54b1a7495245d191f621946448b03161618c42b8870725521742933c025004e499a72acfa924f61a7472a92a594962c34572861b075202243f487dd087941b6934906d005248461ce9210a0db109c0f3906c9cab3ea434e8e549f53135c7d445f98bf2149c95285f90a321c6462952a58a5617e292cc52b1837149c2968c1aa43b012c04b51578a56455a90cc52d1841455e2968c249043208441187990fe2241417b4f29859a0a6272bc4d71df938362e9915698cf184c3088ae08bf30d6c05485f91cae368c706835b2272319c264837d24b1395e05b80c505ae109c14e801d012d3836349850f06ad2f7e3b087b906b60d5c1a8816f06be06541c28083059a0a725adc75f0326041c706892e920b19cc25748e18c26184461548df8c26184461a45f99cae1a8c05489050bf223846da850718c609448a18905049a09046d188df004e0bbc213919d01863ca2470c0a904a2395c48285f904821bc4909914311be238494748df88022d6c34f8401184a3c0446f928e96b74a5c56e8f0115e12416381865b0506169c8b786508bf3395c3518251015217e458c8b5b120a36d42828bdf021e368c32d82cd1e4644e45b84905920a1bc4909928e96b7395c2fc8b190d4648745ad865b059a2f84645810f09ae438c90c5295821e438c96c4b5b9cae17e45ad8b18a51f16842d4839d040200aa5adc6f10d4648748a18dbd02de043c6458c990d522d6a2fcce570d46487405485f9252a4a3c200824125494a3e94782cd050647a461f8c390d5230c490c8bc6a52b09042009295254b184c950c10f25114a5637891430d46487494a8c3ea53f4a040c9529598721aa40878c3116b64a060b78dbc8bf310040548da3048209341288e570bf24a02947d1a32516109a940c0a915d14876383852f1b69486626b91b0a34711ac32b45f98c261a7478085f9243a486431891a2a43b184c34e8f010bf218c491b9219a5ae2c4a909c49d0302144a8fac083054147762e986c0a07f0ea490c466b8f2e1e643f886e30cd612ba585cae1161a3c045854e57848202a46d184011cae125481f91dd24f2318a8eec69f183a315c78092bd18a940fe24a8e57049a09040548da3080240fc93c84c9099644e434386770d6248948ce85071b6a1c1c94f5171921212ba8b2cc3b09ae30b281fc4951cae093412080a91b46100481f84c9099644e434386770d621ad4912919d0a0e36d4383916522e2324c26b8c7ea2e31a7c3688f010c26043c6478dc318f9459661a84d7185540fe8c98b2fa07e2cbc7d48c92965f1a7c36886131bfe1fa433787f1165d40fe61a8fa9821e3bf2796c69f1b113c063098fa89dfb438c9524efb8cee132272bc40101520904941869d1b462c6472ac865191223ec31885710aee489c5854e4586961a52432c8650bf1382e1cd84269b470e542338426991321946ff4b2f821e12b2432c61324f22b820becb0f24f22c5a054c0a902fa41f41ad8c891b4602a41ad8b2f20ee0b9c432837d05ae19526d1c0a906b605f483e835106aa1a4c1778c67030933760c28cdc9913030c216839b18cf32246334da185ce0dcc1a84c89836606dc8fa907698cf0d441aa868725012cbe1ad80a902fa41f40c2802705de10b41a880c51e512bf61ab88c786a206cc0c2417d815214cc1ad926102fe143c0be805900ba02f446383511c160df2463c35b0a66498402e80590a1e47d20bec0a9082a14cc1ad926102fe060420c8db902fa231c14c81db06a20b2c32a49078da215d430888f5a0d21662471c2df23b923661658656918f36e4015886b81260a72269c6d10aea18448b2417d9b72395406340a9815205f495084d282fb134c29986d902fa02a443586a30e0e368a435c8ab10d6236445d925f1b423612435c07d00f636a43ac916310d3497c46344d382fa1004120890b09a621a434f88fb11b921a634e88fb11fd134e93c88a2815321a405484d3004614dc7968e57012235ba434c0a909a6008c29b824d0ad63cb40d4917089a7134c81f48018af2100e35a86948153200437892b71002110420180a9085a0e742d382832569200605484031e5a10b41ce92ce81532004201907d02fa02a494a88688153027c00680a900fa01ec21784411dfa3c0477d83cf08f648743f148699002100c011835b049a1b6c0be807d00f609042008f2d1c3e391421680c7004e00741cd839d023e196c376886906be0d2c0d683730d2a322435392af11ea238c597890690d310b4011824d018e0e6c83e886918ce06f2434c42d0736008c83e8afc9003100c434840310d61bc44008027256e10b2400c86b0882100c96692c9069e008c12886db02fa01f40c2802b0186484c141928f073a0e6c220824108022002909c0c304a20d6c95982a090d7100c96488f3259a0d3c011907d06b6093436d817d00fa01ec12084011e5a387c21680c707360e740d892a724261bb434a86a7255e242a434c0b52595100e1288419207e060443488a10516024c20185a690d340fc0c08533083209440be8241080221a4969802a90d321a493c886a9b6b1b6c6da47438e86132a96ed19105ea0b7c59252db8bc2175c51552d99e62428a96bc6991bfe15c42d052d58a724b4e049844ea5a3030c1be52cf8b4e0a2c22752cd83520724965c1850172009c21652c98032) (ReplayFast.packedGroup 6 0x12a417c47818d3a2ac458486ab0a464aaa1c2c5750c22113c328865b010618c416685f50f020a020fdc0870bf20e140fd897314aa2f8454c810f16e649bc1668f2295331c0c64e4a55821e14ac34e8a5517ae2c345334a558a66043c295869d14aa2a64586c1f70c32327410282f90f321b8c6e68d2f0656046a54cc10f0a5626640fa82f90f2e1d7c94f4a55953228b40f891811ca20be24b9c53312e61c6494e4973821e14ac2998fa91dfa137c38c927512e525be041819883f71b442fc8087070a043c295869d03f625bc52a86110e2e424c6bf8a65821e43bc52d4a5592de1b44087852b0d3a2a7430a8717212643bc5b6496f8a561a74200896f11f6134c12086310ca21b4434e852b0c221b8c3b0810f0a6631da4b7c6d1021e14ac34e896f14ca185438b909313be07c417c496f85ce1004858826f8da21a7429586150dc61d8438b9093021e0be417a86711bfe090413782691b5240f40b7835f06b107ee2fc8087070a14ac34e840114aa25bc0fd85330aca2c324b7c5f9070a1b44087852b0d3a25bc563c6110e2e424c42587ed05f20bd43398667095e164c360496f880217e4043838514aa14cc2b2896e94ab1b44087852b0d3a1c1c5638b0d0c221c5c84990ef1afe3ea452a4b0d8da2043c295869d1dfa135c5af8a9121de18548334ac78e0e1b44087852b0d3a25bc30888fb0dc609043b08efa936318546e1496f821e14ac7d48efd09be49d44b74385a4f60e145258b0d0c3214ac34e86e30f722b1c8c089b0870b49ec1c28e5522ca4776295869d232710040fd516588022b148b28b10a283136c80f4e55a4f61c1c381852b0d3a2c44308871710962c6c58484d7203e2ac21c2d27b0a5610041c291411caa2b128a0c40122824596308852b0d3a134c37186310f724b0c32951418a561a7452486150dc61ee48c089ac870b49ec565852b0d3a1004588861111f61b8c12087b90ec245940b786f305ce09041a8835f0a56293c0ca826b07093cae21e91410b391f6e04487da84fb1aa48ee4087a2ae021a0bec39b2325021e0438c63010e05f42fc8f2b18ce109c3688af7184a2a2c30980890d3e1b8c3b08b5b04fa4592795c0870bf2100491b8f2b0d3e4842795caef15ea1a6c26987031e5548de34c8af724231b441a486e30f0e30945458c5b011207dc269908f850218c472dc2cd0ca9322616f82f28a1f0ea4309869d0fd21c5c47d87dd0fee10f4137923c810f05f42fc80870a1e3224633842708d620d4714cc9d16b63ea43838c8a991317e40be80871912143a3edc69d03ee0ea4335843d05ee1f6c33687d2991317445518c3d021e1a7464a81f7075219ac17c4b17a3ee1b8a287c69d1b46100493d8ae51496186c95286e30fd21f5c63387871092109c23588350a1e2c5a043c17d0bf2021c72d8c67084e11ac41a86d1191230fc3098e291549322623586d1211e18546448e29811238a40b7865122cb1bc43799260a21747a42e58655246e467a644cb5b0e0e3222847cb5b0e0e41b67d48a949cb7021c0be85f91cb5321605c8c84a07f120c0b785129cb7396c34e86d106921b8c3b0810f1c3a382e34e86d106921b8c3cc8e0a9cb71a7436883490dc61d840878e5b1df71bc463b4e5b88022a7472ac69d03f5387604481989c1f3ea46414e0b986e35fe0fb82f899133ea46184c778de631dc93043498c220d22043c69d02fa17e40438c67084e32242358c1b0da23ccc05c86e316b632143b086f315ce2934930808904f93226633842708d6306c368869d1b46293c37187e90fae1e1c424850f9e662d6c379850e98cf00a400e921096b7031405c883a8a1f1a8c36d92610e0205bc287870716b602242d085a922de07ac885865496b72b7c26b901f16b62a9a60dc6150c26290a043c401010e1bc434e8b1103f73cac2694087810e17e436d8c670da210040fd8b0b98ce1b4434e87e909a61f743188ae9075210f40448a4d106b1c0c32841fb8d3a2c3c5708a491c3e02243718761032a05bc6eb851308d6382a043c3390802319c5888ae90d3a23ec1d485750da21a743f4871709a61f743fb82b1087a48f490d8089010e074c72d85dd03f509f60b7819482fb17e4200824124ce41b40be8b0b0dc214b460d921914f22b7460e8d7f03ee20d43c3827d059a49c2585c52b02fb05f42fc926720da3224631869f211e09046d184011615322620085f90482499c836817d25052c2e3689279183a2a1c7808e0f18aa18c42e54a819c3a1b8a432c2cd0cb51abe4328c8911f618c42b88b0b0d5e2c3a2e8c5d10c32185c54045d19532186c61943498c2a184c53e417d8bf20d2472a926720da09046d1840102fa174464e4e55a4ba1c0c6428427005223be477825e990b1c0c062883b85b6468a2e8c40104821a7447d86d1021e174441d86131e021b8c3b0876d0332022454b483b91f630da2e8c6d111be2a6c61a86e301121d840cc417d8d3a49ec0be92a511f621946448b0b0c6215c43574505a05a09fa1a4c4010bf2368c120926720da395435d9269023e49ac2e8810f1dfa0d2437f852f0a0a141c9498a9322ca132463f81f701121a1c41d8ed8869309046d186db080236f428783491df6132433b86b50e021c1c6168c7f190a2a4c30c903e9df74a4c3838efb0e014a4e47092928ba310046d182411caa1a7484786db24f6)) (q (ReplayFast.packedGroup 6 0x4a2c21547818046021c3c08bc90a4234643838087207e37fc41286270d3e464a412c7070852031405c846b0ca248ac32a4781a07e37fc0438d190e0e008c3c08707080210a423588250a32159268cc023207e021c6ff8c651892100483e8d190a421a7c26986310d6a4b02833cd8909c20fd45fe500b8c22402c8a44dff8046316a412c6110d3e1b4442c88250ca2375c6ff862920c307dc5454d198d3e312462f86110da21aa42e986c110921f5c28d8c5291f7346447d503f80462bda80fc6190fad23ee31288faa0370e6c2644f01a0d24522011c08700461bf431486271e01370e0878dc29e0310a406280c30856009c014825f0a1d38a63cc817c9c33319c216846b1069383e28c80a89a331a8c383835b1b6a14dc214842b018a030c8d18027073a143c14185a696b714742948c289617184c3088c3695e7176450b4ac78c2a1fa20bec66705e5008e043817d00462b1c633842d08d620d42958e2916312b1e0be852b010e008c58c810f158d15ae642856b08512b1e34e8c79192a2a8c36981f70c322c5a011c52b010e008c054842b0052009c94780870a5602a40be852b0d3a31e464a8b19187a1b4c242810f0c2e0ea470c48fb98ce2d6c216456b8a6e2c2c2b5420b89ae2d7a0bec52b11f602a4105808720fa1004563817d18ce10b406280c3190a2d6c379810f0da214ac34e8aa50c2a4a2438b82412126143c8778af316e92c2e642842d161635ba0becac70a5623ec054820b010e41f42008d1923ba41f464b8c8502fa10b268cc10f0da214ac34e86f30e062a9495f861504821c5c84990ef16ea2bcc7804ac78a5623ec054820b021e021c563901b08d610b46338d191c1d406e043852b0416043c47d80a9158e100480d8c67085a031405c80c316b61bc437987070a56407c30a92a10482143c00c8095089d407e295906c958f1b4434e8ac6a03734643284f0185ce41dc6d081849c1f1e045974d198e0e2cbe2958e0e91f7021c214842b018a00a401388fb04be030c05c80c50a1e20ee379883a91f7021c215839d004e10a406180c5041614ac83e840106b6143c12088fb165e468c14185a71a324afa597c52b08021c0c59792a10c2630fa597c52b257d23ee214846b0856009c06180c506b6143c1ce88fb13631c1c32848fb8802168435d852b048249e459784d725251abe0838938841714ac043820b0d5e02a4295869d080223ec58884d30c6226c43284b0b803a09124d8c703163523ee633842d190a2c6a357c4290856009c06180c50a561a7420086af0b1a26c4120850f06b62c2a357c429085623ec3578ae891f7319c6428b0e8d5f10ac013842908d6030c062907d08020d6c28782410d5e3c0441a914316251e0629b856484171b44295869d010e1004105861111f6134c42c82410c62427c3c04e0b8d0e1a442e34781960235f4328816f0de61c1c83b82e70f0126c629592788a1f0614287420b8da214ac0438e0b01523c8c5888c67085a2d6c38386f10d7641f436d89b10f022bcc1054f238c2a293a705c42b073a16845884cdd8c262ba2287ccdd06a9021e287808718c534be31886548fb707c450640878fb6143c04386d10d3e189c312860f0802316c69781f7184a14b404487d309a61cdc8474d2f8c522a2a3edc50f15ed1ebe06f91be8a1f021c200850f0c4e1894314860f192a1ebc5518c3d021e14ac3ed47af8a5649ec9524719a1c212c2287c7af0a1e1c64043860f0112043c29486d10d3a1fa43af81988f5f143c38c80870c4e1894314810f0a56382a38cc0870a1e1c643d786290c1e14a4368869d0fa6207c91e8b0d83ea26723d7c6270c522a1238cc6250c522a72287c50f010e18a4527450f8802021c31386250da22ba458885290a1d17ee3d788468bf315cc354918284df0b7c356867483f7184430a8a48810f021c2998719010e07ec20a8b0c83f707ec1378bcc870b185488a426f810e14cc1c281fb0bf2484c13784010bf634ba6ffc69f0dc61ee43cc82f30ce20b746ff85f5048218c41a886551df70d7c85a4e558a4e31322fdc69f18c62a2c6298c6517fa1b4430a852709c21b8c3e98717222a1ee43cc88291096198c1c385fb04d2406a697c1fb15ed0e1604385330e3207ec04385330bf210041c24c77a1ee0be21c2caf718c62a2c62d8c530d3e07dc293890718ee3194381838498ef177450a4bd7a366196a586c7030eda20d4535d1bd0cb526c65848b1b0a4631da137c5330db6082a0fdc0870a661c644d881fb23962f8a0fdca6b0db617e404385331362484c0fd820b0802043c295869d161a322c54a86d10c2a1b8c3cc90ef16ce0b9c1374b0d961a2f5c26a91cb18312f5e0878bd7239632725ebc52b0d3a1b4430a86e30fd21d843f88193207e12b2586d1cb154929ae36d80870a6626c40fd841516361c0c70f8dd70cb60afc32591e921ea113a4d8c5f9161a043c5eb8be114d62f5436889b098ef49ec34e8a4f16122c6456d861509ae1c5c42590bb22862c52105c44f0b4244a434883f900ba082a5ebc52b03f617e42008b0d1f52322c54a826f0d221682586cb0d163207ec0438533242617e430a927b0a661b6c3c088a905ce082a586c5f9149d2a6635c90ca84171a8c22785a10b521a3c341804b041529560708d4505b525ce34e906091c7238c80f44a9a146212440d87911d22) (q (ReplayFast.packedGroup 6 0x27b2991d30d19bd35d60128d74a643135c4a045bf88ba16fa731ce6300594c7e1cd8424966b11bc265497592ea138459a47938f260bca94bc69f252d4c7609d90bd1c124c6e1638222a6330b2c325531788da0f2a987c329065d37a65dc836116e92cee2bd86251bd2182c0ec930e966b2cd459b84d716754c5635c8e32a38f30542ec89f69d633ac475591c71f614c4e168827aa62306ec2654f2f8d723cba987c60b0c8209726c4c699253e3622970c2e925c14bee02d80bd25f54c3605b80b90c953ac69868eb0a5c30bac01550c38592088a765d0c30059252e765894b09ca2fca765c4df09ae2532628c0531d9511d6292847492a3176451c447588ea157a26cc4d912a24b84628530d846e08ac756530b865e3ff2984cebd1fb208c47e653058d7212641758694a607175c4d152a9a60a4c0c95450bd8d7242f2983cba10f0a2bda953c13b063d23f634f88fc96a74a9c5a953059832319426a8c8ca607136c26b8c08a6030d844a24eb19f7a471c75852ff81e203cc34a4c4198823ef411a8eb0a5fb125c1cf4b2385c20b7c591470983aa1c2297dc05901760dec18f527da4fa1b02620c233047a3ab25adcb5b1881104e82c8d6f0826418a650c6ab19414be635a85c89a0f133c68384c8a5ef2ba428f8b00a5eb02dc05a837c8beb15d42fa52f18da2318a972c3a925e14b4697284aa90b34b4442c47878f0e0a02979c72d0fc14bc61d38beea4630b7c91884b8a04f1b4428f9026a46304048525211a42216622c1c6b50d2a160c9184e918c4e11123fbc6110da21a6c0fb871721261fdc748491b89be246a650c1f70d36328424184b2a5df0f141fa52ed8c4e113a550c6190c222a82975c0d508f543762ee89bc98ef035415590dc8953174c2ee8a22894712a425184a518ed3a4674884a705f14ba630c86111511435e86b84aea5cf4b443c752e5957a3a42650c2df194147364fe851f142d2c360fb8b0d149d413e3138e1e8bef15d42fb46c98db6413c841432b86561b22780c6d11e011e1e3c38822951b1b4c3688a8ca1d3473487450cf8fa615d48674e518706394417a474f8f221d3a1dec3bd073d1b1e02e86c68ba332240f88a2c86930d242e8523d8da21a74834923ca5c71334267846d0aa946261649188958f1b4456352e189c62fea96fc497077e0e7a96bc46908514b4e24b8694a5a3427c27f52cf83e2287a966c30f06a138ce83b8e3306a54b2e292852315b939ce26b8e72a5931b4464e52c188d2109a95fc3c507f94ad616f90a4a5670f1491352af8c4a47a260dc1eb0b492b96572861b0c262a22572cc210c2a29e2525cc1b15ca292a42ac13b10a92a663518a98a4d31b449344d199b361e64179866d0cce362253dcd190c26185453d4d19985a186c5494c079a32301a26cc4d912a14aae26b84db09be2532603cbf70bc2283a26ec6ab0d522d3a26cc4d909ba301a954cc5309c22ff2953cb6509aa2cea952c2df0d560c1a93ec6a916292c1e93e8ad9160e135457a527da54a49f42708acea54b2b4c26d8aec92eb2d2c26d8b3692a325d44a884d512cd4a869498350a53f1aac3548b6e9f571a647d54ae58c362b9294ec35325270bb4177802a9ce30204738528f85663472852c69f2149366e4298d9aa04f216484f9026a5174a2c309861515094a2e551861b1879242648484fea5134a24309861515054a26550861b187502fe2418673017d4a0e3159142817f02fc25c526ba0ca080a934c6d318f1499e0f88c88a4c31f5c92ec7b3070d46ce8d98198a46f09cc17c4f179e2e19843369102a42740c4424867123b1484633391cc9e633cc436251dd86be146a8dfc101097546f63148db4a3671a7c3ae876121261b8c33682f4a32718942d451838a4e064a043c619010d432e36d90ca88fb069c23e516583ee07d44c9408783ee021a88ac6b70b0a1a52636c1f703ea266a0a6c5270a4231b2030c0610299442e28c84b2a10741dc8418352a1ef03149684af98a4e148457c4f178d323c5a847c6fb0ca1419e34c8d889e671bcc32b483b8a42149c637450fa0ce008c84784290856143c314839b08d63ccc259450fa11e10ac0148429018a097c01380c30172143c37e883aa1c31a441a844d189a2428a865c2e722a13c5e79687170cce3c5a85dc6a9187142d63129142a16715fc0ff85a6a16307c45104c7798ee3a42847ccd9004541b63af90b2a0cf406c011503f85ce0dc41a8501b8a62386624784b29c1f14b42938c2e9bff11ac32a4ae18a4e2b82642c1011c21319e26990ee95c314b46154a818a4e14b461848358a4e14b456f47db8a5a2b822b5c531091e013425c44d3820212e2054c62518cd021e34f8a808047008c631808701521f6c3138c851c3240fc64287db0152008c04386270ad61c6c34f8401106a18c42698c5a906b189c41a4c858fb6189c05487030d42383c6da48fb8c4a20d23edc0870852031405480c308560e6c1ce87db06fa41f401488fb04be321437e83510d0e406a620cc490a3e309247dc46b0e0618a432848258c26184460e47db8d421b6c17386b30d291e060fb87da8e3714842938c408a371c6c36040a9810e1e0405486250e0e23ea054c087004640fc3c0882518ca1a7c31286d10046021c83e8c4918a6146c0548c67151610b430a846b2216317c35490669a33175c5fe48258c4a) (ReplayFast.packedGroup 6 0x19dc33e91d090fb1bdc37686f510f9236e7ba865090fb49c47018e008b8f21f446d88e509b621f43518979021e26b42e385d3135d25e608789a291cb236c43e86a1021e26ca46dc87d11ca17542ee85df27f225e44be85c78cee19ec1e285c70cfa132423884cf03721bb437a864527f6236a4bec6a112fa0424589497990fa17542ee85df27f21a849fe86ed0dea194433d9201257e190c0378978a7fb043c58949798cf619dc33e83c5099e171c09c8978a7f31a849fbc10f15b13176322865292f3191406348e590fa1a8c35088e509b625e2472c87d0d461a844728979821e2c3a472c6a30d4a17644728c5d15aa017443e84df0bb21a8c37686a10d4a1bd41e28c8f12f24fdc2a7905c98bb1bdc35186ed0d421a9462e83c50aca323a62ec6a30d4a2b52472c6a30d4a0fd456a48db80b2031a43ec6a30cf619dc37686a10d4a1bd433e887d11ca316446d85d90bc231545fa93f927f9239633d86770dda1a8435286f50cfa17542ee85df18ba23949ff8bfa90fb1a8c33d86770dda1a8435286f50cfa21f45068a130bb6174c4f58a0f27ff0f149fec4cf0b8e13240dc84710c8a031c9fdc65b01be0ff29fcc6a30d4a2fd41e28c54a7ef1bdc37693f5838215ba9c3c03f270d4fce1e484caa7e31adc19453ef8c4616043034f2986c20cfc1c082411e5140d629590a48a131b442ba903487370e6c284842ca7db35cc0908510a7d707dc90853e984a20d5a9f3c04901394f960fa9210a7c718b42d3535ba6b600aa7bac4711ee94cc60da9330a7c3125498f53df8a6614429eec0d1047a0b529edc48d27b31ae409d84cea7af14bc0c253d58df61bfc14e4099808602629e9c48d1bb54f46311825506aa0d4434880fb242a182a99bc581266d4f3e31585a8a79b18f46b24fdd9fba16c47df421985660862932c46324c93f6606580669f673ecc7da8fd904563f327d9cfb3047208bc7de4fb39f6608cc7d853cb8d3a14ac3eb53c9945e26cc0fb899aa78f07c40f98b0ea78b4f1455681f114ad4f160fa81f314791d9e023926a807300e4139876723f94f0e11e806aa78300cc03253bf844e088c18a871ca77b009408b42578c92095c30353bb83ca09729dcc4f103094ede017806486830b941a04ef780fe01f477b48579dc63b4c76a8edb10ae3b7216ac2a505a9080e023820904064ed631685a0a76706ac0e553b183be0b04110507b808a41ea9d7c0450239463e06e81ca991f31f462a84d7191d178e2d7918f0ee620442f14489801a004c24453858c3e4e12185c05100a60c2a9d0c5d30b6d0a5618593a100a20a529d6c41d1ae54eae1648226a753152c2b253a789be14ac8335213827605aa908d2130cc64842909d2130d813bf6087852b1df94e963c28a5c94ff29fc4c753a388a611ea53fd1cb150617642ee8a7f216a29f2382c70510314e86183830b0346459a9cfc865070d4e762348424a7371a4c34384cc8b9316042e45399a34618fc30253978932133a3d2c5210fad13fe3d284fea19f1a6c867539580b24a7407a802a9d3f034406a8e9e9fe316cc2d78ff0a48b0a9c9224c3b9926185c61d436b809e0daa9c9c1a5240d4e462309198a71f0b04063538d88b60e441d9538b81ea48529c4c1a5025d4e1e1c583d1094e0eaa9c2c57b0c0d4df69be87b2a417034403351f38e4e01921d6c7c1075923de2c08d9e90df148c72b41cd8d62073447b91f3121a139426b801f002e1ae49c28117241621ba9c2c05900ae4e06197816aa3e747cc8e5890ca3e747cc9c053838a4a1f5a9c0c8f70d4e428c4288817217d4dfe3008426a6fb1e849af537b821e43ba9bcc2df24354d7e1708340a43713949af5069a0d2486a268c52309ae1342258c52b09614dde348868306494dd61728361060d17de12085f69b2f0d6c6cb53739b3e09548704d9f8c46367a8d3c2c503ca469a9b8c5c32185001e22a80068b7f14ec2df53378c3a4cda2fac6110be917de30885f6a6df14e4748471b8a561c6a94cc62f2531200e3008802a29318448a4536d8c56169a911c35b244547f606691fca67f14bc99f50b38c5a42ca963c69f258d47b683e802ca06b1a7c81a510f8da2443a3b8c2b70ee144ce0289132889301448f6444788921bec223536b87ca00d403250f980fa43e29b4c047215548de91b82798dba09dc13c925ca46f1f5c38b87b3212648dc1c3501f8d36407a9b3c51f0e2d4d960879190a6c71bf432b5361a172425684a91909b5736ac360535f820a440a850c521090a041c25690a121713dd615f902294d729ac3284ebb9e963aec0a28f74a6bb04f4192535ba5c23cba9acc6931c114d5e1e492278c86489a9aac6850d0e03fa04cc0d701314d4e2be85a0a6a31a4434183228b83170434a534f890a12ba5a9c1bb06f525d64ba8b52a69b0d843c941e783ce09929a5c5b113e137a66f48be2a69310a401653478afe16929a2c2e721794b4e35c92d2a6874c3432b51dda3ba21529a0c1ad1c654c9e32093270cad4cfe2a48dbc9d4b3a947534bb78daa1b445db533d8daa2afa99dc6d30daa2ea299cc49109712e4630d861517214cde31e8606a66b186c30a8bc2a6674c3432a522f8aaa48bc998c1bb06a54cbe291855e82bf057c19b532d8642215419b532b86c22ac2994c5e10bae28d28a5c49522954c9e15c82bf0c0d4c9660189ed8bb2)))) (q (q (ReplayFast.packedGroup 6 0x164c5068a2f09ae2882456c6a110fa0cbc17d833702861df407780ed0262364c2e38d6d115a4f024becd8712ca358a43ec77d02620b64351924b1b9600cc43e801f1b72369c228897d0286072471f8a2b8aae0c0c71d497d8d4a046a43ec77d0d4a21f40a1811a90fb030c098801f05ae00943be80ed0d46492c6e580ef1b0221f48128da690fb357433b867f064638c41108ded045a07442f7477d8d4221f419b877d1c7d21f60a1877d0262017c351924b01ca3774019887d05f604cc0b48d6d0156049c83887270b8e01a411d8e8c81570bec05580a303463474726830f1bf921f6350927e8efb04c402f801f0cee19f4245870d12fa04d46308db88e1b1a8419b8d368607034c6854139891634da098c2d900321c3403a9425003e19ec33b86ed05ae18a432881390c86031c88e86ed0ca204c433b867d0b86133a09cc2d705b20064a12870d004a19dc33f822302724354099832519f6353a09cc2d7004a088c376862905b21944351924b003e21f409c8dc50b62374423780c70606367209cc2d7004a088c43e862905b20064a12870d027228ac33b867f0efa0c9467d8cab0b6237f42458d30995739ac2458d4294571a841978e370b6237b209cc02504461bb43288143003e19dc33e846f018e04e426681bb284206d46578d5d1bda38c46c081d1045e17ba43ec2d7004a088c376862905b20064a12870d0ca21a8c925801f0cee19f4655846f018e21f409c84cd284232bc6e58e350b2628aa655c2d90032509438693eb0efb00640ac877d1b4d28ae35186a10d4a28ac647822f1bf91c363868cce994b164c608470d99620b6400c9425284e04cc655805105f61a8c9258cb50286039400f80250dda18a41338cc70082336c32885931eea335c0d281270e8a456c3b28d51194a0a1c65e807f03a61c340fe838b045e33249b88cb899530574669848b1951509e350832f1981509688b93fea8471a840328067028608ec46b5421803e19fc376867d20ba06e40da80fea83b365423d49eb90fa07224bcc97913d5171e2e3941d1cb1507e19b8e088b8f171c1f483eb1d19171ea0e85c7199d4ffe35083371981435635093fe9cbb00a400e90d48b8f0f3416c8075008a353ca0f8d3f0b8e3972a0fc3cd283a0b6403a80451a9e0f9c7404d4f9a9e122c746541da83a0f8c1f08e8ca83b39841f68e5c9f6b050c0e18e6f866e369a158c2b11cdd172631e85c89d7b397c224801180220eca755ceab1f6a3f341168ebc9d57507411a822f1d5550767d8823b1d59506e1ab81b306a14c260df85669ba706fc2b44c4198824c22281c1b50a06061a357c10f0d5d13f62428dd309f950665aa8ba106c22f32a0bc61b04fd4c9e30e93268d671b545c5432b8d660caa482c10f120a4292813c613204d50562468402a3f302248fc5035821e40d2256c485020e12b2930c69924c1504e3138650a8230abc89948118c3a192a2f2c02f0bca3f64408872a9ef3149c58e4f218de62062781cf031ef20634790540f8de24262a06c5270daa4982924c6872491502e76c85931dc9502637f86f30dfa113c2d490f524dd4db629c920326d9501e36886130a5a1f5aa02c35b050e0af483b81b3018d500e37093e58bba4f929fcc35b261e0944950530f8056060494e52a38af6009c12a82ef1b3e33141ab846b030210928ecc25506b6488c8b2c29f211f036c04b42e38afe07fc9b6410385c6040c17a4e2d8a4e1f5a6dfd08f0ac93186266846d099d1a5e0d68e088917171c72086971b7e122c18192729607206c8ec86710b35259e1e084ce8f03185c908448b9b7e122c0b087811606050c2e386a119b635c4716803101ce034403287212256259c0954c478cee19fc35090250e4a4c3a3c0cb030d2e36fc24585c70cee1a84352867d079a3b045838303099e1334236878102c2336c1f78e848f03040437c86f502d245d49fc8dcb1c6a129c9518780920f130c1fb46979b7e122c2e3869702ae390234bc6a30d4a500c62d85c7091636fc0df81c111ca459433b867d099a133c2369403280a1a5c90886110cf61bb435286f518c64c9c06346978b8e122c6df81bf038223948b286770cfa1334267846d2806501435086a50a9219ec37686970dea311c0638521120e4c9c63054058d461a94a0281f518b550163528a14a807043c8b254018d56416c64451658b8e1a848b293ff865e39028b2cb031b7e122c0e081bf0b8e2b2c3508b1b0d4a2bdc33b867d099a133c23684db15b60f1493e88530f7219dc33f86ed0dea0e1c1c182cd06be0ca48af82c90cad2c0e6df848b02ae171c7204a4793562c0c0f98a46a16345948588a90a7fb04ec0b253fb8ce20bca4b3c2fb065d1e063c086a30d4a259c4c847818d461a943c04dbf8b8e36fa9fcc6a3008e08240ec82050df21bd48ba876905394fae33b867d099d259e0fa8a868917171c6df848b01ba0c0c0e1448b8b8e122c0a58cda926f259c0878936891724e408786a512d10e3e30c93ea802b0e3c2458014a7ef0244150529181a64daa900c6f70dda47460df854f0ad13c0637b86ed1345380e35086a527ee2fea6d5c6111e0132063558daa980331649488c809627136c5894bf598024a445fa4b1389c2312a181c6770cfa0c0a4d1c54d0ac9258e62684e512c525c626b84df12e125f633b867d027213340d7816491cb) (q (ReplayFast.packedGroup 6 0x27aa098c48102621c3437686f3037a04fc25f84c70e3a39da0dec5c308de0b2432585fd1c5612046238ca30d723684186869522963cbc25e9371003622b40de4caf83e22c42656cbdd176a0d845b74cab96da2f641b08bb2995312f4260871c9293252449f4ca38b864eaa4a4d3011291311e2e182c9044e38240f0937095ab3e8c75381491edd28ae00d937093d715cc9d04979979a2f5426b8be291cb2a9454a84d7151506f60c481bc91af32b442248ada0a20ffa43ec49509991c3602d8131072a170c1648227027e4dc400d867d03c200942378e2b23961c342f9849527c249bc19b91c507fe05840de818910230d6ca0d472d88ae0c0a386c05b02620e542e182c9044e04fc9b8801b0cfa12042a984bd20864efc937802123891bde35789688d03131c34a467da5c238222f9c13f228d171e2e38105020e29122e3c927021e248a245ce8f1ea905160a28f5d086a3baa0a2c43908623ba2098c5c3059211bc40881308273034c65188ac82630b242e1846f26e2078c305864a8043008409893ff196232a40108cc1026304c43508139066e0584693848b1b7504e671f8139026304c435282d9195e4ebc0ad8da681570f0c9134023808a047a010c0210d42051419b802300be04c435280ab0b8e25f40b245c782a6349a055c0210d420514197833700be04049fe40218d42051419782fb066e050c0118287004204c433b867f05b20b5c133815d02ae171c0df85f30cfa0d5c87d83290e4a11442458d6d0156393474080e701a6385c03f94108cfb1bdc376867c8be71bdc3768d331a3e17cc691867d830a4ea44728c468be7074c17d87c50e8a1d2c8aa90e7108a19f22e3c1450d420cdc0ab815d065e0bec011828700420b6413385c71a9a34cc68f81d30be519f669d830f1a8e34c22f9d2731d46066c0d68d231f5a34ec3a291551089171e0a286a1066e055c19782fb0286008c143802105b2099c2458e171ada074c07380ab024e1d148aa92731d4606b46c988451c990516011802102621a9416c82d71b4e25f42e3870d0d0235740e385f30aae051401986f70dda38ec71f85650606408c22a805d1c6d17ce2ab81450066114471d83031c7d171e0a18da7004200cc16c82d70b8e1c540d58e3f08a228ac0e445c78d4a04c4011897d00be05a227ac01b012d008e0118cfd09ea338c2458d1089eb1a848d68cec804713d406985c7004200cc2f980650e46456c1338d511c6a0b642f985c704ce13d4069802100660194391915b1aa218a437c81eb053e04c435080230cfa46b46d6467d8be6171c13384f501a6008401980650e46456c6a88d3e804706346d680230916364a011d02f03523a8c01181848be70b643508143066e1a947da811b0e1a05146d381ab1ab913d635086a509ea050c19b811b15a913d601086a10d4a0b6427a83370be6046c38644f58b8e18a437c802103d60a7c09882d904ce13d46db815d029e1cb4352811f002e19f2396c6770cfe0c8c9d88d5d19fa38c46f680cb06024a3a33ec6f70dda06b473681c91a1a1594065907908d219f227acd490c521be401081eb053e04c416c84f48be71a9467e8e41047606349068da71b0206a44f544f59a1a06346db8d8f205e06a40c28ea31c76008e37b86770cfe1bb4350832f0be60ca49d487248043171c01180d30e5a235c1418e5d10fa0b5c314897909ea050c6558d0126d61cac3f3847b08a2115c22a8d130042408a655c42f028633e4069805f1a0200d4218936b1a121c84655846b07fe345c213933720a63e5c67a8d0503aa0ab469e4caba21a19ec3038d1b1b46116466a8d0492f3008c46b887d00be04c435282d905ae099c6558439247e34fc73083ff12f132ae06986a10d4a41e441c81430e660cdc73c870d0fce051423d8d5d08a21c52630c0cb20f1008e2e3872d1a1a04c446b8c6104ce032c011907898c31a843528143066e39e456ac70d029638fa011c72d0046343227ac6a1066e33f2011c42f0e5a235c1418e5d026213d4011867d9cea10d472c40238dee1a9433e802289eb00bc14182670bce4cdc8298df91d0a384c0ea82ad046a091c27a8fd88047109c960842b0186008c0c1851291af37643968cf10b8e032c46b814304ce41e421c8dce91af1a8446b472d851e32d439683e51b9d1cb656a805d196a32ac14782871b8e01fc43e804f02621a9416b862912fa34b40188c610036024c6e7872d08de3dd49b88de31aee377c6e294230336115c15690da8e5b371c33d86071bce368c22c8dd5071a1cb2630c28f05b2025c6f18ad500ba32d4655828f10fa04c437686291972194422b8f751bbd2b5665a828f00be04c43528dd107b2378c1fc8c6112f31a8c3528e0315aa17744bc4cb98d4a10bc23d811f0fc634b48b4803128451cb621888ad0be21f84396840c996b0a3c6ec4cab851e034c6ec44fb89f61f3243ec2d710fa032c6ce84b519d921f66d682d704ce21f2630cd2d12fb012408f48ad88624e8a43ec0350d4236746db84b507ca33b46a8873122d201940a18e6e8efb0ad411a8e4882631a8c350924b0efa21f419b815d1b3a04c401986a110fa0cbc17d877d066e050c0ae80ef01da3184456897d04763982630c0d31b6d22b6350887d065e0bec19b81430efa0574076813101ca1bdc35186a5115a0fa49e08721225638040958d710476) (ReplayFast.packedGroup 6 0x6a40d68ed31daa3b8c180880d07b617bc83880050e4e018a3bec235056a1df23e2c1e504c91dc637d865a89b3034418a406380c6034c77543db835606a476987c51da90c5623b8e9481d703ac0d58ed681d711dc075427199b63b8a075ced31d2a203407541e187e63bc2075ced7035a3b8c0d78eef03523b5406080eb044608841ed85ab05f63bcc3e2874b10161dc2075ced7035a3b8c0d48ed501d6338467281e103ae077c76c8edd06b20cec48a81bf13a6272c29381990ec21d7c37187b704e2262c96182968337136488b40eb88ee3a544068ef11d2a066c0608ce719c6235c11d823d1dde3b647708edf24a6411c189830f061a0bec18a8ed31dc63b5c0d4909b1daa03ac14187c5266e3b743a2874b0676444c17e918702f20dbc77484f1230a3bca1edceed07b63bbc46bc1af1dad0f6e9b88ee70182088423083db027e3b4a0dbc1b7262120de76c823b1de10f6e0cd80c1044608849b885ab05f63b9c778812d07b61d348dc83b8901b3b5c0d58e8a8f5f003476e83bb0b56415231cd3b100fe3b72319c2fb04410a6e02e80c71cda0b1c15e8edd1db63b7c03f81d5053603448d48d0b0c6518de15a84510c71178e5bd8ede842f0bec02f805508aa034c31b872122d2443488c87af101a3b4c10b8edb061e415477185e31db9085e1ef82350b62085a406c05f0c6e1c8488687af07be0ec41898edb07fa08d49a5463787b2034c0a193c300d64f0476f82351db23b6c0eb86368f5f115474a85ab23a518de06982bb0286115411185ab1abe3b922f1c1a31a1111de0208ed6881b038438a42b188a60e34206424388aa1f8c8a691988083010467e8ee68083178c77880411dc205841318ed904723b7c3d783151a41010602085e319e211da020c5e300ae03740208eef035e11b406382c90e4a1952020ced3174e20dc2d585e31a463b8c29d81a31dda235c020880d0a8901062f190551dba2e9c77984651016010423382b11dd1010640582fd0bc6415476e807f174e3bcc2328d231dc60adc0d1805101ba010439282251dbe0bec1b78637048631dc7754ba78bc611bc0209370906f3bcc2f18d231dc63b4c0d18eed08ca178c6918ee3056e18e441b88070a8b151477548d78bc6348c06e80c1018601041118221078a4e6c03c81611c11178e76d8ef101ba235c7798ba71dbe33ec05880791db20f3411785e2974f33ec778823301ba01e45d383cd1db2178ea0585e291af3b6c77888d719fa3b9c6698cfb174e502c8c98d0491af3b6c69382fb00ae0afc06e909b04ce33f4773846f19a6409439c87151dba3b8c0d48ed303aa235a693c057057e11dc769909b04ce33f4773846f19a6409439c8edd1dc606a40ea830111af235c76a4d239dc20b1c18791b720a1342e1f58ee499a711bc06e8057228a0b1477180c70e2a0acc0d48ed31daa0c04426874b21ce334c0e88d0b04250a6e2d885af1dce0a6c7794cd399a63b6268fc1a300a20c0442d914f226245b4007821a90b70024005885a9a3b3b4c18c8ee29973347465c8e949a3b170c7738ef1019200cc1ef823b00ce1ca45bd878d1dbe346e152826905a52dee0708ed683c70a941348b7b232d05560d281a11da63b5476b815503c63a5268bd10d19b61de43a88ee70b56344e4af83b89a230d340dd8e529a1b3b848928ed89a1708bc778473980ae1ce2684c07f055e453a0abc1571dc133b677083131da51d8e1da87358b623bc20f1ccf51dbe035411b803300ce1c8488681e31db6331c3b141e399ea3b7c06a82370066019c394878d0e4244340f185ab0e6a1d8e779846b271a3ba239acedf046e0354155905505a609a476e41e39c423ba42358ced1de5073e06e8e7b1d2a33d411b80331a0101060eb8ed91972077c77881e30b4a502c68287251dca010476e81cf0e6a099c0fe87630eee3b5c0d681a91dc6211476a473583ae077c65c8ef103c61694a0587351a0b3b7476c8edf052e09a411c89949a03034c0334cfd81ba0ec41fa807919f705847704cf981aa11fa67ac3d51dd933c61898ee099db0f6423183b899d311a41cd4cdb861e3b8266bc07f201d334e1318ee0999f08cc7784ccd89f63bc2664c5b308c645348b683b500264632663c0d5056a08c41ec92648fcb143483e4633814616bc1198ec90ee6205431985f10fca3ba265cc0dd1dad18ce2d782a70c651df62d78cb90ef91f9611987e4997b39ec76b47e5815a3bac27d8ee70fca331c65e8ee2998f069c0cf8eef0a1a3b523f2c39508ce410c216842f0bce11ec666880b0fc932f677584fb1dce0a9c65e8ed5033a0684660ced309863bba65ec5af015a143477781a51da603d48178edd1d921dcc40a8638997300040058d34996b02042298e4899633b4c74591da9947252c7704c47846e3b6227dc2ab0b5a0f5c22a84fb077128ae77683db1de1257e1ee8eec92973b5c3a3815701ea3b540cf8ee325ea3a0a386cef1045e3b646748ee089b30564770438b8b660e2c23183ba826313644a592ab09ce13844af411d823a170c164846f1c560f2c1cc8cc30c95047609881bb036e06b405a8ca306360c3c3868c47093228ac65a8cb1023a3c9a65ac10102ce445c1ff4cb1823e059a623c131037617cc6514a859252256630d895893d7186430b8a84915b185c492470d891a1332240c4df09ca312a0dec27d0bf6))) (q (ReplayFast.packedGroup 6 0x3bcc8e7880b0be20dbc17d863b0b5608a20cdc0f71da60c040cd412996f6031a07cc0f91daa03f407d802519ce338c0948edb076a0c4c07b8ed30337068c15780e50bd245f2094c0f71da6068c15780e503aa0c04193877b0f52465c1b682d104c21dbc838917c81f303dc76981a306be0904072816f01f205e427881291db6066c774907d0bce333c42b419b81ca03dc76981a301f205e4157807f09e204a476d830103aa44c442684070f3d04a603f82af01ee3b4c0d18051048205bc0cd826d20e24124405802502523bcc1c585ab0b7a39a477485f10c690e2e07b8ed303460dfe15780e5004a44c4189c2fb044904a616485c30251066e07b8025033639dc1758a2483373bcc232845f1dde3ba47348691210103e607b8ed3034601fc02882af0ea61d5489b826d01f23b6c0cd82c9174e3bca17ece950497359c778419b88a203dc769801f004a018c06381290b863bcc22c8cbc825308a417d884c81f31d5c17e877f0ea645b40ea8301108a084c16887c881ef0abc072802719ce338c07a80f701f23b5403e812907160c4c77982bf05960b141648edf1dc63b7476d84d90676014c0cd8ee709863bbc3408ee9230e1174883419b82520c4c77982c91db6092c1628edd03aa0abc00c80b7057e3b7c0cd87350429066e118819b1d29092e09483131de60b2476d805301ea3b541658ee3058a3b7419d81d5057e3b7c26c838b018a01f415780e5004e1dac8b691552226453c125817908b6179c1bf431382520c4c76f82b905763b7476d83d70ed6100c2d58ec90e1a17bc74a440382520c4c76f82bb1db603d476a82bd1dc60ae476e833b01ee0d6477885af17690f5e07a8ed502520c4c76f82bd1dc60ae476e833b05763b6c0ea838b018a0abc072802722aa444c12581790bce17c41bfc4f1085a3ba2189c0f901ee00946738ce307ae3b6c1898ee7076a04f4112431387ae3b6c26c84031d2a131477080f51daa03dc07c82af004a0c4c1bf8224898b08f47784403825202dc00c819a87af333c26c83d71dde119418a838b080610466858ef088071df477843d78b76136418a838b00a603d476a807d055e453c2618ee712be33221c5c129018a02dc07a8ed5055e007c05181a1033e3bbc76b8ee31996010481282c71de63a5476f8edb0462130c773895f24c90c7667a92651d2904a603181291dc604f41be430588063bc2094c31d1db6014c07a8ed500fa03dc15780e5004a0d7c0cf838b0b8217143aa83d708a211bc238846b060a3b9c7778ee9025213e48c383910676151420843d78b8a1d541c585c101ea3b541af831d1db603e407b802519ce338c26285ab0b723b9c77884030bfe0f5c76e45ff833e0abc072802703aa0cec66b8ec902f2116c3b584f11dd2455421685e70495100e0318233046a3b7c39c8e9487af0f5c2ff8402898b009c1c587c70b8203d476a831d1db603dc07c87630c96014c6738ce30bce131434a85ff0e111f1e1c585c101ea3b5403e82af033e0c7476d8053004e03dc07c8763060a04a42e2875506be03940128ce719c63bbc3e38ee909f2461c19d8edd07ae17fc2f3869508220e442638ee68f8f3b543e3842d084e14cc28947c780a6179c30087098e123b723b1cce719c61d8c777846108ba3b9c774868199aa1a023b1c4c31dce1c3e22a8eea8b8b170407a8ed5033e0c7476d805300fa0abc00f806304da114406385c51dde1c3c22a84c31dcd1c3e07a8ed5033e01f4157831d1db6014c2e0826d003e018c2288cbd018d171622b8cbc87170e2c2e0c3db1dd515162f383d71db90e2e77980f51daa067c18e8edb00a601f415785bb04da453c403914d0a8a3b9c1c58ee48a8b03d476a819f09863bbc2a28eec8b7703dc07a846508c63bbc8408ee687af09948ce825e863b33c418e43b58b7a171434a437f99c6339c2dd8ef308c616ac03e8ef107be328c3874319804a088a15bc0251cee17f498242af8ec60dfc13882eb0632339c67182b7055e3bcc76e85ff1e5d0dfe3b182a3063b009411043198ec60a8c01282210ec60c6477982b704e104be18e812e86331d8c15180e5004a1704237847108d63bac7738eef1dd20dfc11482fb19ea0c647699389063b41cc9c64319804a1d8c151837f0452339c67180f501f20c7418c8ee3234e274a1bfc5c108de3b9c2358ee9072211c47778eeb0ec602bc07280270032007c6738ce30b563bc41eb83b50f8e444c1bf83392526461c2dd80fd1da90dfe2e085ab08d63ba42388eef08de3b9c3b182a301ca009403182651dba0abc771837f1c460bec41f8ed28b831d8c151801f004a018c06385c104ca3b741578ee3044632e468645c18546007c3b18027003200946738ce32526126411185bb8b7617023b1cedb05663b8c1538edf0ec6007c8128ed68ec73b6c1598ee30546018c1bd82b51de611ac774846f1dce0e442388eef1dd60ab476e82b31dc602bc0728339069a3b548c38753229a33d43b14cd588d617f4820494b834e252c1888ee2902b44fc67c472d8ab21cb231bc5af056a08d410a8773102a18da669c5f11db92e9e22c8eea93a70abc76e498b88b20adc8a749158462482a0e5c1430395235e165844980c60df21d9c449076508661809233043120361f88ef08bdf08d477843db81a60c52075c3cf19a9018e18a8ef101d63b6c11a8ed70356) (q (ReplayFast.packedGroup 6 0x83410d8064841b11dc74a81df806a3b920cdc455079e2e920aac2cd1de611ac77484711dde33d41c8808100aa0f6c22881d703be3b6476e82a52212055c0aa418b9dbe136423784671de63ba411181d703be3b6476e82391641055e0d281a71a3905060968eef08ae0f6c8298ed900663bc41f8823b00ce1cac3f3847f0ab23bb2096c06308da0db477683ef19ce338c76f84c319523b4c74583130e4244ac112822305f60b1c09681a31dc503f6031836c81f308c415384d90002018c8b4916d00d60e2c0a18e8b05f6050207bc4d908fd039676981a31961028e74a84d91dbe0afc15d82b91de63b6c76e85af046a3b243b991b901463b9c1ef904481473a5426c8edf05763b6c11a82bf1de616bc15c8edd1d921dbc40391cf057a3b8c76b80a302ae010600080630282130c17d8eef06de151c106833909e20102051ced31d16136476f82bb1db60af47718235057e3bcc2d780a304310296886938c8083062c76a4005a4da3b8a000c0011dce1c3c00f8063000a3bbc07280f71de611c40638cbd1dae000477380a51db633d400f80f71de600147778f751dbe03e40208e950e6a491207cc0f71de6029476d80051dde007c76b80411eea3a541188ede81ef3b5c07c80e5000a3bbc00f80f71dbe3bac0528edb055e000477385b30082408c67a8e9508d234ac822822d1dd21f3476c880b0506334c31a40f99dd6000477380a51db617041578ed700820c7207bc0011dce029476d8ed700823a546638eea81cb029476d80011dce03dc76982af0b82039477985b31a3e3b8c15e8edf199a3baa072c0a51db603dc76982af01ca0b2c1628ee31dba068c18082fe814b3b5c0208e9501f216ac07b8ed300a2029415d8edf09b20abc1608edd00fe0b1c77181a3229e45340008d131dcd03e605282bb1dbe136407b8ed3058e3b8c0d182c11dba01fc1bf40a59dd6000477380f71da6039401284771d2a0f6418c85ab07721f2c838822105f645f41384005804a029476d80f9058e18cc0528edb01f20b1c07b8ed3034a000477380051daa03f407d82af01ca00946738ce327121d348dc85c1226201fc040800d1dba3ba41dd834d0b564684114860306361a52092c5ab044503e677180011dce039407b8ed301f24e243a691b9226e029476d81a500a20abc2e091311a121eba07cc0a51db60bec07b80010a76001476a80fd004a47fc11240a581ee3b4c07c8301014a3b8a07cc0011dce03e477985b301ee3b4c0d282af01ca170442d9130814b029476f80011dce03e477985b3024a018c65b412581ee3b4c07282b9057a3b74771830103364e2207cc0a51dbe0afc07c81248437050c094ce7f1dad03e60028ed5004e009403f80811dba03e477441258b8203dc76981a5055e039489882fb0602235c77140a5862a136407b8ed3034a000477382af04621cd405240f988d618041328181085902966bc84890775001607b816f26aa4e5c000c4771d2a00042d5800505f603dc76982af003e03e476d83011dc6029405181a5033a04947778ed71daa11b46bd90251dba3b7c0ea8231042a4464390821a814b03e476d84771d2a17bc013801f003203dc769800506023b8c15780010b56029423b8e9502520bec031837525263bac1ed8cd71dba35ec5124129857a0b0c76f8edd09b208c466b40f988ee3a54052800505f603dc7698051004a1eac9d882211de23b7c76e82c709b208f477181a301f241241b0878d05a9029618a80f702523a2c052412988a2001417d802500c604a405b8ef1047a08d476f87251db504a6110826c814b04a4052821b882201aa094c0ad01ee3b4c072886280033bac01381290796001417d80f71da60abc00f821b1dde11dc74a8e8b000202b40d1819d1dae3b8c76a90251dbe344415b8edc827300d41ed813908f63ba4217917e856f3a5477683db079a33846728ef1278608f4394872b0f1a1f9c9ee82d308fe11ec30d855b16390006013812901ee11dc74a8e8b07b60f2c1e68ed3055e03948b380011ce241c47748727056e01ac136c5ef1db5086e1ed80f71da6069422b83150003009c09483cb079a03dc76982af01ca086c8b38e5f20e200048f9421b81ee3a2a095c34d1db904a600282fb01ee3b4c15780e5004a031405c845108da119c1148eef1dd23bac76d81a501020f6c1808ee31dc2397c0a18e831dad001607b8ed3055e0394002845108da119c7778ee91dd6069404083db22610016775802704da0f2c2d580f7055e0f6c77684771d2a0c9c0958e8b07de3b7c3a590710252439c3938edb00ca001410d43279dda03dc09590711d160fbc393831284db03dc1e6826d20e21c9c23b8e95064e3b6c0948edf1d160c4a1cdc24b1dc90c4e26c93c31de10ade07b802519ce338c22c84571de63bbc73b82b705d61f941cd80fe8253009409482bb06250c9e23b8e9504da41c4393874b21ce0f34157838b064e3b7c0528128864f0f3415785ef064e019a1c5c231122a0c9e002821284db3b5c0208e95025703dc76980e51d1604aa094c0f71da6014415780e502520af415c8ee31dba068c03f83270b82453a0cdd0f10cb104a600f8063025103e603180f91dbe066c76d826d06db2dec3924313974e3bcc2e1822284db03e476f819b1db60aec07b8ed3034601fc02882af004a1144236846708de09b48ca8eef1dd2) (ReplayFast.packedGroup 6 0x11dc74a82311db603dc76f800108ee3a540018c46801701045bd800105f6002c76d80ad01463b4c02080c908ee3a5476f82311d1643b2005c041197a00263878ee708ee3a5422b84591dde3bcc2e1812c8007075c02080b704462e9c7758ef308aa170c77340018012002c76d800119b611dc74a90d1106d00060058edb001200040a18ee1061e0cb2000ced7000601ac394878d0e4244340518ed3033a3b54004800b1db603dc76f800100660c5c0318ee7014e3b6400780410192346a053c0411cf602dc0eb8ee5024a066a031c0411cf6028c76981a51dde11dc74a8ce719c604b425e83b480670104001806b0e421ddc0518ed3033a3b54004800b1db603dc76f80b70002018c8178edd1a1a074c0f140038012002c76d80a701463b4c02080c908ee3a540279127000600cc8998ed905f603e2053c00100fe01f4053400b814611dc74a8e8b0015029e76a800fa05e3b72005c0f71dbe002c00480a31da6010405b84771d2a018c00780a7033a069476a8eef1dae39ec03587210e5644643f380e31dce331c779926d05f60dec130812a81c701040518ed31dae39ec0d28eef033a3b5400584771d2a038c09c8ee481c7010476b8e7b08ee203474a406b80823b5c73d80c908ee3a54406806a814f03dc76f80a31da611dc6288e94801f028c7698041019211dc74a807f00fa029c76e8ed5241e43b2005c041017202dc18240098082178c00484771d2a002c11b8231024e3b640eb8eda8017010406484771d2a013c0518ed31dc6068c005914f22da44dc0718edb060204a4007917c81c7002423b8e9501c600cc76c80f983ae010405b822081c700240518ed31dc6068c23b8e95009e0104064800b0e7a1c8405b8ed71cf6494c0718ed88017002477180a31da6010405b807f00163b7407c8ed903b23b9409380fd0e42446409492531db504a61808212824f010405b84771d2a08c41108eda81fb010423b8e9502ae32f207cc00901463b4c77184771d2a08dc07c8edb060221da07cc63900133b8c0048ee481c711dc74a8237008203244068066801301042f180f90012028c76981a3008232f416682fb01463b4c02084771d2a0f9407180fd2256049c0a181290e561f9c67c8557038d04a623b82fc81fb11dc74a8721049503e60518ed30346010406484771d2a013c39e872101ee0e6c76f40f796f60102051c04116f63bb423b8e9503c203dc77384c31dde3bb423b8e951dbe028c76d8041019203e43f18eeb08ae156423f40f79dbe028c76d82a708ee3a5411880f70e42443488c8a2b0e6a085400983b681ef11dc74a8edf01463b6c118804101923bb41ee81df00cd028e020847700023b842d180e2808304a4773818b008211b407e8eee80830554771818b025e04a4773805d08ee3a5402080a31db608c403180f71da606947778ccb02823bca07bceeb025e04a477380a31db6010423b8e9509863bb477783ef0ab203e43f180f682ab062c09481551dcd062e775812f02523b9c02e804101463b6c15384771d2a08c426c800100c6062c76e8ee5006a0f940ab836b0e42020400591191dd2084c23382fb1cda3b8c1808ee11da61d1c76b418b9dd604bc02080a31db60a9c23b8e9504621364027807f229e45a47728157806a0f9468041558346069c660414185363bc2097ceeb025e3bbc02080a31db60a9c26c84771d2a08c40a080e51dc604a4773805d08b2332c779414182523b9c2618eef025f115c77541299dd601040518edb054e11dc74a823109b20f6422a87350e15028e05182c91cb60102051c0a31dd503f607e8ee08147016c02082cd08ee3a540318ef1047a0fc4063812903163b9c27d8ef302aa11c423582291dde3ba417d815719da04bc9c6800323721cac05141299de2010416681291dce170c32a41298b56114423b8e9507e2010426c806309f63bcc2358ee91c4245348dc87e30e5633e49e1855703963b5a020cedf00823bc207ec94b034a3b4a052d3b1233e0a7a051c3d91a01010623b8e95008216ac10c80a31db603f482985c11db200cc0948ee70b5a0f7c779806708d61c840528ee8825311dc0a08e948147010403185af0b623bcc77382bf0d8d010623b8e950082016c76d823511060104051820d00c604a2106c6b700ba016c9248059064a3b9c23b8e95042e3baa051c041014602f422440a388ee3a5402d8edb046a01642e08ee305660392020c4771d2a018c020823504323b6c39284510b823b941f580a31dce086c6af40a39dca119c1e18447028a2fc2020c20d1de611dc74a806304da0abc76d85cb04e21f3c0638edd01460af47648ee30ede44648e788070e420102157c26d00c61c941e48ee71dd611dc74a83df1dca066c01a91b90e563402136c4771d2a09b476d80fd20a63b642e082af1dce05060a08eea856b1c7411142af88ee3a541ef803308a233da136c20d1de611dc74a8063056a09c43e780c71dba028c15e8ec91dc61dbc88c91cf100e1c841578ee708c609b2157c4771d2a010668584771d2a01ac0a180411d1509c615a84771d2a11442e0826d1dce11b42338eeb1dde3ba41f88cb50c6e06840d381d51daa3b8c76e834d202a074476c426d87be1c2a106c063057e0834063421988ee3a5411a823b1db6414c76c420d80c63bac23b8e9508d63ba42378ee71c4246e439583f107b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2afc57b86d509ae1a721bac5271e2e1394956894482430d6c3e3812106ea149c2958e1118a50dd61ad87c70242472c1ba8abf175a384439443758f920d6c3e3812102de073436a87cd15961a643f4875f1c220dd45e647cd839a1f2434c835b0daa1f5c40987c7024214ec3e68b09217e135c7088af68f9b1b540e687c921d607ac0b788fd04821a643f4875f032a498404187cb859a0a5a3e4c35b0f8e04840b791cb039a323458d8bb90a4e1a7c36a87e90ebe38441ba8c648f8f0d6c2b6887c8f5f2c6c5dc8c650f531b543b941bd8d5206f23cfd121052d1e1e1b083408eff149c629476f8de61bf43b7470da8320e0a34ec69d2796204c29586e30ec22c2449c852b0dfe041c85f870d03251df608286f68ef3041429580f90ce642923bbc69105691dce295810f21891976645847718c5073632e81cc8edf36e4329476b96123bf46294763986211dc61241cd839a125437f835b1b7a15b48a34757977e3bf4560474b88ee28323a3d09506e91cee5ec861117c11ca65d0847717711c9608781051281193e3948b18839b193c0e6872528122f1a392c64f06b6406c0e694090e491ce609a91e68e6b152495c4729821e2e72327c72906b6406c3278bcd16662f645658b7f021e18445f0841d1bea16f45ee8f210d5a2f8c4bc91008c9f0d6c80d864f0c2232ac62d8b1116da043c943464f8e5245ec80d864f092a4ae46f28b191916318c8e5847719391ca61ad81cd20362f1c392cc2515d22e545a3810f0e1f0b7c1b08e508e1b14ec94047098dfe3862196c33705690736196842f0e1215442a481cd0aa636e43798e248e1312541ad86ff0de636f4288856d09961c246d1470b854a2182384c57b0b4a0a3471246c7839a031a340cb110cd72cbc62d432d865a19762a8864f8aa6152432e81cd839a3e42196d01b085e125437f835b0dd636f4288856d0996415c9cd914708ce0cb4327835b0ada39f432e81a91966185c148832f02ce25847a4843b0001197637986fd0cb336e432d464f86b61bfc6de856d20ae12549cd91470996144423386eb065a23cc08d80451aaa4e02326d33f0a924b120c1c1830a2d19060898115005512b628e84ac89fb147427e463b8d4a505231cc35b27a1034606893c28c6f116497546358c3a4e62319c52b1b51183629381948bff08c481b45f188620ac2075c45501d517be2ab80fc8bd3054483d42578b0a095a065c0cb276d17960178fd88bc70af487d45c5828e4e4a2e1c05b271d170630f8cee8b7b18749e645bb80f63bda2dcc05726d116ce369865c8b5b11a491745a38c5245e22cbc69f1a31156e22c8c768a8f185c91e45458d32366a282c69d0cd513ee30b8f2a89b314ac94a44c58c32495a258c6d92295122629b856e88f70ba488a44778a563ea2232c5db25b5118e8fd920688bf081410481d927a9117606181c888b7013485544498576408a215c50d20c5104616286011b19100e342924287bf3adc7f643dd820212da1a7c62f069e21ac94943db8446414c2bf85a687b3472c19743d7822a12da1e4d05506a10eee10e81e887730b7442143b784a241da1cec52102ee216207cc69d01f10e6e1e286b5091a13221c8c62f1b690e2e2b58ca686ff043c2584375821e14ac0c9436f82ee31ea1b6c10f17990dae044852d205a0a02196c6a10d624f8434a432791b6196a191cd75247d0c7626780ed1a0d0c6e12d81e8856b0c8c19282c705690c668548306862f1aac18ac69923350c3e0fa869f0fa61b8c40f8799061d0c4e30c81f710361e44187d3fb0b310c16019868f27590c0639f8cc285ff206419742fd8c9e193211dc23b07d6164c2f242d58d22475a169c48f083a4fb425c42c3a28e44e409e8e928307060c0c481b50a210b0605b8d44857314ac94242b7889e14cc2168446855f410c1fb42a786c22ef214dc7170cd2165a138c35b04aa4a8c57e426d88e64c641a842618c2e092e3098c94847b03bc0d48184846b0364114c049012d086e4fb85dd182108663838154842f071c7d14215818a0afc15c860c842718848ef420d8b1200ca0f1c04700ed07863c3859883bf188c12a835b053d073e1ce842a839707d4170878a834f189c383902883371844867418b8c3a4f3499b9043235d055636b8e2e826f04dc17390de829718f447b41418c82334209cc669206104be378844e824b1994330852b1b9103f607e86670cc631bc0928c731602287c2ee81f505e61e5440f85990c2e1c1ca098c28825b07d450f412b892e0f1c26741298de61bfc8e84127809a011c0b441258d5242d463a40fd8d5231d431e8c79216a2c046398a1f0c22199c2ee81f521d103e629581071b9103de013922881cb25c44b140e388d24062057c1a9231d029e75d80a71e32052c74e40a78292051c74b40a38c360224296850480d71cec17940638d061a1484440418c4609543054033883a33fa007c6f10dde1112005c457034e1cf2004c0ef03090016223862f114241f2001c4170c423592000ced7000201040708edf05523b8c1528edd05563bcc1538edb015e11dc74a80031a2e1c82001c04101c23b7c0018ee700020aa477182a71db6073c686400380020aa477182a51dba0aac77982a71db6336c3bc40018146010406484771d2a000400580031dae39ec22b845900123bbc7798edb01ca0012001c0f71dbe) (ReplayFast.packedGroup 6 0x2bc2068c12102ee282205ec32f02cd02ee1b08e6481671c7c1a0405b88d6109202cc10f18c9008e1b08c80803f176498140178de61bfc00b86fd09e6159200bc023032204841ad8e7d0a76005c8b088c5116a239c4768361058d005e068835b00460ddc02e805b003e005c0c880f900b2040408f8f95118a22d4480890d11521a9c17283611fba454a02cc0f906b6008c05d83770166016402b8df702d221b40e180bc81f3008c19740d180b2015c00f801700461bcc8f2811f01a20bfc0b440d1803e005c8f2811f06b6008c05d8377016621b40e18e89017b0cc475489491e81029e2a785f28047034407c876d0046048437f86f30aca47c412486ff0de615bc07c856506b6153c2a680bd0382029c063428997fa2b6c2018bfe81f30a2437f80d10de604ec3be8df70aca008c09082c90e0a03e2164c13b0efa37dc09442898512132c2a7854d0d72133c349835b0dfe1bcc37e856f06760ca416482bb05b2457a164c05b0de61bf432b82c9208e35dc82a829686770dec15e88d885131a74144805d1966153c6dc42898dfe1bcc8634249825203e211bcc49021e2c020cfc36f0b4105ce12087ca81f314ec07c896d12d20cec49c40f981f2137c63d8403163503e657b80f9189104a635786f7020a2bda011c7050dfe1bcc011856e824f093c3044065804e007408f402380ca0d6c01180b3017a070a011c023024e070419b41278d3a019437986fd20b9034e3d482f8814f1bcc37e8db918b9019601186ff0de6153c6e9833680471bfc37980230a9e04fc2b4939b0d2d008e8f886f30dfe008c06885650a9a0d6c09081870dfa099c08d81731e3a01f40938e97009e15bc7a481c301a60fbc86680d901c23d040008f3d033e0aa401781751e8e35bc2f3812905123ce4124877b22aa45a48da806508aa029c2618f4482533cf402782671e6a0a5c11b88030ab63d3a093c11b06b605cc8b58f2680471ae41ad812902761d648f8843b0e8e1a4c175939b099e008c2a685c3018e049c0b4443b802e007c02b843a804704ec0b3802324251d6637f86f327e91d1e6f8911f217919661209336832347c40c844ffa62e479a279c54f0a9a1962201c177021e1d1a0c8c1910d390dbe6e082010b510cee2908177090a4b9c8c842c78a5605dc24282c6832314ec090835b03210b1e27f834083232dfc5658bd106da03e60bb875881a30d6c379826701f204a41b7832b017a03440c88a69156647c477e8b7883230d6c09080f902520dbc05e80d123e21de205ec13b0d72016c02e80bd099e0dec349885481a303e409486f30dfe15942b7854d0382031c37986fd01a20a1444d40d181f204a437f86f30aca15342b781c106de03441ad812123e2170c0c882c705ae0a8c37f86f30ade0584094818702760bec0a187af09ee13cc1b2879f0f8e0cec79d8f731d5e3f542018fba8f8f3db47508f811d3e08c4876479f9f0a0cec7e944f39f12400c7a88f771fb63afc7e8840381a600c41188964858f1bcc37e82c909e5064607c81290de61bfc2b2856f0a9a07041b791f10b8604ec35c81690f8e049c2679359058e100a093c127003a0efc03a412782760d6c0c8812700da010c98b821f063e178c3cf47c78382031a068c0f906de1bcc37f856f038215942a6812901a247c42e14191a5c206422e1c35b02ba4bec2e185e306f6448416390bd05d625f491f82968b87057409d86f90dd64d4495393050b8625f491f8449052d034607c836f0de604841ad86ff0ade159409481871bee1ea406847af8de64d8a068c13b02863c7c78d8f6300fa06745c3913720e203442f1837b1e7e0a8c16580d521f211647b540d182763c6c02881431ea2034474c81611e95034639380d3000e262c7ac8f6b00ba3da41f88f7501a23cfa1b7c0f906b60484382836e8f532afc0878ba089fb2ac40878b5486df1bcc09483770dfe15bc2b2853b030e0dbc5bf8b2b157e2ee416f929b0d56440c08087a886df13f43d7836125360dbc7c447af96ba2ac40bb8f891f0e1d640ae87a9821e37dca0c44fd89fa05746fb877997a22b2c392cbcd06da1c2227ecf8702ee2f4221dc11f02d1064635c911b0cf905ce0b98725125505d6219817482e704140838ab681f31bfc37985650dfe1bcc2b7812106b64cec2a781870a761de437986fd04ce0b040e1837b0192037406c80e10322230c4a28ba9020a1d640b9877d1bee3d8c74c8f1500023cfc5d0802f0552121407c84fd087605d622981748efb47c408d47598a42064c3ae87592126427c48441918a9e4cec0c382e10f52046c3be8f6300023c7c9b08191214a10ec8268c288f5337dc08082e10aae4d8440c8c7b01fa440a3bcc12106b62c0449c8abf214247c457b4709a392439234ec6ff0de615921bac937020e041457a41218de61bfc92886ff092a12cc09041cda6562afa090c35b039a472c09086b50d720dd45848bad18a62c8c36a903486eb1ebc94b83750daa1ca455f437586ea2b2c6e18bcc86eb149c6c48b1d09ae5062090d1cb06b6073424a86ff0242144c29d87090f5e4a5c24a83750d3a2c2455f8af70a4e1b54739469d8d3a2eb43d48c528d3b1ca436a85270fae1ecc40988491b862f345d090bf281a43ac38692a90276150c62f8a150d5208e611c86c086eb071c34e811b0efa34a41ba897718a6137c3bc469d9612)) (q (ReplayFast.packedGroup 6 0x305c3698bff0a22144c200817f09f636bc0e480d901c2340c2af808914ed13ee3688c170c3a1acc36f86690e0e36d453b8adb011207dc27d46cf8da62ffc24a86d317fe1b3c29791cb0f691b3e5fe8c1117e20ea43698bff0d661b7c33486cf06b60d1453b8adb0a2e02240fb840109f51b3e5fe8c1117e20ea464f86d1182e187436782191c3e1ed65fe8c1117e20ea464f86d1182e1acc3678c1925521ed460a8581266e1ad472247c9821e2b6a3e3cbfb25ca303a3dac6dd0cd238342e9915c8f631a5439fc0570e7d1ebe31187008f3f189c826477d820a454a3b5c52f04310176278842480af1dac02e805707f91de6369936681770b7c05d476d8c2e15cc834476b9d82232a3acc7070cad1d3e29a85648e8f14d4700472f84b641da2e6c6910d0e1a3434985cd2312382a302c6050c160b149dd47298afe075c2d345f5a292389c2fa4725808a01d2353d0b1148d0ece37484ba8407011c0eb86a700ea02dc1019046801b3af400683b28e3f01ec0408efe8e370d6c1a8470988a610cc23c8d9501151bf631492708def407425c46afa5a64d6a353c1d707ea4dc432a820320a5127632084b68937127424d802a8407011c104857904051a7626584950aa91a5e317904c8ceb430c32a465d88b211fa2f9c047041103ce079923e8bdb15bc0d785648bd701042358d9e8b87012c104459b8daa2ee22b4c6230b12094c303455f86b60954593455b8d3e14ac0878b1689ff11ac9bf44fd80fa2742163c57303ea0b1a279c5870b121902271c4ff20ad12869e389d888772c344da81f303ea293a21bd073170d0dee28282f486df26fc4e384d71379067e316819e86cb09549c24341a306149c6f041e18c320b440f981e086330c6461a861b15350c6630c861715050c1e5508a9b0c2a324a164c1eb0f090b1e2ea859a83d3094c2c481e8855b0c641c1423982ee02ca0cbc6d30daa2ae20c8c1770f0d05ce34d8daa81f3005c79080f9163504860da818681f30d6c79080171772005c0908f2118f64d8400b8f21021e03e463240b386c202ca030c10523221d3c2718060821b042438440bb8d56454a00bc191021a02ec11c91910f2e1d7c0b9801702421c6c85c8e57189105ce1568017021a08e405d812123221e64429819702ee05cc63481d5142d065e0cb810d017608e417082ad002e048407e915302e62bcc6344197821a02ec11c91910f1e0b843cb875f213e1b5400b86ff0a4242940cb80831a4a0b1c21b8d7d18a50b1e08680170dfe34943b186ff0dfa113a156c0171906043411c80bb002e04848c887970f321d7c429827d055a42e463442ad821a02ec11c91910f1e458c15686110c2e005c09086f3059205dc63582c7184d0b266c88241266e322a163c63d28250ab6086823905c21b5405d801702420ab495691530a4203f2156c5dd214a1c6c66c91cc8513066415491fd227644ba124c699202108e600b823906b62eb211cc35b0322043435d8728846f0cdc79341918dfe3492086c35b021a2afa0bad06d217104360908b0101761bcc37e90b90ebe1edc9cf8aca81a3135c87240cd81ba103a00fc01f15ae17844d740bb81f2005c05d80cd1612135c57b40cd81f2005c3b580bb02422c0405d8acb0242034405d80f915ee005c57c8267114e26d4086817703221b148b9884910a2214c1b183650eb61ffc40b87b9032a35f42af8387019a05d20c8c0bb0bba176458881731629051e970802b0b12454208fc6990bb636aa05dc10f01f22f3406881010d32005c09086ff09761c6c087819118a602ec08f817718864f9450440bb820202ec37f84bb09fa040437f84bb021e285408086ff0976041437b8121002e040406881470dfe12ec087819118a608dc09d8121002e1bf411c81f50d0108e63c2879910a608e424186650a861b042ee85d918a908e63c2878f213e05dc85382410e362074280853b080217b482b860b0cb906460878121002e1bfc08084bb0e36034434c81912192212412486fd01a21b5409080170dfe040425d871b032243ac0f591e90d324324424810f281a047c0bb8c450d5208e4504419183220a346594249802e282c0b98c4d03ab1aa42ec86c083231bfc08084bb002e491c32e861328121d8a0b9c6fd2285051e08781210dfe040425d8c4903aa0344124810b0242005c37f810109761c6c34c826702ee047c0b9828902ee051c1b185db0bc206443c287970f221d7c40b87b30c1a11d41c380cd0e5d06460bb814706c60b8437986fd055a428c33281910f664e7a0c8c7a10ffe0d0c0c88500855b0b84424885110a61d6c3d088170f7218341a18475070e074c01c417385c21b146c1884910a607ac3ad87a10f7218341a18387010605ca124c10f002e1bfc08084bb18a5075635d80170dfe040425d92a8832317b44304147a6fa0e0a08fc6d5281a43ac37188fd059a07ac3b08241052e020c30640d186b6040437f84bb0f5102ee37f810109760d6c3d480170176040435d86ff01a212ec4bc40d1817603440878aca81a3048405d86ff01a103e637f91be81a3040425d8bc90e4a2b0a05dc36125360d8417286d50d56040435d8699002e048437f826709761c6c05d87910f421f5c19f834119020e0c18487b50f62048c0a38b870f3a1d141839155055a075412385eb0cea120c25080d10bb208bc6448b070a86) (q (ReplayFast.packedGroup 6 0x2bf606d822885b7415416d4a839506470257cc52b0a4e2bb2559c62523ae15f457e4aa18da2326253fd07d07e9257e29689f88e531b4451c42db84460aec14c400592be001416d819f15421c1c31284990e5204f48a3854d14d51b0e53f85d918ea317c361897e94ff285449086c3143d0b6e4af8625000a26c43838bd724e20b6c85a85c126192526320923a8edf00643b785a8923727a448cc5d917d52406609861514e51dbe9a986a30b421a3c34486831201029e24680a68ecf1b443eb94070c2a29fa146c7070c4a1a8c4a2926f0a6e42d43b3846b14d6491c14682188ecf41647658291034d10fe34c85e10bae265c21f8a0082b33494298815909991ca635186d70af64c12196c84d0b410b5664385d914510016550895f0c4a1aec002872923ae1a3c344868305aa2be470242d585aa1a8c1964729954200141bcc94901cb03942ec83791642139448c437989ae246a002cab3164600120acc1bb25c500164af8ab3000a2a848c9862505aa1ca409d86b90d4616842e0868f0d1215f42bf9057084e1d9c0cf801704021dbc0ac885501de4c640dd83791006194a3b3c6b90ece0ffa591c3c107e91dbe9df876f016e025a3b7d3bf20aa430c82980c10ede0a720accddb026603fc1ff81b500de356c101815910063c9414e4b21989a17645054b0d98be176450a4b0794f6135c57244d9979a13645654afd888e0adc6958dfe851f025487a9332800b0a3c8eb86830d121a3c2e093cf0d460ffc1fa87ad000a1d9a147d1d70d061a2434785c1279e4a0c16a86a307fe0fd410181590ece0014147865508de4c6256bcc0317ee3ea456b4af981da045c02685a895eb13845114af3a582143a578d21d05392b4e41b9150923f4d4c2d0868f0afe127248bc9170bb217844a74917922e175c48f4ac39bf64302560c2b7256e111a55cd35323c216842bf864095672a8455944e38afa138a394d31d0e5242f255bc2bb277d288e2f085d714452ace99491c688bb02e422e4aa1a16a257a04cc09907fd2a0e10183fa94d3185c9c143c985ce0f22523c52f0e010f261e4885492bf257c4df4a2b8c26419a512c6291006196a4e9c4d713a6323a507c5d30bba12a426b8a0e94434154823829893e314b460e49d38bb228324dfc9bf13a519a63348a2093df292454384771521274e51889d18bb232424dfc5d30bba28d2334c5d918f9120607285d90ba6120448e446588ca19a444dc465113627ba4c5c611133125e6347851092ef1a9434a86e909710c8635286d9091e1a520acc32102b20ca24b9c093088d1d8e3b18ae892e30dc41b980c692cb0c8419283711a1d258e07c829e8deb1bd4376865a92bf4bbc10d494b8a7212cc29c8491126f190425d46cf926e1b3c60645c38532170c14e49498d760cdc10b421b843617842ed8a3083f707ec58c49458e0e504a49bc6cf0c262fa2495c13d022d24561a487d6921b1c1c91c87718ee2159246cc70711b1242684d856e91b3189c46c92b88ca71bec37886529203116c25c43c38c860f0c2e5438b891e0e2a092c107024914962968f2c828f1b5c0a3436b8c360daa1c5c6a50db20e2a291c5250a46307247ec6d1192923de1e293da91e70d6c9b948ed8a4e2b4a473c51d090a435c8c848db84fa306246cc3270b911e76295852717e50a9e2a4887c83171ad40c5427d854e09f459e8b8b177a0e0c05987b302ee1e445ff8e11020243bc56d45c98e0e122213ecb3d0d56236434c84fb171630445fe8bbd255214ac46d87870f461e9c425879d0dc609f49ba8611182a083c60b86b50b91236e0b78177267e2ffa46ccb3d054e4a6c5de48d7a7624be2465c10f22a523163238649018d0a9e4628b2d118a0a9c5bb48c597160d8459e48c3853a41942e148b589f62b5c0438a729153149c18a48a18202381244dc5d918151ff63fe8500910715d465048778a4e2cda439c52d0a4e2f9a436c0b7209521ae05c80c303851bde37b886b086610c4786486b9fce10e478746f79e223fd421a8fe880af015c37b486380ae496a430c05710e5126e02b849a8d5f015c357449d80ae1272279c05709e5051e02b814688b7015c22d444980ae11223b7c0570edd190602b8640833f015c0cf432780ae0c9a1a7c057069d0c0602b830081c7015c071458380ae160a161c0570585050602b81408cfb015c33e485b80ae501242cc05727f1215e02b930e909b015c6e0484580ae4a8241fc0571ee920de02b92e0903b015c949481380ae4a723e7c0570f9d203602b90229017015c736480780ae4092401c0571b711f4e02b8d768f9b015c66547cb80ae4172063c057018d00ae02b802a8f93015c80e47b58c3207dc2ad46cf8c2e18445f642458a6e189c95c856f08260914222801d20c51ace30c861114e919a62ee85d313e117d620285f4867b15d42028485075214a44b98dab204e49e435e833c89f713ec36885c1182d13ee3698bff20361b4460b86d317fe422c27d450580ae4eb40c08de5083a18741a683010c12332c0478d6889f72ff460886d317fe1b3c282849509f514165f883a90da2305c3698bff0d661bfc28285070cd218e612a90e10081141637f86d1182e1acc36f866d0dba0d5456d8255021e29dc282910489f72ff45f883a90da2305c35984fb0c7219a653b80891a06027402487c91a8113ee3598c9f0da2) (ReplayFast.packedGroup 6 0x11c423781e7272a132a3edc70713621f2c237856720260ff23d5c099003e005c00289bf09eb03143148643078619546eb822109ea029221ec43d25e24dec93d451582fe1eac28a869326611eae0bf85168eaf1d5c30989e30bb22f6a10bc803050620420bdc35b004e00644228813049a05ec06340e58a4e2b2c7d48bcc802f026400b8629003e00143ee819f00321eac3ed87f7000a1aec1998629002e067c00c87ab01ca085a3fbc01f01321f740cf8135002e001431480190f561aec3fb82ef1062072471980ef017920c61778135018205ec998864b20ae195491a85a48fef001400f80990c52005c3ee819f00321eac35d832f0fee07242c18fa28fef001400f8099002e1aec19787dd033e42cc31480190f560894060864b0b060ddc7e48fdf1ffe16bc65647aba166086c94193b10f56393a3eec01f25de26fa3edc70714d5174629589f085ab0b544ea85d313ad0b562ee85d9175d026604c82d50ba21c1c7128625264626c23cecc5b09be25ea334cc5f09be25fa16ac2d50cd217423b7c00516da174c5b747678ba617744f04669a3ae38142bf88312325175e62f84d7190d0b5616a80990b050b5604c89bf05aa149c2eb86688dbf2d8426b8b4e8cd34a2c002929f1b121d9c4a88aa08baf2acc14793ce8ba302644df428f80960a3a2c1c2d509ae2c32254ca0f0d76274c25486688a8b4f3c87a84468a4b4b2c576852915bd14265b384d716a9128e293852d1681120e295852716951196296852713f910fe30a8c94887b1b445b943b3a5d22a1c30a8c56813342d404c43498a5614b459f421b8d6a448a04cc09904360d242ee85270a5a2a4446c8a7c8693149c296899311b2263a10dc01f043617741a483b30fb6499c3c887b3230214b45e043b38fee23641c2c5270a56312a1a4c0050a561484296838516b238e45a1421b84360d2429585210a5a283450c8e3913fd0d2600f8349076610f429689a4887b1aac28c86df03ee220c251895e876714b4501434991b21fdc29585271415086e00f80050a5614b41c287f71375026604c81fb0692086c1d985dd003e23643fb8a911f522a1a1d9c98b1329086e00f86150c3223643fb8c7f1f52315a04cc0990436177454e421b800a086c355801f132a261c4cc850905be1b442419035214a2644082891124621ba42c1421b800a295c2ee898881331aec002832f040a007c34c821b013211941d985dd1622499c0f887991b9a1b8a1d9c0050d760cbc10d801f0132119421e89ad145a0b7c36890a5206a041450683b3123910f600286bb065e086c00f843f0132119410286990a4a2c644d286d1158e02243ee8f070b2610f42008405135215144d3876f0f39151626b8d570d4d149604381f71b99119610280050a4a17749e28465168514964cf89c1137607dc232c0891e0d10fe10285450f3210fc35590670da2373458c81f70ba110fe232801e8437007c34c843f0fae1c5c3d990930a4a1fdc10d85d70bba499c8c08ac48baf26d404382df214a043c506421b8436175c1c247f7a6de38e453f4525800a419c355852513911e7634c87d7010e2124489903b13561d1c6fb885f257d0ece16f80050d321c5c84982f502020ecc2c1476f800a160c2e6c6e91a49160e352848d078a0f5c2a185cd026a160a1bdc2df021e0ea41bd45d78da200142eb85dd278a156c55645d7933e1fdc4e04465840a001404c84650a4b00142ee93c50b2e2ab2232c99f138226ec0fb80891e1110fe368926311f90e1600290dd1699086e0028b6b0bba271200fcb2f003e0e1427d879d165e10fc314821b08ca2dec48d852d0a4a184c3b785350bad1dbe5bd82df0d564c9448f921b122d149659789f30bb2304a232c62915722dfc48b8b7b264a1aac9bc443f95ae10fc2968385165e246a21fcad708ca1e7421f85350a4a0e1453684fb0baf1a6438b923121261a3c60d8c88887f0e1421f85d913e60e1456b88730a4a0b7c536879d087e13ec34c90a5221e040424184b68a4b0e1421f85d91645119621f85d3165e226a21fc38509f61e7459780051672304c48082df087e189456b8beb0a5a4294082891f129d10fe5398b3909f6302c45a851911050e16597801f0bae17843ce8b2f000a0e14314843f0a6a086c859935316fe1dbc3e48a33138628044a486d10d56184c296891709ce419a21fcb2f08ca10fc57a85d70bc200145118a331386280429386d10d5628aa21fc62915850e16597821b070a2dfc29283ed07ce175c2f08a330da210fa292cb2f04360e144f68b7f0d56175c2f08b2f1466265c50086d10c2a14925bfc7070c4a49bc82690f523250e1659789ed0d560e123b3c69921461d9c4244ad799b21e721c2c5d70bc2288c51989970da20e124f6c5d70bc200144e1479d965e27b43ce8c0693db2cbc00f479d93da13ec597879d15ae17645bd89f305be236481a861313d12b5e4f6879d09f62cbc0028b3918260b7c46c90350c262faa3cec9ed165e1e7238cc52b021e1c624f6cb2f003e2cbc6038b2f000a17842eb84db216e270a45acb39116a302a3cec01f180e1e747d489ed15ad2dee00289b90bb22ce25bcc57927692dde06c829c94db2ddc536861314e92dde30a861b17d9238e47189c8965f42d410d48e391c626d2578caf105312cb6383926e964700144dc4b218d560b7c08484df2205)))) (q (q (ReplayFast.packedGroup 6 0x21243c88c330a36280a0f6c6ab002e1b044248791163243bc0808e05044e10f418b41cd839a0054355801716320b7c8a98101021e37dc5e541cd802a2f4c355801716320b7c23b915311422f2a072c66f095d007e9b682e30402015a00ac1ed01ca005c00a801f0d561b0442987b910921e449bd81cd0705007e66c86ab0d82214c3dc870c802b07b400a801f048a005c2bb8615070a293a2bbccd90da20c5c1c28af8803f336412286ab002e1b443bf83150c2a2a2a00ac1ed002a1b6c351801701f2069c00f8577070a2c222bbc01703da005435d801f09ae4c2a291c50f092a4f7a1c2c6ab12bd007e66c8af7280207ac9e7401583da005412286ab002e1b0442487910da233641c2831503f64dec1d940158d56039400b86c110a61ee400f8383195600540e6401f851a07b431385230a6e1ce42e487070e6a4ae433f920100423c040e0865724da007c0bd81848a47005c0f686ab0d8221243c88cd9070a148c2bb861126f62c422bbccd9070a210a291c0170da20c5c3088c5a870b2be400a8384848b1c1c39a824481cb07b431380e50b921c1c19392b881cb07b466c80e517a907b635580170d8221243c881ed23e2148c489937b15d1148e35586c110921a64a038c2484df368c95e41ed8da2005c48881ed04de2c1c92c831684df123435580170d8221243c8869904de245444d8393a8020a560f5919283db244436886ab051a050c00b86c11092213c4238791104e148c92c8393062e184c14a940121de07ac01e92af26f607b2291c28d094a148a292c8a121dd148e36880170d561b044248791091a09bc5858316894b067c0898e0487271aac36088490f221b441c988e1062e149400a90ef094a312a1c9c6d109ae209418b8525002a148a14acadd09ae2b7a137c51918ce20d20f6c2df0f361b4446789f9183e240408181ed0aee09bc2db83930529244635d832f1221244e36889129237184c52e49138c2614a418b489b802e226a480cc1f042227e244dca4b062d139e1ad84e70c81220e171894a905b0d6c273477d8da22402273c2ed04a241dc4088008851b244c14684e7127a137c2728b5123e22d8a273c28d13060a34355801711361b02146c28d127e0a3448984df16aa244c27284e7051a005c8f88cd90da22cdc2518b410c260c5435484f516c10a3636880170d560a34416877d1106185418a852b12d1220e35580170d8221243c8892726f6248a421c6ab0da20c52416c28d0da2005c4a7848d19b220b48858316905b18543098924851b1aac36880170d321df44a891f1125a1b04424882d1236501c308892f051a24ca416c6ab0d82214c3dc88490f421e44a0090ef03d600544b086a30c5a220c9bd89550a6e03e479487391281005635586c110921e448779401007a211c3cd82df061620b436886990c2215d46c5900b03de4f2c18b88430206148400a492d8d5624b44a3895f85be232a4a8c6bb0662071c00b8fa48efb244c00b894f09be2bdc355877c929f47c448984e509be1aac00b894f0efa2bb24a7c91309ca1aac36880170d8221243c88d250a3214e418b861321e62b7a3bec2df0ef9252635586c110921e448df90ee913721243c8889a9263315c508851b83ea3222115c6ab1912146c11592a492374f2c4984917a0c6143a489c6bb066a244600b8ffc846308c47eb47658a4e3eaa0fec76503f9241630a861314a1240630a8e2c916b2e4452f489ba1e62c62271c57909c5220e34f940684fb1aec13e465d81aa197209cc661027118e61ad863890b3153c98448318afa475a38fc07d0e3d204e29589048fef1a7c91b439d8daa0e723eec6d11b490a6e34d829a869f149c5ef4347868e0d3a0e5c5dd03950f6e15d83da83371b440cd41398dba04e2169c53305a51f6e3838dbe8f57188c8ec426f8d3e09ba3abc6d521d5151e29485468e731c1c8de46c389b6139c4b445a38a4e313a2c1c52b0a422d2204cc02b018e06fc04c45458a4e14b461644f5878a1ad4246831d1c09049634c8125274d136637786f3053112d60dd8e4a88fb428c8d88849059a1d6c4b782a088a326ac26b89a687f32aac26b8aa8878714ac72a43798a5614b456e42278a5648620b6cb5f169a3ea4556409982da03b40b5401f86b638ca00bc099002e18a400f87dd123e464c11380b107fd0ace03683fe844f196c0f3c6f11a4902ae35586a916d1005e00b80b9016e026400f82d90caa4bbc325401783ce026400f80170156089c46c83790952067c8eb83c10e71089e0028017018a02ac04c8629253e079c1139409279e0a341598545096a136420a86c2856737fc32d86f10889089e4df80ab800a005c062801f078608842c280aa83cf001400b80c3013218a400f84f503ce1f6c2c141e7803e02643d5819f0032025c0028017018a13d411380c30c520df422886bb065e079c2ab870713621f2c237846b1e263fe47f78ff71f923fec7ef807b019e10cc02a82b308f9079e0028099003e005c0f382cd0f56067c00c809709ea168c26c911707820fe22d1c00501324a7c85188530f7249641ad8bb71b120e1c3ab44d9800a026494f86bb2146214c3dc845d065e0b3406280c306fa168c0f5838709b1168e0cf8027003242cc2d1885910264e54004816683cf02643d5819f0032025c01390b3000a005c062862901860df46598655053a) (q (ReplayFast.packedGroup 6 0xad2384c0cf0e11099602482649283123424e493f973a184c5c6493da06a317a3bbc21d06511afe34786890eed042608486be87770ba41dd44bf897e4fc2498c13b09c524b608786bfa1c6366435f40df81be0a82493cadf09c22b32492c1bf03820502491c26d10061952132c4cd045202dc132442d8e0e10b248dd055259924565e6918115151b0e3618bfd09be254a092c4df0249244e26d84aa9223185c30c898e85ab005c2fd82d4916b22d45c8891a920b491c00b49018c3a18f44d848f5932a186c4ff4463834a118a2e5c63d266e16f49d890430b951ec636b87b0833718c40cd43f98a5a0fe2202c96b080a256a470ca050112266a46fc8110309235e8328d4a91971394990489b91be30ea441c4df1285213631482d70cad210e0f983f88edb0ea43b6420b9c22082a412c5210a5628223e3c84d23ad1f162e080168eff0b348fa44a5894a1f1a386c69b170516ce20285b28e1708d42b746df8f5601240ef45b193d616c2180c02b08460c02337c66307f118ae2b985b48b6f14ac3bf41ed8a5607b219fc7870b6e0cfa2fdc63d0b024aca2dbc24102de0c122d8cc370c362a722d1c6d318f50c8639f83208b07030412f857686fb0d441be857786a206cc83b454582d6131c1fb45138936144a1e9cea707a63e6a1cfc6850d060e7a292cbf51626300226ec4dd0c2e186453c44cda2ca0a62252c4a5099a316226eca870c363072266c3a3074e30d2252c3a5074e308a251c6212099122e30c8958887b1b5c5c2442d8db2291a1e9c3d31f39104e2908527184d0fe634d88f4854f0a9c7534183804e14c4211818287e7106c67f43f18daa2eca1f7d29f0d810a5e14b82a10c461f121f3c397099d0f761ee84cc87bf15f47cb432587be0c941f983e707da3b0a0a2c14509163d4a1f5c6d70b0218ea1efc32507be0fa41f08ece87bf3b1c1f7900687bb030c5c743cf89661bec2d34325864a0f3c1f183e51da10f3e76683eb202d0dbe31e88d7266d0d263108539089905267e481491ee10c96804900507e23b12153c2a71f410c3e018802f00010b8e1ef82e323c63ae2171cfe5079e3ad2153c3e51f350a6e7f98fcf0b624002146d31b064909be35c813b054d08ae4268ad2844f17ec360420ba6da14e43159339089e012c02b82e3012a02e4216908c83db1484624419f8a422c020b9c52b0a422baa01ec4132571005601e801516e505b62a48d57092a09ba01ec03d02e600540b6820b069105b601e8173002a005c0b68245120a07b20b6c03d051a05b431287070dfa26c45eb885905b2067c3e580c7026a2cd20b9d1f1007905b600a803d02da47c40b9820b8e6a160a0b9c015007a05b48f8834882db005c00a816d0da205cc3088b6c83db1b440b9c3150cce2ac481a8b5482db005400b803d0da205b4308801516d905b65589217049100f601e80150906149c290901b16ad00f60b681ed007a00540b98aab16961aec77e92830dbe0dbc0ea88490f224f3c0f5928c82e707b40b6803d0da2005c0b9820b1f560c5426b928309b9082e00a861514a611dc51e417383da05b401e8015051a005c35d80f9122225d41fc84d72506137419786c110921e449e791d7033e07ac34786910d0604d41ff8785099a01bc7d28b1f266207220b6c1ed002a1b4400b86bb02da05cc1fc8611061e0dba0b6c1ed002a1b4400b86990d8a21243eb861102d907b666c803d802a128c01e81ed002a14220f6c017002a00f43688fab0c262cfc5a08477154d00f600b80150da200f448288a10d321fa43af8249154e387451e403d851a129400a84a3007905ce1058b4c807b005401e86d1002e07b47d5816d07f205cc1878249094e26f20f6c015007a005c3688ab1091a0f74124403d8c22184c5a14015802a2c6400b9401007a07c435582df22a610f40878a10807b005458c82df002e1aac01e91530202089c08781ec844f005458c86ab002e1b044248791191207ac16f915302021494113854526da4dec2d14227802a00f42928b190d56005c360884b05be454c08088490f2232240f5822b0536089c13a80171609089e3078a9308ee089c544429b802a00f458c86ab002e1b0416f9153020221243c883170536499c2bb937b142115de3558015002e1b044248791163200f416f915302020c5c14d92670da6286c00a8b1905be005c3558381990a454a14dca93151a11dc7088a8884571a645338bd308ee2f2c9b68bc3266a1de47088bce83db37dc54441cd8d822124425881b053500f60e68267002a1aac146801716320b7c292858d0d46220c0f691530aee14dc01e87390c9d00f635586c110a61ee4423879b10921e843c8940105be454c01e8361067e0e04115870a8aef1aac00a801703da1b0442987b910921d6c58c940103d60b7c8a9828d039a1494441862f021e313c1c18b0506be0d841668b9d06b60a84041860d02de467434893e283db0a3400a81cd1632149444182df0d56005c0f64525802a2c6416f81cd0d56005c360915310921e44292810f1261063e3c3818f21911496355801716320b7c8a9810123c107b64658bca839b073400b8015163250040f586ab0d8221243c886bb03da10f49bd8b05268e4abc166832f142208947d9443d802a005c58c86ab0d8221243c88524844f169c34784b683db00540f68261002a005c58c86ab0d82) (ReplayFast.packedGroup 6 0x2ac30b921103f20052055c0ab0bba185c01181eb0bf200541b789ae815714b430b802303d619ba011c0ab2326008c61b410b85da0c6a055c0ab021647c48c9801700460982085c0ab0046464c0858ae1024a05c418b81ef02ea256c01191930d3232ac1f88f79190505d60f7802323262b8454e80892366040425d86fb1c2212ec63986f10da621949304171815604948c980230b62256c5d988a126c2406c639410b815602ce30e87070e9e0c9c3a340ab8156008c8c985d10216005c059410b8156008c8c9824a815702ac8c980230d0102ae0559193004617440858005016502ae8c9802301561a02084c2e705e102ae0558109024a09bc30d80232326316c54e8c730396100c5d94125a326008c588410b96222db416f8c5b206a1b4c2c28c728167316c4a88b10815704240a181ef0046464c30d80ab129e049458881750d560b540858b9901661c3a085d22302960b3425491b08167042c16f86ab06c202cc18482ad0f2605c490381d1045e07f43a242d58d763bf429285fb095105d65a6847716bd04965888c5b08ee043c05d8b5e8157183c055812501f2008c8c986bb021a09940ba92dd0f1e1e643c8916310a61ecc1858f291732450416a88da861724045b485d9138105d65568abb06c20c2c0ba8afa86171c1c3b5864d06ee34ea132cb11021e316a092c02323262a72055c02323260494132810f0176295c480858501560c2c8a982e1164909963078023232613745a680f90d561b0442488530f421ee4794810d17310496307802323262ab452486ab01f21b0442488530f421ee47948abb021b488c18580210ed5042601191930ba21aec4b0811b021200141988d39024a04341324125800a049478b92b50d7a2d349d3893a824b2bbc0928932821b464c011896102361aec0848005066234dc0f785d10c1e186c1b3836901f21dac1858c7318b625ec5d9879d02190c2e18587ab0d2200744ac436992522a1c5908a5686cf2bbc4998aad1492137c35580f908f908de0e382368213464c01185d102122c42132c1c71e4d07be8c9802317b1063e07c835c820709948bc4061875212ba011c10300460d9c030836927ca119418b4061831e184461e810300c2464c4ad85b080c3063c1b3810300460184002838127ca11940f74381800a2ad441a8adf0daa0c547d586a909ca2b8c47b892e80c3063c3088c3d031e0d9c081836900c214c45ca8c2911424d82030c18f02062e54618806118520dee8df936080c3063c5ca86d702061a940118005091e060c1bd90bb08f617ec49b8bf112ba0184503437b85c20e021b4c18f15d10d9e8f881038206063c3b14103a2ae008c0c7810315d200141b393e50492043c4fc43678c2230f2081d1570205072e173830a8207063c01180052326072c173830b0b62040c1c78249021e29e2081c10313490c2e0ef87ab1bd6365c911885b003206cc0c293d70bd6152c2108978839700140e58ae90492043c61241cb800a2ba44b48659140e2e5485d81ca85e3365c77d9222839b043c17c859522e1063e296802305e20b9c002818f06ce185c34c81cd074a2b6c18583150cca1aa458a901b07360fac580853b20722c62185c6d320362c020c7c023000a063c002861727ca0c2a1b3c61700460c5e00281ee85e30bc4011852d0c2e4f9400282490202381430b8005061707341d48a1485e3008c0028617157e063c29686d50d321b8c3b0901b1c0a2c0408090b883df2284124418f8c2e0de44aa81cc8207177452189750ec9008e08180230bba2d1c4af8ae8820714b430b80230bba4f9435d832f1562390c18b4023802a040c01185d30bb628042fd89e88047040c4dd86ab13b6005434c86c110921e443d08023134a0e3c8f7937b131e27e44ad818f1399008e08189bb13b600548c988f5134a0e144ad80231399040e00a81030ba6176c8c989b503de0dec50a89bf2036172a0fcc901137d07be4dc85fb1385040e29683670c2e0da490881ef03f2073412483a90742040417889c90d560c5c36086d30daa211c3cd830b020628547088df7142d0da61b38015136e14b430b838f062e0dec4c686d513ba256c4e543678a5a185c0e683a9133e269c18b86d3203626a2081c6ab0d82214c3dc88490f221d6c0818b051b0a0e0c389871106d20d9c3c6875502f244bc3064927987217ec5f841cd8d320734331866121a50dee296861706f523de49384d711ee2b724c3c1290491260e6ad83f692eb186430b8a4292a3043c124c2490cc219b48a9431b8b120c6a0c1c48f030516163838950877716141dd43f38b0e0fca4b7c491218100b636c86d720fa00b436d82bd16a50cf6369833c82b312340ac46058dae18123fec5210ff909e637082788c9b14bc326485b81b6216a4b5cab70651257e0fa9400870b185c4fc838513751d960f9866e84c32a0461b88fd190609843b28317062a13842728b6d0d5230444af897a92d3185c5038b95184a07d4170810f214e454c0b78177267e17ba4afc8f71921256e12a87ab0dbe006400e8e1112b21a4446f8dea92b301042f5842492ab0ea457b466f827219bc18a410998b625ec3ce810886df16041b7495387520e945fe49118752167a47ac91111e922b626e84df09172a1424588ac92a314bc928494f8c2e137430d8a9108ee29224a3c6b9027a12649714943827a))) (q (ReplayFast.packedGroup 6 0x159437d890d17ae159c187856725721c1c3a785650a5e017c02c86fb00460334284822f021a2f5c48680370cb61bfc2ab8001023648fc415814f047a0134984802501e2026491a80150c860cec829831e806f155c032830f000300047ab81451ec23d9474d80371eb62f945f68407243e0c0a187c63f0e2a132a15fc0011ece3d8c74c8f691ebe16fc18780170866462c31e8918845f4ae402f856700b20afc011410d8e0e1d3c02f8adb021e2ff202cc705021a017c2b38059057e2b6202cc10d00be1c1c3a785670772017c60c92b900b20e8c61f40598e0e15942978c7b0e0e1d3c086805f0aca159c02c8519045e1fcc9a783b997f60afe0668324845f07ac8fb410d80be1c1c2b2852f0a321bfc37d874f257218c48c98705094a08bc61a8b0f18e23164242810f226a12bc8ac80830fde1fcc54d829f10521d8412090b920662ec40868c92845f159c95c87070e9e159402f91930e0a08bc252852f0c620afc4d98aff15ce177c2fa8b19124a0cdc2d842bfa5721c1c3a7856500be464c382822f094a14bc28c86ff0df618c415f85df03ea0ee215fca051426287408788e7090a44d403089d9010623843f781df053e20a42fb8a36845f2b6460789f509f62fbc5fd861703ea156a02fc56700be4c24383856525721bfc37d83f5038211bc1178803018e0b1422d422f8382337c938405f8e0e159437d92710e0e159429792b90e9e0afc1fa90430236008c166923907fe017c6ad911700364dc440c8375066e05149108f4d1e8608bc79b4037805e00dc74d42bf8ba61c1c15f856707ea0ffc23780b12612289484d45d38e0e1dc22e8c68f0d2203fa2e5c01b277916c608d8023094a0dd47a14597a792165c9e38c6d1499165e51793c7153510fe21f8a9c8b2b35a482c9074862b1b8c71483148b2339942c1c7eb0f224f2c0e6c52b039915ae34986850eed152e10081ff00551496341869112d64d42284c0d9243908be1178593145e4f3c502412f8dde04ba282c4cf0996125483a44c198321b0c28243658752204a0cfc35b0af60d9412a929907e6211440e82cb033d12f634f8b1688c3130425e906488a7114c979840a88a7114c2188840802344ac886846100224812282cc11182e2ff428292d117fd037e31480de8a0b30444a98bf089534d048ce40df8f5a037c03c448f8b060614841436b85a20daa241c7d3054111f6316924722f10d4682a931b06a111ee859802b04024f3a232c6b9106e250c015445b96ee2bc2210d3db077e19021b6c6b906d9107e08d81291ed1104e04a804b279d100e4d180c687e3189448f43c3891e1b64352856b24d50ef6351859b0b464b24173857b09610ee62528fb6874328ec2ea8c9a873b1a6c53443858a4e289a1c0c53b07390dee0bb935e86db0bac9ae4369827e19f21b3c41f07790d861738d96869f30fc1d48c64868f0794266433f8a5a104a198c8c51ccd0c6e36b87ae862f024c34b430ba49648fa16ad3ef0c16191c98f42858182030c325427d8d261aba130c41b0b0e4b7a11cc1d108b5084e9168e6704b600aa0e8c029256102ee4658883172d02ae30c8842810f074400a80ab047218f40a589450bf600540558581042602ec2ed84fb167a2b6c53b883b010d08e605d85d301562c5446c8c8708ee336462f41fd859a2cb20e8c0bb0bb6163413e80150bf602ac05d801503a207f42e9876704c22ed411c8c7484c3174c34d841d26de37d41e182610daa0cfc3d187a721261b8c2c8878484c32e6c23b8baa83fb02ec2e985db0b1a09f400a85fb16dd074605d80150bb6163413e85d30bf62c520c8c4170c11062e1ad82552446077c1f98093103a211487b885a8177062c00a80ab01761a9429c81d102964a7c36088530f720a141af8383031607f413080ab0322074400a814b253e1b0442487911666146c4f3428584aa0fcc1ad86d711e6365c1aa82fd068d0746055818b03fa09840c880bb0a7225245ae837b1655064600a862124ee1b0442987b9032209541f98b0915960d3c1c3881d059a024c2af4191a4ee1b0442487a115962c0455f8191156102ee13081fd03160054055828504aa052c1f9929f0d82212442987b905aa074405d940106da07ac184c1df05e2024c40e42d5802a052c94f82550156188434d8b0916022b2c57b8b150da612141a7857307710a160fe828503a21aac05d86c10f520db4429836113f50a161308acb16022afc11c8ab084c307f400a80ab0316049e20e85330c4212548bd90851bca06d422580910d8e050409341d189060742125c7070c421b5c31e93370cae008414281a683fb02ac00a818b03f31b5c0f7c0f9034e0084596419f84aa0df20c5c0150156062c0f78539033e293c4a48a5a833f422c0cf41ef83160054055908b03f1062e355818b24ed067e360838f1092067c0f741f983da1b04424879103de2a2c5328a4e83df0e3c80f86d316010746284892d16a9072e1c78aa283170e3c52d4171883a010431c868f0a0902ae2c680aa824b0e9c48940ab815604940b885d30bb6249c00a417584aa0d3a0b8c02303d650045a3412595d202ae01181eb0c2e005405592110bb604940b881750bf621ca0bac1710046185c0f58597002a17ec35d92a92036062a0b8c02303d6185c2fc852d0b2e484434c876f1912424c3bc85d7203631d2092c02303d6) (q (ReplayFast.packedGroup 6 0x4c3968fc6806b01ec0038f370026002c07381a51cbe0a8c4308f92800f001c01d91f1006a3dc40768fc11f92046475683e9007100ee01a8f711f823f24003855700261c9c3fc91f102323ab41f484ed006a3dc400380691f8647c426180ed247e4ae401140359f82004c01d80ef1efe0c040278ead006a32ec028403b9f823f24005803b079a0fa4033403b9f2600ec7bf8fc9000e155c009800b170e1d3483887fb0e4e13a424f803910ba3ab201cc013007100ee7e080791f963e4c11e901b0236056c7568fc708ae00ea03cc007036a485428580091f8a38f4278811b1f263f04003855702b63f1c2298eac80d3001c8f880791e16022c0348f708117048c1d88fc1000e004c26585490a9e00247bf80c91f8d01e67e38fc91f820f44003855708aa02bc067824308f100ee0038557002600ea034c0ed12f90146756801300d2032c04540079f82001c7c9403ba5221cac3f380af1081001e7e3803b1f96115c7e485590026002c0288f71000e06947bf823d035213c40e2854102b6202475691692521001e01d8fcb1f923f1c0288f7108ae156403c83cd000e004c0d08b8701921d348388fc30ff6203c39384ed0a824a4427884f91d5a3f140ad907d1f9a4bbc2e0848080a3002c0a793b280773e4c42f800b00f23e4c06e8f711f8e004c75692910e4244ac3dd8051007503760428906819310dc07540af801610bc21c82291e15022e7858c4121ea3aaa03ccfc9000e1b2c95440678e4a3ab201cc0cb12fa3c2a003c0391d5a3f1c0038f7100263f0480d92910e4244ac03c40398072022a003cfc91f8e0bdc7e48fc7000e3f0c01c801309863f2c2ac894d029e3e4a003cfc91f8e002c00380670ab23e4c7e581af029e0712003d01b1f8e00e47b880071d5a022e0398f92800f004c003907100f33e4c5c3823d1efd019e7e48fc707aa00e424f8013129a13a40a887f9000e3ab201cc3cd1f923f1c24f80130016019c66c82291e1601e41df864101161fe439380cb00723ab2045c0131bda37bc27484eb0ab2008c2308fca80f300e41fe406799b23f247e380131f820ffc80d83f520863f1421889570ab23e4c7e581af231d013e42f8f9280772e1c7bf403982b63e4a009cfc71f26050c00581c30026050c3d68f930356052475640139f82050c0058013079a0f9403c8eac80273c2c0098f93011610e4067803904ce50746a84039828629547c9401380263ab47de8f0b007210e439887d50fc620e48fe863704ce09ac7d88fcf1f72076420882c504be3f142f382b080733ef40278eac80273c2c21c803b00ce011c0228fb11e6e3f342c980af1f7a3ecc8fe80390e62004c1d640af887200ec7c9808b015e1f041d784a71f9102be21c80cf1f26050c3f18479031a155c0578f7e805f00bc3de40678286019a045c45908ae3f3c41f8fca80cf002c88b4051847a13c4286840b1f89002e160834d1d5a3f240058fc71f8201440a4921f057d01467e080670172002c05b8f93101a3ef41a68ead1f920c047e380cb18c21c84395826704e609ac3dd87e71f623ee44338d8d1f9e179c30085f11f89013e8b4831e805f4434075400b80163f1c7e585591f91002e7e38fcb08ae0c040288fc3028a3c2c7c980dd01c23ab47de802f00163f14219804f0e120b3c8c5400b81ba3ab401780e11f7a002c7e3845706020324033847923161f84758915b1072099c135822e80cf019c7e3400b9f9e0f7c03d80551f8e115c18080c9055619743f087df1f26456c39e800b09fa03740d28fbf1efe3ab47b8802f01ea022c033c4391f8101467e38fcb08ae01441878fc5072a0e8c78580d701b63ab47de82ab054a019c7e78fb90fc613fc8b4809108223f04758815687473f2c7e3845707461ccc3f3806687473f2c02883a3061e3f147e3845707be0e5418082ab054a019c7e78fb90fc613fc8b4842f0bca0b3c41c430f9f8e115c18787e322d20ee41efcfbd01c23e4a1dcc301028a3c2c18f83a39d5a0d3606e8f92863f17fc2f2430f86023f1c064847908663c2c06d8cf91f79014602882c19e16051606c8f9280cf0c047e380c908fd01467e38fcb08ae0c04064807b00ce3dc402881a50581019e7e38fcb08ae0c0406480b9016e3e4c06e840d1d5a3ef40178145102a019a0a2c1451d59013e756802f009e3ef403d8fc708ae0c0406480b708661c2423c918b04ce09ac3ef8eb11f7213f4005900d1efe0d347df42c18e7a10243ef84f108f210bc21982c086033f1c7e482f787da3f32160d0431f890afe2618fc2845f10447dc408b811609ac8178fb8828b17fc7de410d800a0e3a079c86b0582218438a80fe81cb1a249da40cd8f721d841c3877f033102660aa93490e0101960c0830080bf0bdc41087970b3a1fc407240598d46169c3738694806f1ab45ba4001845e04342b392b90e0e159402c80230a121bec02f80cd0a5e1d3c2ab8bd7121a000401b8065018e11bc15f80f30e85019635d874f2612046c19b8f4a806f11ac8b7842523ae0742000c90d0e0e159437d8bd70a5e4ae42b38001208611ac18784288003243438385650df62f5c02c8567006e00041878016806f1c1c2b286fb045e4ae402c802300be11bc01b8065216a0f7c2d040658e0e159437d890d17ae4ae401181eb0d7614bc3a780c72612130201bc5c10c7a07447cb40018e0e) (ReplayFast.packedGroup 6 0x23c00e801b0e06005404586f3082a143c674842b21061a440058205008621b4061408f811e4bb2021c6c70376425a005c627216a002c2d3400f80ca003c03286f30dda022c28784950aa6107420c842b103a4c54364400b802a35ac021832f193602bc108800a819f1a8c40040cb83b223ba057c01516622dc45578a5916ca1a7c168877d24b9010e00a89c7146e266c4d986d10c2a010a01cc039000d027e21d8a31195e2a72032c0650a664bb2032c627013e019404d80cb0a1e02bc06d87ca815f189c04f8065013614cc36c850f083210ac0578cb30e01032e04f80650136154c28740c9802a030e19785971f1901963138533083a0c141068cff0c1201940bf868f028214440478594817b036c9a140af8df219fc83b40ad8a5624b2050c50d0a1d027e04d841d0c4e143c20a865b0a66154c3e780db25d9026e2998e908117189c29986d906b6026c04f851501161c0401080a105420a6404888630cad028604f86270a660d6c36c808b0e02026c050828b1ad10286010867f06b6189c14e871b01221f3432b408b8a660d6c04f85150116024c0508181015a02bc4018679017a20c42a540bd86b602b4376809f0a66022c28a809b015e200c33c80930142142c31386d9017a1ad446140bd8db214cc1ad904f0e0e05c405686ed013e022c0488515013602bc363903f002a326c401867901260cbc1048d6b000e076c230826d007102be299809f1ab102b604f853301160d6c28a8091049a356406340a186b635cc34983b70935027e04d835b0c4e14cc36c850d082a027c0508700813f0d6c33f9331013e4672050c415013602842a988028143028420c809b0a1a14cc1ad8627015a421c015809325d902b61ad82a109b2024c128802a8143026c20c84150a1a14cc1ad802500320bbc42b9331013f41dc405809125d9026e0b885228117189c6b44079818602e4062922b0f9501be0bb90bf0c1a35f429e853f07060e1c1b182771ac101062bd804103fe08049518423005501a60b7835f2349019e35482270b6901461cb84c8809f14dc011404385be0e1481a92b509a6284a01fc3ff0077464c01780470f8d00d664d8de9006900de354803680733fc414d40359fba3f82017c499004e0094101821b23961704017836d006a250409a806f002a326c8eb86910d06415c4b3803902ce0c8c101836d000e3e942d78fa724da05ec6f48f988073189424c885f064e03fc2b18ea2806b080c017836d0b82009c10d804723961eb488b80b91aea18b415b84270f5a0054018cc9b000e1bdc5028211168900be2e08499004e0094101821b008e472c1fa83c1005e1ae409e883705860ca40dd800d066e01bc06382bd0ca900be8e5802f026a0cca017c26323960cd40af80bc802706d42e8802a802330640438c10800f3f247e3800b1f8a001c79b80131f8200fc1c683e10862129c1d587bd0f861eec3fc85f10bce3f3400b84ea801b11c498c400b801a3c2c017800b1f963f240038f3700263f1c7e083e10ab2129c27480071e6e1fd489585c5002100be00580311f9500467b887491f25002e01a800d1e16110c01780111efe00e47c981af000e3cdc7c98fb11f923f0425391e100163f342d486cd0b2631645cc801702ee422c6214039806a003478580390882002c6f68def05263e4c071856310d900e60038f37001a3c2c01a8fc11f8e478421780111efe03a40058095000e3cdc7e484a7007e0f84009804300963ab47d892910e461efc3a083af20c2044201ac00d1e16002c04d8fc1001a3c2c009800b04ce00d400e804300964b047568fb10bce3e4c07182a3049e3ee40e982470ef645a401d4035801a3c2c0058096805f00bc0038f37007e3f02017cf93006a1d4c8b48fc10016038c0178011001a3c2c00980391d5a00ee9488fc68073010c8948d5b049a106440e8356806b06bc005802f09e20ce40038f3700223dfc0748fc9002605e4056819d1ee2417c0e48fc71d5a155c181402f88d23f240038f3700163f047c980e3006a41f42148fc31f8e10bc0179386806b0034785800b006a025c00e939c806b001c79b8011001a3c2c12c8fb91f923f04253844323c2106c01a8691103a0854021809300963ef47d88eb104d2264201ac25900160d6483b87cd057a3cca008c00d1e16002c0088fcb08d214340da80c7242a061c0128019004e03ec04b80950856365c221824d06b61f3415e913d0b8500460068f0b1f8e00c40218fc90ab2115c0038f370026002c6ad842f1f8200fc25383e1002211e43f1914d226e1f043e893910b8a0eac1d784ef1f863dc41c4808708ce15b4263883712c900467e38fc9001a3c2c20080311ab63f041f080071e6e00fc21791290ab2115c0b780130142027c06a8f931f7a417c14390f51ee23ee47d881d308c6121c3fe400d9f2600340188fcb035e002c00380111efe14348108185271603ec0b480f28023001c0c68f36801b00342338083000e3cdc7e3818d1efe06a482f8f7100223f2c8bf87e50a1a128c2aa4011819e115c01a400d9f923f0c7e383d51f863f240038f3700263f1c067818d1efe417c7b8800d00723f2c2ac801080731434234906e801b1154009800b1bda155c0088fcb0a1a038c2b192150ac204841518027001a4e7483181a3087a0d147df401188aa00446f940319f92001c79b8ead0062))))) (q (q (q (ReplayFast.packedGroup 6 0x410c1718151099641d403a4011810a01140088fa11f360f8c7d240099ab602140228e05046a002415380108013011411492f5016a356c04280f9066a054c8f8901b001241d49cd8353064a236a052d1bb054102160588e05010a029441e8d250de23892058ce052036029404282830162013469286f1008a47c466c81c71d0e0cd407b8117055e03b456a80b9198a076a05cc335038e005406e8f9e810b349437880a5008a3a1c02280a509ea349437d8cd91c0a02e457e89630ea2406c07b80bd20864e742128085055d02f657e8023006102e607c8d250df6336470286f1008a029427a829905421d446ad8229046a02d45c781791d0e0cd2052c5cd19b2011407c848d0d4a0f5c6928e0520361bec378811301ae02e405280c9128242cc41681670542040c11486b50179059e1ec845f0472356c284854481931bec07c83bf03a607444c182a0814b12341eb8cd9211e349437d804501f2029406483c51c0a406c06b80b9002a472c018c32f0061032670280c902a20fea064c48d07ae33648478d250df6011407c80a51c0a406c06b80b90de2150c26584cf0d620e7c27384b505fe032205cd04325ae10a41fb8085899602e404240d7891a406c70283d719b2011402d85fb0b82472c2798941077e059c06b924d10060cbc10481b700461b7c01a40d79c0a336480d805b01f213cc4a092df077e349437d81e30c022c9c06b8af083c7194c692405b8052188c2c4805a83b7188c10481dd00b7094c02d40df805620749f44051838600aa022c0df008a00b441e8e04805b01140f193db27a611b40168051078e076c36c8e6323e249020edd3db078e1ae424686a520ca2502028d3d327b611b43528d2507961ba48d5402da7a64f6c236813b008a037c0f181690d7212343528cd90a860efc46b86e50d121b64374802d1cc607fc4bb404599b2011409d81e30d7203e424686a51c0a12cc08a86fb0dd213340a781e50c81011624684b3008a381466c80df03c605a435c80f9091a1a9437d86e90a6a14c48a88103105a07642c5801d0732014483a909c83b312342a183c50bd20fda022ce050c52011406f81e302d21ae424686a50b9a45440ed81d90e3a162c1da84ce83b3078c2e69151008a076419b937683b7078c2e680450d721a940a741cf8dd212ca081c1e7020501168f8813f01f2037c0ec816920360024495801b009201149639179054246946d8835f062249a496a802311360cfc58e82a71775037e0f185cd22a2073c49880df03b20cda0e7ce0501be078c2e691510afe0764210833681bf00fc0f185cd22a215f42bf848d019e18b40ec81690d7203e435282b5263a04f410685350a7214c40e784650a960b6c06f8e050092076a106c48d0972173435286b903c6123406782b5027a45442bf931d022e080e026919283ff4904385911083cf006c1a341d98d7207620f1c691276a0bac17482e70d1a05a435c80f9091a1a9466c8e05096608e437d810282d301dc17482eb1c0a078c0b4802b072a4f6c08b416980ee0bac31186911c0a1b5c24686a502d2168435c823882d3080c03b869103c60ba4175802b25be079c19586b91c0a0b9c0b493d323e207fc011907500ea0c9460c420380ee0bac70281e3022d07fe015894b01ed078e70286230092078c29c844e83c71ae40ec8e05009a008c024811523e2011419b81c71f1a3e6c7828ea704763e9202dc60700b6182a03bce050d721b5c8a885890b0e01dc2bd83eb0c4603e424686a504720b6c32087b1008a012425991f12182258c37886032132076e01181c7066e001c7cd8f8d1d4e3e7c782822d086a281203bc6d722a215ec09e8027004a123435c8077093a150c85680e280ef1ae403b81d9a81e349203bc019004a009c4a0807723e2071c92586a501c60cdc0ec8f9b07a63e946528f8c81c704f417580250d72038ca0f41d989320bac1b68071076906760ce8b0883a715f497e41c5838e0dd479340d781ae0fda09ac6b9078a04d20e1c1db03b2237c84341a1834203dc08d83cb262e12341ee41a18342046a0dac52903ea017e30b83a900bd011e150804708bd06ae28c84b30b6d069680d85b680cb019432b41a3a3222eb20d0c48d063906763c28bac831b170400a41838cce060600286c082f715cc28d81f50baa43f20bccad51d6224820b4c1150226060c41b832081b7036c579416789220d9a030c52900c105163418144800300043ed415f81e248fa001c6470005056e34d876c82b31a6c19e4157859621320a7c49707cd05268f88158828b19ec35f4143861a246a01ec627007904d654192ae819b03343f941238a4e09cc13a91b280830b9c020827082431a6418a4119815e3042088c1eb019903fe60c8c0908ee2ff207dd24b030903d6141865a81bf078c06f40f392e20d82075c041248d03a6418847a803f14e400f40e78f22146a071c3370519036e0058916815f02bc06d856681bb10144c040db8a9a17043128707216a29aa064c0150069030e3098756815f189438383270c4a1c1c0008650814315f42d3409b8a5a023e30d8716811734ac31a40658ac20002025c2311d65003e0f580228017022c03286f32116003c005801b05ce420c050809a80871ae4996400b80ca1c0c04587070a661bcc313800f011e002c28a844d0392104c02580c8801714cc0328707001e) (ReplayFast.packedGroup 6 0x21c437800501fa092436086dd00d7160c42440678d6a470202bc0a50be5012619b811b0389010657380891499003e02b800f021a0104424804903021aa448186672506464c46981eb03ca01ac4554057801e04340208849119201240c08663000a01ec47f81e11109003e44a810d0082212402481810d52240c00286c5001e011447484d7120223e2024c88500822124007810d03aa240c45b86ab0d8217842fd88cc8083012400780d70082015c173807711d1015e02b81eb0092010408680230316003a020c7a1119201f4033804101ba2262020c06700ae07ac02087a1021a497c45786ab0d822414043816680cf035c02487a110d2003c0b4889c80af0104086805701ae003c024879100fe02040338897021206da033c79100fe019c00780490c4604346448087114615ec075935312b1020644e8c891161019e033807f00921e44007810d033e068a03fc0410f2204340c0817d1155019e020810d00af015c3d08791119201f4033878724be225a02bc057030101263c18049010201fc0f281f303fe08348c9408183d601248c981f280ff01043c8810d110e322417981831111019e44c8c89115d015e3d0879100fa01fc333834305e62262024c75b0082015c086804900ea074c03389030d5206040c640678eb6015c086804900ea42d40e940578166003a024cd851125010645587a10f0601ec03f925f0092010444584c502ce05e48c9404180ae012402087a1001e02040f58067248e059a033c0410092015c04087a124be019a040c42f0f42497c086849f0ffe1e44007807d01020be41798c89020219c43398667115e054c002816720621b8416985011179015e02487a124be01043c8800f1172015c4458095191205a445740958f42497c02481eb2326059c033c1f510f1015e3d0878300f601fc26281e5052a059a024c0410ffe1e443c1807d010201ec03f80bd0092015c0f582f905e604043398e1100ce079413f815111a1019e03e8081111a0454448405783ce01260208791119201240f582f902020bcc33980bd0f0601ec03f8e1100ae2244989888080af1ffc03e80811b6501260208539001e02f43c88057248e02fc024841d0ffe1e0c03e808100f601fc03340498a721e4405f800f0ffe1e0c03e808100f601fc1a480491c22019e03384c51b662242033c07d010236cc4754057808225bc02080bd03b6025429c800f00ce096c02b4095801e019c12d802b05be01f404080ef012a43647be86a5001e1b5c301919325fe1ae40854095801e096c01580ef0c82043435d807d00f61c7c77c860321960cd2033c2df0ce2084c08180950b7603bc015919300ce042a081c00f00fa020403f8f8319fe03bc39f4095801e105c923810b00ce00ac077809522ee02dc081410b82160432109c2df0ce214e4086936d00ae019c085c0871165019e0868005001e009408585890776084c10789030c62019a0edc10d0082213c4138791001e0bd4080936d03b61a3c24987c90426096c0858631041e085400283bb12061aa431588fe842b043404388fe83b701043c882f5020232fa0e9cd8511e102f6464804110a61ee43c8800f04aa02f41f98309001e0d6c0b8810904aa07ac17982dd1bd615dc07d40bd801e1e44020810d017a042692381eb05f20bcc08082dd003e03ac13840418f42003c02081d301ae233c0ed88bb02e204242e088dc8213043406b8041010e00140e988530f72235444e87ff0f22043403e8081021207ac17992110ce6054637085008213003c08688c902a2042404340d781ae22aa0e9c1f3232607ac0ff81d3041b020403e87ff1afa07ac3d08783119201ec03f827b05a221d443d888124be002c0bc41ff8f06232403d807f111e09ec168887e83e71e0c464807b11fe07cc447912d10fd07ce47f8783119201ec03f81d3098a44b443a41d381ae221a020c1d30081079e011810c808322ac06b842f0f421e443c1800f11ba464c0f581e5111e2274644925f1162010445d41e580f601fca0b41d38fb2074c474400f801e242a08ac51f0a01003e0f381e5021a005c007811483cf07940868015002e01f4040890b1b1620bc419884b100a06043628cd903ce23a46be84df0bde09bc43841e7810201fc2db927883cb043400a81e5120642d447f41e5821a1aa40c088ff109202bc3ad8d8511f1078e83e865f2575076e92f889c83a7020403d86171c29035e3ad807d01ad06de08681a3810e22cc64488a282cf228c92f88be82a31ffc3d0807d010205440d1925f02cd068e3ff87a11176497c0a840a98152036a0bcc88b0ffe1e443c1807d010201ec03f81eb04fe0bcc37086150c3619cc46088b90a022cec20e88bc82cf35f445e415180fa02040a841539172007c45d4151913a35f444f4115a3d6389c6c5410d921e1c0c40c890e820701f403f85bb0fa63dea06ec787112d035e03d86328193008c0f586632176185c1fc40bd8d76002205cc58d040902c6086808680eb021c0028619071e02c40f9800503d601d40118cd908a23eac36986d51352002c4d040b1810e00141c786190cde01d62938b0880e7189c32b401183462c22004c0851c0a004403981010012011424691f1038e04540ae901b035602c40438c1100ea3fac37b84e118550046022832f002102c62d18c9716ea30fc58d86172569016e02d820880eb)) (q (ReplayFast.packedGroup 6 0x2bc01880070d32011401a402f800e011458d8031005d00d62db8bb7007a464c42481eb0f221f5c0ce803519ba2c6201ac0170f0a0be4327893f0c26135c047402f976e2ee4077877318c9001e01890b3216a0ddc1978225000e005464d8de9006a3f8401c85af1fc611bc4018fd7046628ea006c031216618b406e800d018206ec8e5802f002a37a41978221000e3f848a18039850a326c2d78fe2805f168402185790445003606e80af001a15e49ab85550db201f2006d193239642cc316800d07b619d2006c02f01ba00c402190ff001a1952017c031216602bc00a8377044a0cbc01c8de9000e00d441880e908da0f2c0178a3b1006012a01cc015018500c606e835b00622de4998806708e223ec018847108da42cc1ad80af16f20d4401d83370072326c00b8015008a00fc098841e80cf0d6c491403b8062019c01d90b306b602f4348857906a102f61ad90b30c5a169c5bc9055044640fc6b54067835e02bc03390750391019e0d780af0aa2200c0e4865516f24c3201dc03106b618b4062803b22ea02f4033829d08da2de4239865480cf019c01891cb06b618b401d9175017a03d41508015065e103c64d930d0071031607391cb00620d6c859862d01ea0cbc7558c4102d6080416b9353018903d631680f481cf472c018862d01ce0cbc07ac2e70d7221542d08b79001a04ec34784e312ce464c10b865481cf4d1400a8a3a806318b401885a10d1e15f48e1854b027a451a018d0b300622de411240318c5a00c42d440c5a44a4e52018c0fd16f200c4062810304020d6c40e826d0ca900c65bc850f0c5a039c07a828b0de21c0c2278030820715f49da40e786b6039a07ec35b05ae0a0c073c37d01bb1a449da40c39c1e326c0f58d6b065e001c06e80e716522d140618b7081df30fc3098c9c81d700f41f740e784220b7c4f2934d13b1037655782111365035e00585ad0a1d034e1ad886d08ba21840e484a906e60d4a037c2d927ed007e01e88530f72214440b88490ffe1fac3c8875b0b6e022400f9307019e2c245658abf114e135c03784aa819f1e1406940c98c5a33ba040c005010102fe3698cea8063005401840bd8ed216a203dc00b00f502ae34c87170da249ec0e588fc811f02b45c64089807a212434c87d70da6007a023c4e118a500f604480af03021aa433080050d8a00f405e8c91011e011c0558cd9019102ae2c280770d5202bc648861d0e0e1984331866918be147406485370b9224940e08657080628d416b80ab153d02f64808088814f125c1ca93d8807b00f49778089015e060435486670cc200146488c9924fa03243088cd91279011e04480050d8a0604354854f027e216405384cb078a19a201ec03d017e023c00286c5011247c436180a50276216402393f3017a159a023c0050d8a022405f808f23e21b0c42c80a50276153417380af0e0e02f42b786fb0dfe013c102924b042e48fc0238164817b070406340a585ce0dc410f8854807b022438380a5017a14dc31392b90e6a00f42e485ed0a9a1f4c322821f03c6111205ec0bd017e00140528089015e1b140b6801f23e22d6c0678bf10d9e305c5fe81591715033e26d8c2518c6254c08f40bf811202bc00286c51822136c8f88c5a817b4bbc052c089015e060435480050d8a324464c8bb50c2202948f88668814b06043548005011202bc64886650cc21a64137801f01920e0495c408f83021aa400286c5182a49f426d838f18be011454f4089800a1b140c086610d32029402280bd19b2464c0f580bf09c22c2454a8c311502022404740bf817a02940c086a9000a1b140678c8709ca02fa067c0a5017a464c0f58cd9008a06043308699026a406c5f88adb107602240478a76817f0fc44bf40bd814a011400286c503021aa405984e1017a4bbc54f8075192102f6608807514ed02ce64180b180ea2a52052c0050d8a060435486bb25524bbc2eb40958d4a419410384b68113424c425818305e5020609086610cda1e2a007c00f0f1101fe7528163130901861d481f50c2e06d433886730b3a2af4030407d892a033a023d175008d01ee1028022803f007c8578c7a80ef007c8e58c7a803f2c0403b8a8f003e02c4639401f80f61f1403f8c49114201ec3e2940116ba007c5ff82f90f32214c36086a9026a31d203dc077259e2a3a03bc077000a021c3e28c7280ef01dc639807d189211dc03d407f821e11dc17c80fd20b501f600f808517fd01de0968077280231240228b5c803f01fc50f91cb18f61784362884910a6206c3c887b9003e31cc03e8b5d160207d43c2831323d62ea45478c7905ce09546f58bd1102203ec178407d803e31cc50f91cb18f6178403f86c500fa212200fca1f239631ec2f0807f0d8a21243c8801f232607ac6448b00803f464c8e58c7b00fe07ac00f896d1602020463a86a9020a4b6200fca1f239631ec2f0807f0d8a2c040f5808118ea1aa4428881717a24b64044810105a22a3c0578c6f1dfa11d4624801f1851022650f91cb18f6178403f86c5109e1dd411f820f16ba21243c8878517520b9c35491dc81032d742bc8a1f239631ec2f0807f0d8a21243c8919303d62c043c28ba90102432c6244081943e472c63d85e100fe02b4580407fa39631ec26d84e1189247c4637407d81ce2c0203dc0af18dd01de8e5849f18922c0408781ed18f6) (q (ReplayFast.packedGroup 6 0x34630b869901dd02e60438005004607ac09c803d10921e4440d80a50b1a02e42cc8e470ce20bcc5218ae3203e1adc97b838b06f102e630c93a512e9029605291f1020e01dc3698087007a21243f580b90b1a1a6406885210fae137445684ad0915034608380770a4210bc3698087007a212405c901f0a42021c01e88530f7221243c8875b0b8e04745e68a4505f207d40688382823b1b4c3f590e50b06137c49c4107810e0b9c05c8115267e15c40b791f10016021c01e88490eb6206c002858d004607ac2cc86e109ba122c083819281a700f442987b910921d6c00280d281df1de4927807681a745cc068c289070d02e605c8023014a163402385c8814b034405c8023010e163405240d18172065a059c3790fad02ae0e6852b12a10296059817c8133185c488407b8f3a011c70040518616008a023c03f00a215842b1854d01aa09bc0e081bf02761ae403d8627018e026402382450dd60d740a0932712e2029432b80218d1e008204cc62701f240ac0aa816d02a6133c19d91ec80f7008c10280f9021618a419d809880a3000401f4047807e0814011804f0e0e0544122403f80a2066406a813b0d720014023803f026e11740c68ffc807f011c028819901aa04ec002886d21f64d642a1809b007e3ff2023c0510332035401e88490f22212c09d86b9000a05840ae812b08ba21b403d90fb1cc6011c055933704ba15ac09340ab8b6e047405540478d7204ac22e886d21f6398c0c785b7007a214440b88490f22034424a887d0a7606bc40687d3031a059c2ae804681a321b487d86b90256117473180d10032354c03b800501de07240d784cb078a026c01f8f691f1605dc3d440d18d7204ac41b801327e20874015407b81aa0664069807b01a104760fd83b308ee068a069c0d505ce014435c813b02c2034c077c505078a0386192809a80a306642db80d5007a214c3dc813b0d7206d407c845d00a2047436d82e701de0f2406c80e106be157c1c1814f0b16045439d8088823b0144436822310da43ec06a845d036a03e40cc85b7007a214440b88490f2204ec35c885524121a348a3853b035e20343e9816703d606740cf930680a321b40da80d50036009401482e9023a07740eb811510aa014487d411d81aa0ba4014886d08ba06d407c81990b6e00f442987b90276008c31781b71be221547319055144204b41668803089212541c384cb011204742b4873a836f06b44038482836b066406a81b50a7649d4068c0770d0202ce01e88490fd601d40598a4f1516043c06841b58332035401e8851102e06d405980750b6e1aec472855c836b16dc01e88530f72214440b88490f2227bc0d3819f141a46045e641a79612314c0d1c6a72519067e26b855c8333035409d86b9008a4f4c24681af25c60e2c0cbccd90045063601f809b0a860f1434e418392e600aa091c1230fee46ca0c0c1030411048e370827903321d743af90930f6e0be4091838682fb002c03b40cd83d603320bcc01b012611f2010c0210a490266010809882e70084232416d80420c6a0b5c0210859053e010814e82cf008414b416380421ce20acc0210c090556010839082a700840d341518042055209fc021043104c601082fc825b00849df412780424eea090c0210b71047e0109304823300849694115804212c2086c0210d91042e01091bc8213008438e41038042419207fc0210d2903f64b8909081eb0084347827c802700840129305128e004c82b40ef81f225c41e440e78a6601da06ec36f0029035604380c5813e2db2061c3a7013501461ad8050815300c4054908c817b18949e791d7250620c42bd828f025e2b02025c37301f500ce2c4802504b60bb40258033118d027e04f82fb010e02f401181eb0b562c444df9400817b027c2d586ab0186212405e40c385f6021c588879121de04048f08264817b26fc360409f85f6005404f82fb010e324204fc2fb06dd008637a80bd00421a8419786a3040a027c6e540bd8cee19fc35080bd057a0aec99640bd8042426c3518205013e367204dd1cb1832026c05e80c302321a6427d8087007a21243eb8611182d030e60c80bd09f61b840618c11010e00f442480c523e24f2c56740c59832030c06a8c10818702bc05ec0c311da306404d801701ba304406185b7072602f40228876817b026c06e8c11018616dc60c80e7007a21243c880ef10e603141058101017a0be2077c8ed0187306404d80c301ba1a6427d80e7007a21243c887d714da03bc30a8a71148211dc66c8a6e81df30446028b1914ea11dc4fb8bf903e2495410540e79832026c00a40c398320374608809b0d3213ec0038031007a21243c887d701ce184c061919317020b2456640c399b2030a073c03116322e243c281eb2385037604d8c190d3213ec043803d1092212c06e87170d66184458c8583008a2fe206ec0dd1831026e2e08c111832026c04340dd91da0356a0189f6818b149c538409b8b82306404d8a7709f6304401e884915b6160c0228bfc801f0aa406a800e813700f44258849000a304434c8619062613ec04d93cb00722b345678ad100160b4a061c0ff15b502f60f889f6811f170400340819bea049a03ec03d109216dc033c6990fae1b7436880811631012e176872e808f07ac0ce403f89b6011a01dc173032e1f5a01cc6d30f4900d635d802f805e) (ReplayFast.packedGroup 6 0x4436b8581022a1adc07f80110b0216f4383808b263d00562c08649043e4aea009c0110c3e16042d04011802e004c00886e1007200d4019803b002a3364859800d0c4a00f442987b910921d6c56580e900320e1c1668cb31c4a19543788e0705320a740f58083003e06540b785128067004c0088039006a336401c803f002e2eb40098011006a02f407290b3002a00f442987b90d7611dc5e6838301d20d7c00c82eb01ea03e435c811f027a4cb454c8033028900fe0098011007200d405e90b30c4a005401e88530f7221243c88785232207ac95785a50d221a0c9b28bcd07060d7c094838701d20b340998cb305b60ca201ac015007a21243c88035116a012c52540398022005c0098031007200fc525847714f500fe01880bc80773c8c58c4039802600c400a803d10a61ee400280390152245201cc01505ce004c01886db002200f442487912326292c57281eb05f204048a88d750d0615fc90183c30dfe123a008c015002e004c008919303d601f401c901b067d00e601e80671091004600a803d10921a6400880890fae002c5db40118026005c00a803d10921e442db820b015204042938010802f02bc009c017002600e406a4017802e003c29391f1190500e601e884b001e23f434c843f0e2d005e00b800f002600e401682051622013c03d80ac8073003c62d4013802600e400a803d10921e440078c5b002e2c4413280ad05f207ac027807a8073004c016c00f0d01004e0078045018900160028013005a005c34c87291472267430a877d11522124355803d139100b62e08038800b00e42e08005006200e2002c013001e26d4002874b002600140078527136a275434c89df013e270401e884910a61e4486487b90f0a46441c3810504ea24740168994800b00ec4da803f00a60154002890503d6238a02ac6c510921e440254053936a004c23b89ce807f00ec4da87c5232607ac4508f308077004c272892107e2004c26b8a14802700ec01c8013007a21243c8803f16122eb4025c2950f0900fe0578038807700e4009803d10921e440578b090076314c087829505f100ee01c80af00262c2401e88490f2200ec01181eb11420be201dc03900260b9c36d80a90af6454201cc00f1461004e00980af1451004e007809f1381003e0438013010e012c01f8005007a212440d803b03d647ac3c8800f00a62b74610878500722e32029c005027200f4424800f0d32185c3c080b28097001401e8849103600ec0f5800f0132014c5744039807218a42c6835b05ce012a029c005007a21240f581390b05012e1b08deb02d6012a01fc00f007607ac002803d1092206c01f80990fd61e440558ae8807f001401e8849103600ec0f591eb027200e4314800f179a314c1ce803d10921e444298add18421e141798b8d05ba05d201dc00f004500ce0a18ba08027011401c400f801e021c01e8849002604042e781f503d61e448c88cd910a61ee401c869905ea19b416e8033104a1f5c308806b00a500ce043803d1092003c00981010b9e00e404080548027004c01c803f00763364043862f0b1a01c484580910066029400f40338c5e0d6c12a80330b85024636b80910c5e0a441438153003e03cc20b8cf2814b14dc70089250eb101c601c801300e2020403b407199b2003c0fa80711429004e02a8039007e024c01d8cd9001e021c01e88490f22206c00291eb0f0a173c32786db06b60b9c00581530d7204ec0a780130056037c0c282511021015666c800f010e00f4424884b007218bc34c81f50e52015430887170b6e209405c816a80ab160c508403fa5da00ec66c800f010e00f442487ff0f22206c00280390b1a1bfc28c85370a6601dc02a91eb0b9e2c0c2238401014a129c01f8fae814b0bcc33982dd0a0205bc0678deb18c5015666c8087007a214c3dc80390c5e07ac15082cd00aa01c63698087007a21242c1800e80a72f344e782f1142100ee66c803b00a604a436b800f010e00f4424842f00721aec2e781eb03ea01c412a82e703be37ac0a583f3066e024c1ad803302e215dc810817280e300f44248791232216dc5d680bb10de034c5e64053814a00ee01c86bb00760c5c19b8b2d20fe02e403881528077336435d85b7001e021c0028337130e071c08d8611126a3c9a007c03b0072020401d8087007a00e403b8169017e17ec043803d016201dc01c803b02d202fc1e68b0910a61ee44288817085e014c5658b1515ee0e0c35484d7265e13441c384570a7e003a02ac3871799014e0298055037a229205fc8490fd6026c0928af6816300ec052c6d703de00e201dc03b010e00f44248b190c22029400581a50161029601e884b014a01da01dc0bf010e2c6430880390c5e14dc0b58163007502fe07c803881731e7c1488b2c807700f44248699008a00ea052c699017e2c2203ac141032100e6043803d109201d401c80d10daa0e7466c80b880eb00e42ab8075014a298a068c087007a21243f587910072155c03a8005014a2a2c06880ab147d034604380390aae01d401e884915161e449b28a4e81631a6499e87d680730294058835d01a214dc01c86110c3204fc551403981a202941ae8087007a21240778699007103be36c8152807300e403b40d1810e00f442487911036212c002802303d604e405c86170b32167c33883a905e603441bc901f1489)))) (q (q (ReplayFast.packedGroup 6 0x404002806519b201141158d2500da0f3c37d815903d601c425e8016802b004c7028d250dd200549ed8113077e08aa00ac013026a381407181168027349437888191a4a14e404885350a321bfc37486b9008a1234009801b004a00a417481090206051c00a93d327b621542368019837602fa00ac07d0da64b1c3f4875f003602742e58019038e05bc0bb8f03021a00b2009cd25008a1ba435c848d012a349429c804500fa4b1c04886d30a321bfc009816f0fd21d7c00a82e700324f4c01393312771009e0138940803302a40ca8193020a010200ac0910a0602e405d93d30032009c0d9833706d1004e6928539008a004c9f38e048027011404f8d250a72011403e80910da614d428c86ff002a004c45084bc802b01f496386d301560054173835320ee0d7c12080a300a500563698033002a0dac03340ab80fa05dc77a8757008100b6055802c81a7043c00f40d1807205ec02740238d3e008c68a40cf821e005a064c1d100b9031e0828016818b013c04dc5df0135030626a809a817f13c42aa40bb89e2061a05cc4f1031101de28b8076816f107403b40b382fe01da058c42300ed029e2838076812314c403b40898a5e01da041c49500ed01d6100817880df1a2c07a4007a396001a010c689004101b605380f680d7147c2d94069868201a47bc402f805e0222032c06b23e20192035c52b00690196293803a80af0e9404d402385c20b7c011405583ee18446bf87950f3e1cdc04181fd050101460008cd900020144018800880a3000466c85c10011002e0018617007d00061af800100160144923800300ae1b7402a405780160144923800306be015c03a80b1002d015e032806b00a24cdc052800b248e0d6c3148299059a4a5c00085b706be01b400192970b6e013c2ea815b017101461ad862900d6002c14c82cd000201941af800f00620224028400b800201ac032835f001603240f58075000601bc02ac61700b6015c2c8805480eb19b400b8793008d01be99b80a5000615cc0f585b701221c32005c06503d600041af800f006201cc044800a80db40f402a400b80064a5c2db80b70a8e02e2000c00100da0d6c018800b249607440e180db030501b6000800f0062000c308835b252e002c03b86d300ca16dc035835f0cf20b3481e8046800301ac1ad8629000201bc0c5837300ea03ca000c06b07e61b6c000806d0d261a1c34882e705de057c73385eb25ea04841658d0f00ff0cbc03f406d86b61704005857701f641da035c06b0c520d6c059828704aa01941a580d708961bc400780310006002c036824103361942029c0551ef2014a05cc0b918a50186027803f002e018401a406b84aa00c404480b3059a003c032835f00a31b44963806b016e000c38b903d0fda01441b28009179902e67bc8bcc816f2c7402a40b384aa003c12080650062000c96386110aea02cc005806d016d02ce12a800f0062000c2ba8611258e0904032806b016e003a032c6fd000201940dd856680cb0b6438381570002019406340798c861942032c70700f2159a000c1ad00ca02cc93981630ac20002059c5e300cb01940d680b880cb0d6c03281ad0c5202cc0e440b989ee1952059c0d9053a157c120800f0062000c2ba8611258e02cc05bcd2f0fb902ce05685b680cb1c1c3148065021502b666c80ad001102c60fa804e815b336401740038006325a055c0030941012600180488083000c020407f800601fa054c003130902960018c9a813f000c2cb409980060e82048c003069d022e00183bc8113000c44d408780060c1a040c0030b3501f6001831880f7000c6f4407380064b22038c003251101b6001814c80d7000c707406780062df202dc0031845015e0018ae680ab000c5e24053800630ba028c0031591013e0018a3a8097000c552404780062f8a01fc003187d00f60018bb88077000c646403980062dd201ac00318c900ce0018b92805b000c530402380062ca200fc003173d005e0018b1a802b000c4ec401380062932008c0031335003e0018c9c800b1b6c17380fe800700442e0800f018a000c00280110dae003c01e81690d7221243c88013002e008c02881eb2496074417c8961002a01b4090849500b5005e0088003000a05a400b40138022000c0b48013000a005e00781f90cd5004e008800301f2188c01180e122ea1da402b40058026001200ac13b008e0592002c00f1621000e00a8a4f002a000c00b80eb10a61ee400291811595005e00a8003000a176458a4015800600140078013040a005400b81f1005a274400f402d801e1aec08d896105f23cd43cc833310a600f200fc005002e07c40098205008e3e3a00bc015002608140118003000a003c54b8a8713de176405684df0e0e24a40238488802b004c102819680271704008400381ba004c01e88490f22000c00a82dd0d26003c00b82f51621005e0078101197e099200ac00305ba00f442487910026008c00781eb05e62c42001c011003e004400b824b0022005c2c080130dae18ec0168033006a000c31085810d6e1b5c07f80b70182095c10f8015066203f425f4035802214dc31e8707121201ca019c03d10921e440d3402d8026003c2ab8680802f005c008801f8b021b5c31d80130059005e0088581022a1b5c08c86b701fe005c311895905aa004401190150b7a1c1c8d1931e802f) (q (ReplayFast.packedGroup 5 0x376a00ac78501a60be2009c013004a00740568014804b02240b14015807600540128003003a003c308807300ca00a400b4015808e0094001801d001e1844039869b004d004e0128003003a003c30880730d360d6c36d802d02de004c0a98015007600241a0401599b2004e028801505ce1c6c120802d02de0094001801d001e1844039869b00ca00c43718761002e02b40328013032500c6308806a802b0094001801d001e01cc0328017000a00243088014805b0014032802500060074007861100a2005c1ad835305ba1a6c03986e30f32002417a40298012005200ec051004a0d6c36d825506c218e44798d9706aa18fc349868705de00b400e8029035206c405980c907e6048403f402991e618fc0a088030052157a00ec63f04aa0d6c36d8ba30316077c16c8131003a029a016c05106c2365c016818b0dbd00b6002815e803b025c00e805c8053095438d82ef06b60d5431c80b5011a4ee4058881c804f00240344025800a0006000803106c2023a00ad2b5007100460028017002a004431380af0006012c01a800900aa1ed400786d30035004600a80af0006004400b8005007e00e403282df009600d400481f700bd00560088039000a002400b8065000a43bc3cb875f009600d401280470076005409191f92306020c039803f02de02dc03b4025808e43bc3cb875f00ca005407391f9007d005603286d3024600ea008c017002a0044032808b004a02f42e08070804b0a5425e40118d3e0194001809f05f21e54849881f00224754011c0230005006e07380b70889004604f82f90f2a207c0018005003612f430c80870b1e0044163809b0bf6029200dc6d300e6018404c80b70b79005600280088027043c02d4009819e00d2002d1cb000a000c00980c5239600140018013091a002402b90c1007d0026004801b23960014001806519b20054835859f0cda208c70d80168013472c0028cd90011008e30c804a8037472c002809e802b00148e5800900f900167028d250026001424686fb002a0f3c05086830afe15e432081a0802b005407686fb009a0cb200ac01309c61bec2d04013a39600142468cd9010a004c71e8e051a4a475c8c986250b8206ac08086f10dfe018c2be81eb009a032c0388073002a05244228023002d005607687c6802712340098543073606e400a8df709761bec378809100f202fa00ac1d90027472c052800519b2021403e800301a2005a002d1cb002600141018e04800b001405480c7000a00546fb8236802b004c35c8045091a0054078801b0af235d402c401b802a00140714015822e00167028113091a073c00a80130276138c24686b90116) (ReplayFast.packedGroup 3 0x13c009803d05ca011c10882ac801b000401140078002000c30c804b0002000c308800f04c21b5c3078007023e003430582530305003630780010006184400786d701f202dc006856904a600540eb829f17461104098401585d2005c00981e9008607ac1af80150f1e458c1bd803c801b00040018611001e1b5c07c81530c1e001c08f804904c20acc01540078d1e1b5c07c81530bf601249ec8ddb02760f040038093088e04bc00d85fd017e195c0dd8020800f1a3c9ec83c11bb6162434880f90dae054c2fd86b903020b6c02180190035000600085c1001d000600880af0002179c024800d000e42cc07c807500de))) (q (ReplayFast.packedGroup 2 0x6007800d000e0004001801705c200d495480c30e31003e00080030c32012c00080030c2207e4007400d8002000c308800f0dae00340a980f90021003600880070002000c370860f0026019c00f8bad0186030400b80d305720dfc07c80cc800f001c00080030c22003c2fd80a5006e0034009807b0072) (q (ReplayFast.packedGroup 1 0x5c314806500021c5c37190930006034c17c80f90221000e0008065002e002495640018006000430d804a8003000401f4003800200bc00085c10015) (ReplayFast.packedGroup 0 0x8e58005008e00440098081252e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36850 : (runProg 6 (evenMask 217) (s36850,get4 s36850 0) p36850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h69 h78 h84 h90 h96 h98 h104 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R (R Z7768 u28 28) u116 116),(R u1 Z4 1)⟩,⟨Z909,(R Z5143 u84 84),Z909,Z909⟩,⟨Z1871,Z5687,Z1871,Z1871⟩,⟨Z2761,Z6440,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),Z5264,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2056 u56 56),Z5841,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2954 121),(R (R Z6674 u104 104) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z440,(R (R Z4706 u63 63) u127 127),Z440,Z440⟩,⟨Z1358,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1358,Z1358⟩,⟨Z2320,(R Z6070 u98 98),Z2320,Z2320⟩,⟨(R u126 Z3210 126),(R Z6927 u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z644,Z4899,Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5521,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z6254 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3527,(R Z7328 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5172 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,Z5713,Z1911,Z1911⟩,⟨(R u126 Z2806 126),Z6500,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4286 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1128,Z5308,Z1128,Z1128⟩,⟨Z2140,Z5930,Z2140,Z2140⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6775 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4767 u63 63) u84 84) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1389,Z5423,Z1389,Z1389⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6104,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3351,(R Z7068 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5074 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,(R (R Z5550 u63 63) u127 127),Z1718,Z1718⟩,⟨(R (R Z2607 u98 98) u116 116),(R Z6300 u16 16),(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,⟨Z3591,(R (R (R Z7448 u16 16) u28 28) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5196 u90 90),Z1023,Z1023⟩,⟨Z1959,Z5761,Z1959,Z1959⟩,⟨(R u120 Z2855 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4407,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5341 u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),(R Z5990 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6856 u98 98),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z540,Z4816,Z540,Z540⟩,⟨(R Z1470 u30 30),Z5457,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u43 43),(R Z6139 u98 98),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3413,(R Z7128 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z802,(R Z5096 u84 84),Z802,Z802⟩,⟨(R u107 Z1796 107),(R Z5602 u96 96),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2657,(R (R Z6344 u16 16) u116 116),Z2657,Z2657⟩,⟨Z3635,(R (R Z7589 u28 28) u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z161,Z3877,Z161,Z161⟩,⟨(R Z1073 u69 69),Z5233,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1995 7),Z5784,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),(R (R Z6622 u98 98) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4574,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R Z5367 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6029,Z2259,Z2259⟩,⟨(R u62 Z3191 62),(R Z6891 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z589,Z4862,Z589,Z589⟩,⟨Z1554,Z5489,Z1554,Z1554⟩,⟨Z2484,Z6200,Z2484,Z2484⟩,⟨Z3458,(R Z7161 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5122 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,(R (R (R Z5649 u63 63) u96 96) u127 127),Z1829,Z1829⟩,⟨Z2686,Z6392,Z2686,Z2686⟩,⟨Z3690,(R (R Z7739 u28 28) u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R (R (R Z7813 u98 98) u108 108) u116 116),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5149 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1888,(R (R Z5692 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2769,(R Z6456 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z267 14),Z4195,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1107,Z5273,Z1107,Z1107⟩,⟨(R u57 Z2102 57),Z5848,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2958 121),(R Z6688 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z456,(R (R Z4718 u63 63) u127 127),Z456,Z456⟩,⟨(R Z1364 u28 28),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,Z6078,Z2332,Z2332⟩,⟨Z3317,(R Z6955 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5058 u84 84),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1659,Z5528,Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6264 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3545,(R Z7366 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R (R Z5177 u63 63) u84 84) u127 127),Z969,Z969⟩,⟨(R Z1921 u69 69),(R (R Z5731 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6520 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R Z5317 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2154,Z5958,Z2154,Z2154⟩,⟨(R u57 Z3020 57),(R (R Z6791 u16 16) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4778,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1393,Z5429,Z1393,Z1393⟩,⟨(R u62 Z2365 62),(R Z6111 u16 16),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,(R Z7073 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5080 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R (R Z5565 u63 63) u127 127),Z1729,Z1729⟩,⟨(R (R Z2612 u98 98) u116 116),(R (R Z6312 u16 16) u28 28),(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,⟨Z3609,(R (R (R Z7463 u16 16) u98 98) u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5202 u90 90),Z1047,Z1047⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5767 u63 63) u127 127),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2864,Z6580,Z2864,Z2864⟩⟩,⟨⟨Z334,(R (R (R Z4467 u63 63) u96 96) u127 127),Z334,Z334⟩,⟨(R u71 Z1174 71),(R (R Z5350 u90 90) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6002,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3120 u108 108),(R Z6864 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z555,(R (R (R Z4837 u63 63) u96 96) u127 127),Z555,Z555⟩,⟨Z1481,Z5465,Z1481,Z1481⟩,⟨(R u107 Z2428 107),(R Z6150 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3427,(R (R Z7132 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u107 Z1808 107),(R Z5609 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2661 u116 116),Z6360,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3645,(R (R Z7593 u28 28) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z165,Z3951,Z165,Z165⟩,⟨Z1077,(R Z5245 u96 96),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z5818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),(R Z6636 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4587 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u43 43),Z6036,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3198 126),Z6895,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4867 u63 63) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1559,Z5494,Z1559,Z1559⟩,⟨(R Z2503 u108 108),Z6212,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3498,(R (R Z7168 u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z859,(R Z5127 u84 84),Z859,Z859⟩,⟨Z1833,Z5657,Z1833,Z1833⟩,⟨Z2723,Z6400,Z2723,Z2723⟩,⟨Z3706,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R (R Z7825 u104 104) u116 116),(R u1 Z16 1)⟩,⟨Z926,(R Z5153 u84 84),Z926,Z926⟩,⟨Z1897,(R (R Z5697 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u62 Z2777 62),Z6472,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z289,Z4223,Z289,Z289⟩,⟨Z1116,Z5292,Z1116,Z1116⟩,⟨(R u121 Z2117 121),(R (R Z5856 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z6704 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z464,(R Z4751 u84 84),Z464,Z464⟩,⟨Z1373,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1373,Z1373⟩,⟨Z2342,(R Z6086 u108 108),Z2342,Z2342⟩,⟨Z3323,(R (R Z6996 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z661 14),(R Z5063 u84 84),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u1 Z1672 1),Z5538,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2573,(R Z6276 u104 104),Z2573,Z2573⟩,⟨Z3564,(R Z7412 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R (R (R Z5182 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨Z1925,(R (R Z5737 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2825,(R Z6534 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4331,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2162,(R Z5970 u16 16),Z2162,Z2162⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z520,(R Z4789 u90 90),Z520,Z520⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5441 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u126 Z2380 126),Z6118,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R Z7079 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5084 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨Z2623,(R (R Z6320 u16 16) u98 98),Z2623,Z2623⟩,⟨Z3614,(R Z7491 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z5211,Z1054,Z1054⟩,⟨Z1977,Z5772,Z1977,Z1977⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),Z6592,(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4523,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,(R Z5355 u90 90),Z1193,Z1193⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6012 u104 104),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6879 u108 108) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z574,Z4847,Z574,Z574⟩,⟨Z1495,Z5469,Z1495,Z1495⟩,⟨(R u107 Z2438 107),Z6172,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3443,(R Z7141 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R Z5107 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1820,Z1820⟩,⟨Z2665,Z6374,Z2665,Z2665⟩,⟨Z3661,(R Z7601 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4047 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1083,Z5251,Z1083,Z1083⟩,⟨(R u71 Z2023 71),Z5826,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z6648 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4651,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,(R Z5377 u90 90),Z1296,Z1296⟩,⟨Z2295,Z6046,Z2295,Z2295⟩,⟨(R u126 Z3202 126),(R Z6899 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u14 Z602 14),Z4884,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1590,Z5504,Z1590,Z1590⟩,⟨Z2507,(R Z6226 u116 116),Z2507,Z2507⟩,⟨Z3505,(R Z7217 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z875,(R Z5133 u84 84),Z875,Z875⟩,⟨Z1837,(R (R Z5662 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2735,Z6416,Z2735,Z2735⟩,⟨Z3713,(R (R Z7752 u28 28) u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R Z5166 u84 84),Z942,Z942⟩,⟨Z1902,(R (R Z5707 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u62 Z2790 62),(R Z6480 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4259 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1124,Z5299,Z1124,Z1124⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5865 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6744 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4758 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1384,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1384,Z1384⟩,⟨Z2348,(R Z6096 u116 116),Z2348,Z2348⟩,⟨Z3328,(R Z7043 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5069 u84 84),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1701 65),Z5545,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2582,(R Z6288 u116 116),Z2582,Z2582⟩,⟨Z3570,(R (R Z7444 u16 16) u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R (R (R Z5189 u63 63) u84 84) u127 127),Z983,Z983⟩,⟨Z1937,(R (R Z5746 u63 63) u127 127),Z1937,Z1937⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6548 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4379,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5332 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u98 98),Z5978,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6843 u28 28) u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1447,Z5449,Z1447,Z1447⟩,⟨(R u126 Z2391 126),(R Z6131 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z7108 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z5090 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),(R (R Z5586 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2651,(R (R Z6332 u16 16) u104 104),Z2651,Z2651⟩,⟨Z3619,(R Z7568 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,Z5220,Z1064,Z1064⟩,⟨(R u7 Z1987 7),Z5777,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R (R Z6610 u98 98) u104 104),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4563,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),(R Z5361 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2255,Z6020,Z2255,Z2255⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6887,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z580,Z4853,Z580,Z580⟩,⟨Z1499,Z5482,Z1499,Z1499⟩,⟨Z2459,Z6188,Z2459,Z2459⟩,⟨Z3451,(R Z7154 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),(R Z5113 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1825,Z1825⟩,⟨Z2675,(R Z6382 u104 104),Z2675,Z2675⟩,⟨Z3672,(R (R Z7695 u28 28) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4135 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1095,Z5258,Z1095,Z1095⟩,⟨Z2052,(R (R Z5834 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2950 121),(R Z6660 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4671 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,Z6054,Z2310,Z2310⟩,⟨(R u126 Z3206 126),(R Z6922 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z625,Z4889,Z625,Z625⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5511 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z7293 u16 16),Z3519,Z3519⟩⟩,⟨⟨Z884,(R Z5138 u84 84),Z884,Z884⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5668,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2743,(R Z6430 u104 104),Z2743,Z2743⟩,⟨Z3729,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R (R Z7787 u104 104) u108 108),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5144 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1876,Z5688,Z1876,Z1876⟩,⟨Z2764,(R Z6444 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z247,(R Z4170 u84 84),Z247,Z247⟩,⟨Z1103,Z5266,Z1103,Z1103⟩,⟨Z2083,(R (R Z5842 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R Z6680 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4707 u63 63) u127 127),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1359,(R Z5397 u90 90),Z1359,Z1359⟩,⟨Z2325,(R Z6071 u98 98),Z2325,Z2325⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6932 u16 16),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z4900 u63 63) u127 127),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5524,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6256 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7337,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z5173 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1914,Z5715,Z1914,Z1914⟩,⟨(R u126 Z2807 126),Z6508,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4291 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R Z5309 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2147,Z5942,Z2147,Z2147⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6779 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,(R Z4768 u90 90),Z493,Z493⟩,⟨Z1390,Z5424,Z1390,Z1390⟩,⟨(R u62 Z2360 62),Z6106,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,(R Z7069 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5076 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z5559,Z1723,Z1723⟩,⟨(R Z2608 u116 116),(R Z6304 u16 16),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3593,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z5197 u90 90),Z1032,Z1032⟩,⟨Z1960,Z5762,Z1960,Z1960⟩,⟨(R u120 Z2857 120),(R (R Z6563 u28 28) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4417 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z5342 u90 90) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2233 107),(R Z5992 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6858 u98 98) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z546,Z4819,Z546,Z546⟩,⟨(R Z1472 u30 30),Z5458,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2425 u63 63),Z6142,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3422,(R (R Z7129 u28 28) u98 98),Z3422,Z3422⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5097 u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1797,(R Z5604 u96 96),Z1797,Z1797⟩,⟨Z2658,(R Z6348 u16 16),Z2658,Z2658⟩,⟨Z3637,(R Z7590 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z162,Z3878,Z162,Z162⟩,⟨(R Z1074 u69 69),(R (R Z5234 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1996 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R (R Z6624 u98 98) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4575,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1245 57),(R Z5368 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2260,Z6030,Z2260,Z2260⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6892,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z593,Z4863,Z593,Z593⟩,⟨Z1555,Z5490,Z1555,Z1555⟩,⟨Z2490,(R Z6202 u98 98),Z2490,Z2490⟩,⟨Z3488,(R (R Z7163 u104 104) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5123 u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,(R (R (R Z5652 u63 63) u96 96) u127 127),Z1830,Z1830⟩,⟨(R Z2689 u56 56),(R Z6394 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3691,(R Z7740 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z7818 u104 104),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R Z5150 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨Z2770,Z6460,Z2770,Z2770⟩⟩,⟨⟨Z270,Z4199,Z270,Z270⟩,⟨Z1108,(R (R Z5276 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z2105 u43 43),(R (R Z5849 u63 63) u127 127),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2959 121),(R Z6692 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u14 Z457 14),(R (R Z4719 u63 63) u127 127),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R Z1365 u28 28),(R Z5403 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,Z6080,Z2334,Z2334⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z651 u69 69),(R Z5059 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1663 1),(R (R Z5531 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6268,Z2556,Z2556⟩,⟨Z3546,(R (R Z7393 u108 108) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z971,(R Z5178 u84 84),Z971,Z971⟩,⟨(R Z1922 u69 69),Z5732,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2815 126),Z6524,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z5320 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,Z5962,Z2157,Z2157⟩,⟨(R u57 Z3022 57),(R Z6796 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4785 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1430,(R (R Z5430 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6112 u16 16),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3359,(R (R Z7074 u16 16) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5081 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,Z5567,Z1734,Z1734⟩,⟨Z2613,(R Z6316 u16 16),Z2613,Z2613⟩,⟨Z3610,(R (R (R Z7464 u16 16) u98 98) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z5204 u90 90),Z1049,Z1049⟩,⟨(R Z1974 u104 104),Z5768,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2877 u127 127),(R Z6584 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4510 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6004,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6865 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z561,Z4839,Z561,Z561⟩,⟨Z1484,Z5466,Z1484,Z1484⟩,⟨Z2429,(R Z6152 u104 104),Z2429,Z2429⟩,⟨Z3428,(R (R Z7133 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5102 u84 84) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1814,(R Z5613 u96 96),Z1814,Z1814⟩,⟨(R Z2662 u116 116),(R Z6362 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3647,(R Z7594 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z166,Z3959,Z166,Z166⟩,⟨Z1079,(R (R (R Z5246 u63 63) u96 96) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5819,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),(R Z6638 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4627,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5374 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2266 u43 43),Z6040,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3199 126),(R Z6896 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4881,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1564,Z5495,Z1564,Z1564⟩,⟨(R Z2504 u104 104),(R Z6216 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3500,(R Z7169 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z864,(R Z5128 u84 84),Z864,Z864⟩,⟨Z1834,Z5658,Z1834,Z1834⟩,⟨Z2726,Z6404,Z2726,Z2726⟩,⟨Z3708,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R (R Z7828 u108 108) u116 116),(R u1 Z17 1)⟩,⟨Z938,(R Z5155 u84 84),Z938,Z938⟩,⟨Z1898,Z5698,Z1898,Z1898⟩,⟨(R u62 Z2780 62),(R Z6474 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z292,Z4227,Z292,Z292⟩,⟨Z1119,Z5294,Z1119,Z1119⟩,⟨(R u121 Z2119 121),Z5858,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6708,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z470,(R (R Z4752 u84 84) u90 90),Z470,Z470⟩,⟨Z1375,(R Z5410 u90 90),Z1375,Z1375⟩,⟨Z2344,Z6090,Z2344,Z2344⟩,⟨Z3325,(R (R Z6997 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5066 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u1 Z1674 1),Z5540,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,(R Z6278 u108 108),Z2576,Z2576⟩,⟨Z3566,(R (R Z7413 u16 16) u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,(R Z5183 u84 84),Z977,Z977⟩,⟨Z1928,Z5739,Z1928,Z1928⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z6536 u28 28),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4347,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5327 u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5972 u16 16),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u121 Z3048 121),(R Z6839 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z522,(R Z4793 u90 90),Z522,Z522⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5442 u63 63) u96 96) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z6122,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,(R (R Z7080 u16 16) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5086 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),(R (R Z5576 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2632,(R Z6324 u16 16),Z2632,Z2632⟩,⟨Z3615,(R Z7512 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,Z5212,Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6596 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4551 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u56 56),(R Z5356 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2241 107),(R Z6014 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6884,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z575,(R (R Z4848 u63 63) u127 127),Z575,Z575⟩,⟨Z1496,Z5471,Z1496,Z1496⟩,⟨(R u107 Z2440 107),(R Z6176 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3445,(R Z7146 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R Z5108 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5634 u96 96),Z1822,Z1822⟩,⟨Z2668,Z6376,Z2668,Z2668⟩,⟨Z3663,(R Z7639 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4126 u84 84) u90 90),Z189,Z189⟩,⟨Z1088,Z5253,Z1088,Z1088⟩,⟨(R Z2024 u104 104),(R (R Z5827 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2947 57),Z6652,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4658,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5378 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2299,Z6048,Z2299,Z2299⟩,⟨(R u126 Z3203 126),Z6900,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u14 Z603 14),Z4885,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1591,(R (R Z5505 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u57 Z2509 57),(R Z6228 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,(R Z7234 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z877,(R Z5134 u84 84),Z877,Z877⟩,⟨Z1838,Z5665,Z1838,Z1838⟩,⟨Z2738,(R Z6420 u98 98),Z2738,Z2738⟩,⟨Z3715,(R Z7753 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5168 u84 84),Z943,Z943⟩,⟨Z1903,Z5710,Z1903,Z1903⟩,⟨(R u62 Z2792 62),Z6484,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4274 u90 90),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R (R Z5868 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6746 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4761 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1385,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1385,Z1385⟩,⟨(R u62 Z2351 62),Z6098,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,(R Z7049 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5546,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,Z6292,Z2584,Z2584⟩,⟨Z3572,(R (R (R Z7445 u16 16) u28 28) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R (R (R Z5192 u63 63) u84 84) u127 127),Z986,Z986⟩,⟨Z1940,Z5748,Z1940,Z1940⟩,⟨(R Z2851 u63 63),(R (R Z6550 u28 28) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4383,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5334 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5980,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3071,(R (R Z6844 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u107 Z529 107),Z4807,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1461,Z5452,Z1461,Z1461⟩,⟨Z2401,Z6134,Z2401,Z2401⟩,⟨Z3386,(R Z7114 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R Z5091 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),(R Z5596 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2652,(R (R Z6334 u16 16) u108 108),Z2652,Z2652⟩,⟨Z3620,(R Z7574 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R (R Z5221 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R (R Z6612 u98 98) u104 104),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4566,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2256,(R Z6022 u116 116),Z2256,Z2256⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6888,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z583,Z4857,Z583,Z583⟩,⟨(R u126 Z1535 126),Z5484,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2465,Z6192,Z2465,Z2465⟩,⟨Z3452,(R Z7156 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5116 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,(R Z5643 u96 96),Z1826,Z1826⟩,⟨Z2680,(R Z6384 u104 104),Z2680,Z2680⟩,⟨Z3675,(R Z7701 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1097 u30 30),Z5261,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2053 u56 56),(R (R Z5837 u63 63) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2951 121),Z6664,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4678,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5391 u90 90),Z1341,Z1341⟩,⟨Z2313,Z6056,Z2313,Z2313⟩,⟨(R u126 Z3207 126),(R Z6924 u98 98),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z637,(R (R Z4893 u63 63) u127 127),Z637,Z637⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5513 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2538 121),Z6244,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,(R Z7295 u16 16),Z3521,Z3521⟩⟩,⟨⟨Z885,(R Z5140 u84 84),Z885,Z885⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5670,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨Z2744,(R Z6432 u104 104),Z2744,Z2744⟩,⟨Z3732,(R (R Z7763 u28 28) u108 108),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R (R (R Z7808 u98 98) u104 104) u108 108),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5146 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,Z5689,Z1879,Z1879⟩,⟨Z2766,Z6448,Z2766,Z2766⟩⟩,⟨⟨Z259,(R (R (R Z4187 u63 63) u84 84) u127 127),Z259,Z259⟩,⟨Z1104,(R (R Z5267 u63 63) u127 127),Z1104,Z1104⟩,⟨(R u57 Z2089 57),Z5843,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u14 Z452 14),Z4714,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1360,(R Z5399 u90 90),Z1360,Z1360⟩,⟨Z2326,Z6074,Z2326,Z2326⟩,⟨(R u126 Z3302 126),(R (R Z6936 u16 16) u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z4903 u63 63) u127 127),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5526,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6260,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,(R Z7349 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z5174 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u69 69),(R (R Z5716 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6512,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4293 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2149,Z5954,Z2149,Z2149⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6780 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z499,Z4773,Z499,Z499⟩,⟨Z1391,Z5425,Z1391,Z1391⟩,⟨(R u62 Z2362 62),Z6108,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,(R Z7071 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5077 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z5560,Z1724,Z1724⟩,⟨(R (R Z2610 u98 98) u116 116),(R Z6308 u16 16),(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,⟨Z3595,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z5198 u90 90),Z1044,Z1044⟩,⟨(R (R Z1971 u98 98) u104 104),Z5763,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u120 Z2858 120),(R Z6568 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4418 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5346 u90 90) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2234 107),Z5996,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6859 u98 98) u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4825 u63 63) u127 127),Z548,Z548⟩,⟨Z1476,Z5462,Z1476,Z1476⟩,⟨(R (R Z2426 u43 43) u63 63),Z6144,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3424,(R Z7130 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z806 u78 78),(R Z5098 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u107 Z1799 107),(R Z5606 u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2659,Z6350,Z2659,Z2659⟩,⟨Z3642,(R Z7591 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z163,Z3879,Z163,Z163⟩,⟨(R Z1075 u69 69),(R Z5241 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1997 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z6628 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4582,Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5369 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z6031,Z2261,Z2261⟩,⟨(R u126 Z3195 126),(R Z6893 u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4864,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1556,Z5492,Z1556,Z1556⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6204 u98 98),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3489,(R (R Z7165 u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5125 u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z5655,Z1831,Z1831⟩,⟨(R Z2692 u56 56),(R Z6396 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3694,(R (R Z7741 u28 28) u98 98),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3755,Z7820,(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5151 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,Z5694,Z1894,Z1894⟩,⟨Z2771,(R Z6464 u98 98),Z2771,Z2771⟩⟩,⟨⟨Z285,Z4211,Z285,Z285⟩,⟨Z1113,Z5288,Z1113,Z1113⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5852 u63 63) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2960 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4730 u63 63) u127 127),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1369,(R Z5404 u90 90),Z1369,Z1369⟩,⟨Z2336,(R Z6082 u104 104),Z2336,Z2336⟩,⟨Z3319,(R (R Z6993 u28 28) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5060 u84 84) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1666 1),Z5532,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6272,Z2560,Z2560⟩,⟨Z3550,(R (R Z7401 u16 16) u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨Z973,(R Z5179 u84 84),Z973,Z973⟩,⟨(R Z1923 u69 69),Z5734,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2816 126),(R Z6526 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4313,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5321 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,Z5964,Z2159,Z2159⟩,⟨(R u57 Z3033 57),(R Z6808 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4786 u90 90) u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5431 u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6114,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3372,(R Z7075 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5082 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1735,(R (R Z5571 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2619,(R (R Z6318 u16 16) u98 98),Z2619,Z2619⟩,⟨Z3611,(R (R Z7465 u16 16) u98 98),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R Z5206 u90 90),Z1051,Z1051⟩,⟨(R Z1975 u98 98),Z5769,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 Z2908 120),(R Z6586 u108 108),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4511 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5352 u90 90),Z1182,Z1182⟩,⟨(R (R u107 Z2238 107) u108 108),Z6008,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6874 u104 104) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4842,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1487,Z5467,Z1487,Z1487⟩,⟨(R u107 Z2432 107),(R Z6154 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3430,(R (R Z7135 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5104 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1818,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1818,Z1818⟩,⟨(R Z2663 u116 116),(R Z6363 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3649,(R (R Z7595 u28 28) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z182,(R Z3986 u90 90),Z182,Z182⟩,⟨Z1080,Z5247,Z1080,Z1080⟩,⟨(R u71 Z2021 71),Z5821,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),(R Z6640 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4646 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5375 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u43 43),(R Z6042 u16 16),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3200 126),(R Z6897 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4882 u63 63) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1574,(R (R Z5498 u63 63) u127 127),Z1574,Z1574⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6218 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3501,(R Z7184 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z866,(R Z5131 u84 84),Z866,Z866⟩,⟨Z1835,Z5659,Z1835,Z1835⟩,⟨Z2729,(R Z6410 u28 28),Z2729,Z2729⟩,⟨Z3710,(R (R Z7749 u28 28) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7834 u104 104),(R u1 Z18 1)⟩,⟨Z940,(R (R (R Z5156 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨Z1899,(R (R Z5701 u63 63) u127 127),Z1899,Z1899⟩,⟨(R u62 Z2781 62),(R Z6476 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z4251 u63 63) u127 127),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1121,(R (R Z5297 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5859 u63 63) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2964 121),Z6713,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z481,(R Z4754 u84 84),Z481,Z481⟩,⟨Z1376,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1376,Z1376⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨Z3326,(R Z7005 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5067 u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R (R Z5541 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,(R Z6280 u108 108),Z2579,Z2579⟩,⟨Z3568,(R (R Z7421 u16 16) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R (R Z5186 u63 63) u84 84) u127 127),Z980,Z980⟩,⟨Z1931,Z5741,Z1931,Z1931⟩,⟨(R Z2848 u56 56),(R (R Z6538 u28 28) u98 98),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4366 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5329 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u108 108),Z5974,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6840 u28 28) u98 98),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4795 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5444,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u126 Z2386 126),Z6124,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R Z7085 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R (R Z5580 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2635,(R Z6328 u16 16),Z2635,Z2635⟩,⟨Z3616,(R (R Z7529 u28 28) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1058,Z5215,Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z5774,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),Z6600,(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4559,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u56 56),(R Z5357 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2253,(R Z6016 u108 108),Z2253,Z2253⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6885,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z577,Z4849,Z577,Z577⟩,⟨Z1497,(R (R Z5472 u63 63) u127 127),Z1497,Z1497⟩,⟨(R Z2451 u127 127),Z6180,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3446,(R (R Z7147 u98 98) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R Z5109 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,(R (R (R Z5637 u63 63) u96 96) u127 127),Z1823,Z1823⟩,⟨Z2670,Z6378,Z2670,Z2670⟩,⟨Z3665,(R (R Z7678 u104 104) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4127 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1089,Z5254,Z1089,Z1089⟩,⟨Z2041,(R (R Z5831 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2948 57),(R Z6654 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4659,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5380 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2304,Z6050,Z2304,Z2304⟩,⟨(R u126 Z3204 126),Z6918,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4887,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1600 u96 96),(R (R Z5508 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2512 57),Z6232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R (R Z7253 u28 28) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z879,(R Z5136 u84 84),Z879,Z879⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z5666,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨Z2740,Z6424,Z2740,Z2740⟩,⟨Z3725,(R (R Z7754 u28 28) u104 104),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z5170 u84 84),Z958,Z958⟩,⟨Z1905,Z5711,Z1905,Z1905⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6488 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4275 u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1126,(R (R Z5302 u63 63) u127 127),Z1126,Z1126⟩,⟨(R u121 Z2128 121),(R (R Z5871 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4762 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1387,Z5420,Z1387,Z1387⟩,⟨(R u62 Z2354 62),Z6100,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,(R Z7058 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5547,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,(R Z6294 u16 16),Z2585,Z2585⟩,⟨Z3575,(R (R Z7446 u16 16) u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R Z5193 u90 90),Z989,Z989⟩,⟨Z1949,(R (R Z5749 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u120 Z2852 120),(R (R Z6552 u28 28) u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4391,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5336 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2226 107),Z5982,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3079,(R (R Z6846 u28 28) u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u107 Z535 107),Z4809,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1464,(R (R Z5453 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2403,Z6136,Z2403,Z2403⟩,⟨Z3388,(R Z7118 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z754,(R Z5092 u84 84),Z754,Z754⟩,⟨Z1792,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1792,Z1792⟩,⟨Z2655,(R Z6340 u16 16),Z2655,Z2655⟩,⟨Z3632,(R Z7578 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u69 69),Z5224,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2935 57),(R (R Z6614 u98 98) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4567,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5363 u90 90),Z1235,Z1235⟩,⟨Z2257,(R Z6024 u116 116),Z2257,Z2257⟩,⟨(R u62 Z3181 62),Z6889,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z584,(R (R Z4858 u63 63) u127 127),Z584,Z584⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5487 u63 63) u127 127),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6194 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3454,(R Z7158 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5117 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1827,Z1827⟩,⟨Z2681,(R Z6386 u108 108),Z2681,Z2681⟩,⟨Z3677,(R Z7734 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),Z5262,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2054 u56 56),Z5838,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2952 121),(R Z6668 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4690 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R Z5393 u90 90),Z1352,Z1352⟩,⟨Z2316,(R Z6062 u28 28),Z2316,Z2316⟩,⟨(R u126 Z3208 126),Z6925,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z638,Z4896,Z638,Z638⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5519 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6248,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,(R Z7301 u16 16),Z3522,Z3522⟩⟩,⟨⟨Z887,(R Z5141 u84 84),Z887,Z887⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z5671 u63 63) u127 127),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2757,(R Z6434 u108 108),Z2757,Z2757⟩,⟨Z3733,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R (R (R Z7810 u98 98) u104 104) u116 116),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,Z5691,Z1885,Z1885⟩,⟨Z2767,Z6452,Z2767,Z2767⟩⟩,⟨⟨(R u14 Z265 14),(R Z4191 u90 90),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨(R u57 Z2100 57),(R (R Z5846 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2957 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4715,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1363 u28 28),(R Z5401 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2330,Z6076,Z2330,Z2330⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6949 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z5057 u84 84) u90 90),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5527,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6262 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3534,(R (R Z7358 u28 28) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R Z5176 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u69 69),Z5725,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6516 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5316 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨Z3018,(R (R Z6783 u16 16) u28 28),Z3018,Z3018⟩⟩,⟨⟨Z514,Z4774,Z514,Z514⟩,⟨Z1392,Z5427,Z1392,Z1392⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6110 u16 16),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3355,(R (R Z7072 u16 16) u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5078 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z5562,Z1726,Z1726⟩,⟨(R Z2611 u98 98),(R (R Z6310 u16 16) u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3596,(R (R Z7452 u16 16) u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R Z5201 u90 90),Z1046,Z1046⟩,⟨(R (R Z1972 u98 98) u104 104),Z5766,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2863,Z6576,Z2863,Z2863⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4419 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5348 u90 90) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2235 107),(R Z5998 u98 98),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6861 u98 98) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z550,(R Z4828 u96 96),Z550,Z550⟩,⟨Z1479,(R (R Z5463 u63 63) u127 127),Z1479,Z1479⟩,⟨(R (R Z2427 u43 43) u63 63),Z6148,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3425,(R Z7131 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5100 u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u107 Z1805 107),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2660 u116 116),Z6354,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3644,(R (R Z7592 u28 28) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,⟨Z1076,(R Z5243 u96 96),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z5817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z6632,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4586 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5371 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2262,Z6032,Z2262,Z2262⟩,⟨(R u126 Z3197 126),Z6894,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4866,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1558,(R (R Z5493 u63 63) u127 127),Z1558,Z1558⟩,⟨(R (R Z2502 u104 104) u108 108),Z6208,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3491,(R Z7167 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,Z5656,Z1832,Z1832⟩,⟨Z2719,Z6398,Z2719,Z2719⟩,⟨Z3696,(R (R Z7742 u28 28) u98 98),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R (R Z7823 u104 104) u108 108),(R u1 Z15 1)⟩,⟨Z917,(R Z5152 u84 84),Z917,Z917⟩,⟨Z1895,Z5696,Z1895,Z1895⟩,⟨Z2772,Z6468,Z2772,Z2772⟩⟩,⟨⟨Z286,Z4215,Z286,Z286⟩,⟨Z1114,(R (R Z5291 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z5855,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6700 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4731 u63 63) u127 127),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1372,(R Z5406 u90 90),Z1372,Z1372⟩,⟨Z2339,(R Z6084 u104 104),Z2339,Z2339⟩,⟨Z3322,(R Z6995 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z659 14),(R Z5062 u84 84),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u1 Z1668 1),Z5534,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2572,(R Z6274 u104 104),Z2572,Z2572⟩,⟨Z3563,(R (R Z7409 u16 16) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,(R Z5181 u84 84),Z974,Z974⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6532,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4315,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5325 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2161,Z5968,Z2161,Z2161⟩,⟨(R u121 Z3046 121),(R Z6825 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4788 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5439 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2377 126),Z6115,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,(R (R Z7077 u16 16) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5083 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1738,Z5572,Z1738,Z1738⟩,⟨Z2620,(R (R Z6319 u16 16) u98 98),Z2620,Z2620⟩,⟨Z3613,(R (R (R Z7484 u16 16) u108 108) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1053,Z1053⟩,⟨(R (R Z1976 u98 98) u104 104),Z5770,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u120 Z2913 120),(R Z6588 u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4515,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1183,(R Z5353 u90 90),Z1183,Z1183⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6010 u104 104),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3124,(R (R Z6876 u104 104) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z573,Z4844,Z573,Z573⟩,⟨Z1490,Z5468,Z1490,Z1490⟩,⟨(R u107 Z2434 107),(R Z6162 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3433,(R Z7136 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z811,(R Z5105 u84 84),Z811,Z811⟩,⟨Z1819,(R Z5628 u96 96),Z1819,Z1819⟩,⟨(R Z2664 u116 116),(R Z6370 u98 98),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3651,(R Z7596 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z185,Z4010,Z185,Z185⟩,⟨Z1082,Z5248,Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R (R Z5822 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z6644,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4650,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5376 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2268,(R Z6044 u16 16),Z2268,Z2268⟩,⟨(R u126 Z3201 126),Z6898,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z4883,Z599,Z599⟩,⟨(R Z1579 u63 63),(R (R Z5502 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2506 u104 104) u108 108),Z6224,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3503,(R (R Z7192 u16 16) u28 28),Z3503,Z3503⟩⟩,⟨⟨Z873,(R Z5132 u84 84),Z873,Z873⟩,⟨Z1836,Z5661,Z1836,Z1836⟩,⟨Z2732,(R Z6412 u28 28),Z2732,Z2732⟩,⟨Z3712,(R (R Z7750 u28 28) u108 108),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R (R (R Z7844 u104 104) u108 108) u116 116),(R u65 Z19 65)⟩,⟨Z941,(R Z5165 u84 84),Z941,Z941⟩,⟨Z1900,(R (R Z5704 u63 63) u127 127),Z1900,Z1900⟩,⟨(R u62 Z2789 62),(R Z6478 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z4255 u90 90),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1123,Z5298,Z1123,Z1123⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5862 u63 63) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2965,(R Z6738 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4756 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1378,(R Z5413 u90 90),Z1378,Z1378⟩,⟨Z2346,(R Z6094 u116 116),Z2346,Z2346⟩,⟨Z3327,(R Z7038 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5068 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1700 65),Z5544,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6284,Z2581,Z2581⟩,⟨Z3569,(R (R Z7442 u16 16) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5188 u84 84),Z982,Z982⟩,⟨Z1934,(R (R Z5742 u63 63) u127 127),Z1934,Z1934⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6542 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4367 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5330 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5976,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u121 Z3059 121),(R Z6841 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z525,(R Z4797 u90 90),Z525,Z525⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5447,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2388 126),(R Z6130 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,(R Z7097 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5089 u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),(R (R Z5583 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2637,(R (R Z6330 u16 16) u104 104),Z2637,Z2637⟩,⟨Z3618,(R (R Z7544 u98 98) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1062,Z5216,Z1062,Z1062⟩,⟨(R u7 Z1986 7),Z5775,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6604 u98 98),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4562,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),(R Z5358 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2254,Z6018,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6886 u16 16),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z578,Z4852,Z578,Z578⟩,⟨Z1498,Z5481,Z1498,Z1498⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨Z3447,(R (R Z7150 u98 98) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z840 65),(R Z5110 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,(R Z5639 u96 96),Z1824,Z1824⟩,⟨Z2674,Z6380,Z2674,Z2674⟩,⟨Z3670,(R Z7688 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4131 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1092,(R (R Z5257 u63 63) u127 127),Z1092,Z1092⟩,⟨Z2048,Z5833,Z2048,Z2048⟩,⟨(R u121 Z2949 121),(R Z6656 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4670 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2308,Z6052,Z2308,Z2308⟩,⟨(R u126 Z3205 126),Z6920,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4888 u63 63) u127 127),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5509 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6236 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z7261 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z882,(R (R (R Z5137 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5667,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2741,Z6428,Z2741,Z2741⟩,⟨Z3727,(R (R Z7755 u28 28) u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R (R (R Z5171 u63 63) u84 84) u127 127),Z961,Z961⟩,⟨Z1909,Z5712,Z1909,Z1909⟩,⟨(R u126 Z2803 126),Z6492,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4283 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1127,(R (R Z5306 u63 63) u127 127),Z1127,Z1127⟩,⟨Z2136,(R Z5923 u98 98),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6774 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4763 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1388,Z5421,Z1388,Z1388⟩,⟨(R u62 Z2356 62),Z6102,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,(R Z7064 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5073 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1706 u98 98),Z5549,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2586,(R Z6296 u16 16),Z2586,Z2586⟩,⟨Z3589,(R (R Z7447 u16 16) u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z992 u28 28),(R Z5194 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1950,(R (R Z5752 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u120 Z2854 120),(R (R Z6554 u28 28) u108 108),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4399,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2230 107),Z5984,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3092 u64 64),(R Z6852 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4812 u63 63) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1469 u30 30),Z5454,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2405,(R Z6138 u98 98),Z2405,Z2405⟩,⟨Z3390,(R Z7124 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z791,(R Z5095 u84 84),Z791,Z791⟩,⟨(R u107 Z1793 107),(R Z5598 u96 96),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2656,(R (R Z6342 u16 16) u116 116),Z2656,Z2656⟩,⟨Z3633,(R Z7588 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R Z1072 u69 69),Z5231,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1993 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2936 57),(R Z6620 u98 98),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4570,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R Z5366 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z6028,Z2258,Z2258⟩,⟨(R u62 Z3182 62),Z6890,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z586,Z4861,Z586,Z586⟩,⟨Z1553,Z5488,Z1553,Z1553⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6196 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3456,(R Z7159 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5121 u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R Z5648 u96 96),Z1828,Z1828⟩,⟨Z2682,Z6390,Z2682,Z2682⟩,⟨Z3689,(R (R Z7737 u28 28) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),Z5263,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),Z5839,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2953 121),Z6672,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,(R (R Z4691 u63 63) u127 127),Z436,Z436⟩,⟨Z1353,(R Z5395 u90 90),Z1353,Z1353⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨(R u126 Z3209 126),Z6926,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z641,(R (R Z4897 u63 63) u127 127),Z641,Z641⟩,⟨(R Z1605 u127 127),(R (R (R Z5520 u63 63) u96 96) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),Z6252,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z7322 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z897,(R Z5142 u84 84),Z897,Z897⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R Z5686 u63 63) u127 127),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨Z2758,(R Z6436 u108 108),Z2758,Z2758⟩,⟨Z3735,(R (R Z7765 u28 28) u108 108),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36850 ok36850)
