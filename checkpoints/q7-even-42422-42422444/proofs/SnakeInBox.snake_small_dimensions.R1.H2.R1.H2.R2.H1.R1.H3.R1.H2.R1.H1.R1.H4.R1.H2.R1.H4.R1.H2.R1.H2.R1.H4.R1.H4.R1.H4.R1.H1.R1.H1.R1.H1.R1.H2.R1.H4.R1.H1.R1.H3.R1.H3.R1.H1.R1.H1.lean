import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 720658410730946582) (lf 57349)) (node (lf 3691307043) (lf 1117012563684425818) (lf 3691307043) (lf 3691307043)) (node (lf 12027736546106338197510) (lf 8043699250522946633782) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678058756990325784612) (lf 1103500669115629636) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1155085) (lf 3342703) (lf 101165808025632) (lf 1155085)) (node (lf 16040452267) (lf 981890277923356696) (lf 16040452267) (lf 16040452267)) (node (lf 112713499443340) (lf 8486403099391829803072) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114718439) (lf 999887084514967560) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 116553870049291) (lf 7674737338654227218470) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 954868679756480556) (lf 34638576115739) (lf 34638576115739)) (node (lf 102762974726246480931749908) (lf 1026943874033811532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775325369) (lf 1071965570347876360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228128799) (lf 1035930175722176523) (lf 936856481612562500) (lf 4228128799)) (node (lf 141300197744801) (lf 1026926274868150324) (lf 141300197744801) (lf 141300197744801)) (node (lf 122060489244874) (lf 1103464382010146836) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326217) (lf 972854492306014220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335429) (lf 3547567) (lf 7305793441184017317910) (lf 1335429)) (node (lf 7046832167) (lf 1144039658134208523) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964745) (lf 8486529194683838267446) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 882782497342062600) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 3375485) (lf 7305658340891777351716) (lf 647215)) (node (lf 3959840803) (lf 1026937269984591896) (lf 3959840803) (lf 3959840803)) (node (lf 16040730831) (lf 8486484164185122619456) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 891803990382395400) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 100064618266676) (lf 909820590197129258) (lf 12282159251)) (node (lf 12953559227) (lf 981896874993221676) (lf 12953559227) (lf 12953559227)) (node (lf 14967054487) (lf 1144037464882528340) (lf 14967054487) (lf 14967054487)) (node (lf 2007229) (lf 6051198665889813790732) (lf 2007229) (lf 2007229))) (node (node (lf 14966579351) (lf 1144019866924613643) (lf 936859780147445834) (lf 14966579351)) (node (lf 5033730115) (lf 1035940071326974004) (lf 5033730115) (lf 5033730115)) (node (lf 15101321423) (lf 1103478676064174106) (lf 15101321423) (lf 15101321423)) (node (lf 3277077) (lf 7231844334202947633172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 7453223280784909303834) (lf 4630585349)) (node (lf 11745452195) (lf 125351036813336) (lf 11745452195) (lf 11745452195)) (node (lf 972891882211819716) (lf 8043681238323460374586) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7047274569) (lf 999880487445102600) (lf 7047274569) (lf 7047274569))) (node (node (lf 7600842271574581133446) (lf 9060122648) (lf 972878685588357156) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 1144040757645852696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14027448521) (lf 8412634141893413404744) (lf 14027448521) (lf 14027448521)) (node (lf 1859763) (lf 891809487940616200) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 15033524276) (lf 891820490707484740) (lf 50031738707987)) (node (lf 140200686117051) (lf 126458870415404) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108007568218308758) (lf 9372063002007264231514) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153061708849987774) (lf 6051225687487578062860) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2617548835) (lf 1117002666804314123) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 136354475212852) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 1103496268921569316) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 792714905257377812) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3244383) (lf 7969903251635556663322) (lf 581639)) (node (lf 3288719403) (lf 837769590141796376) (lf 3288719403) (lf 3288719403)) (node (lf 8043708269824413548682) (lf 9150566947541339553850) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639370194458083372) (lf 855768595756695560) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 14027071633) (lf 126452897726488) (lf 855785095410728998) (lf 14027071633)) (node (lf 135802505322663) (lf 954863182198259756) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916739) (lf 1035951073020133448) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 936853181466918920) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684894363) (lf 1026920777309929483) (lf 122058139566174) (lf 12684894363)) (node (lf 9371810785588751483038) (lf 1116992771199516724) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136903762026697) (lf 134700912082952) (lf 136903762026697) (lf 136903762026697)) (node (lf 3219847) (lf 828753600296828940) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 1026937272601968724) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 7379562420672666271798) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024035) (lf 1103496269726875696) (lf 6913024035) (lf 6913024035)) (node (lf 3326251) (lf 891794097059708948) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548869) (lf 3522875) (lf 828753600967917590) (lf 548869)) (node (lf 88859811120685952352403462) (lf 125359358771211) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 8043735279319965663286) (lf 15503777987) (lf 15503777987)) (node (lf 134155788370116) (lf 134703462809670) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112709673787525) (lf 3424627) (lf 7453376406470775062560) (lf 112709673787525)) (node (lf 1450033) (lf 1144019866924613656) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 8043699256020504772672) (lf 5436465223) (lf 5436465223)) (node (lf 17248936145) (lf 792723697592205320) (lf 17248936145) (lf 17248936145))) (node (node (lf 10182836929063844724740) (lf 15032745995) (lf 7674755353052736733222) (lf 10182836929063844724740)) (node (lf 11585104751532957843482) (lf 1035933474257109036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 117112149942421) (lf 9150611993433217990732) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302812229816) (lf 111057654333448) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6375596059) (lf 1144016568389681163) (lf 7674755370644922777670) (lf 6375596059)) (node (lf 106115288670369) (lf 918844280247222324) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241869909) (lf 134702523645972) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 7231799298206673846292) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3211591) (lf 7674755344256643710998) (lf 1335431)) (node (lf 7046733833) (lf 1117019160754192486) (lf 7046733833) (lf 7046733833)) (node (lf 44535120437257) (lf 9372062982216054931510) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 972854491231649800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 3473789) (lf 8781397866791225835556) (lf 1302673)) (node (lf 12282388627) (lf 123159932780568) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 1035951072483262528) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 999890383049900040) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 105557411659787) (lf 101166881767472) (lf 13745439023113)) (node (lf 35738356244535) (lf 1144026463994478636) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967005383) (lf 9150621005030519259220) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529118) (lf 828743704692031500) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10625612834976808763408) (lf 981894678989979720) (lf 999910174930747466) (lf 10625612834976808763408)) (node (lf 14161584323) (lf 123159530078260) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862815) (lf 1103478676466827296) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 720657311219318804) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 7453250302382673575962) (lf 4630683653)) (node (lf 26941055131685) (lf 100059182432280) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761216090310) (lf 9150485882748046737466) (lf 118761216090310) (lf 118761216090310)) (node (lf 8121032777) (lf 747680004065902600) (lf 8121032777) (lf 8121032777))) (node (node (lf 3288473613) (lf 102263909990424) (lf 7674737337554715590692) (lf 3288473613)) (node (lf 101717107957927) (lf 105557411659820) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206733) (lf 8043735289215570313288) (lf 15101206733) (lf 15101206733)) (node (lf 958565) (lf 96764002959368) (lf 958565) (lf 958565))) (node (node (lf 10404369013426299748362) (lf 126450682724363) (lf 972886383511928902) (lf 10404369013426299748362)) (node (lf 140200686117039) (lf 1117018059967332396) (lf 140200686117039) (lf 140200686117039)) (node (lf 66526426865689) (lf 1117019166458445926) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105599) (lf 7305604284502109274124) (lf 2105599) (lf 2105599))) (node (node (lf 6644097059) (lf 1144024265844047944) (lf 6644097059) (lf 6644097059)) (node (lf 117111478853827) (lf 1144039658134208564) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345441441) (lf 1103478676869480486) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211559) (lf 936849887495585812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1677860873) (lf 3514795) (lf 936833391868379162) (lf 1677860873)) (node (lf 3154468903) (lf 1026920777309929496) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 1117015865373425722) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493358686254) (lf 936833390257324040) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1543675923) (lf 136348502523928) (lf 936849888703545382) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1144014369366392876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 9150611991234194735176) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 891820483057057800) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805747853) (lf 864793387331960843) (lf 7969903271426765963326) (lf 10805747853)) (node (lf 35738356162593) (lf 954865381221548084) (lf 35738356162593) (lf 35738356162593)) (node (lf 52233044189211) (lf 16443179016) (lf 52233044189211) (lf 52233044189211)) (node (lf 3285391) (lf 828755799320117260) (lf 3285391) (lf 3285391))) (node (node (lf 3557072901) (lf 1117009264881107028) (lf 3557072901) (lf 3557072901)) (node (lf 7822338331541218279556) (lf 8412580088802280210486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 134702926594110) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 909808495569223700) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3277119) (lf 747680008495218710) (lf 548875)) (node (lf 1035923583015338118) (lf 136354475212811) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 1008926175512969270) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 134704670769240) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3408249) (lf 7969903254934091546656) (lf 253969)) (node (lf 35737416605713) (lf 1026930672914726936) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 9371864829330008408128) (lf 6375989323) (lf 6375989323)) (node (lf 17181819088) (lf 936838887815544840) (lf 17181819088) (lf 17181819088))) (node (node (lf 116558232961156) (lf 126452897726508) (lf 936839988938145830) (lf 116558232961156)) (node (lf 103916399583387) (lf 954873077803057196) (lf 103916399583387) (lf 103916399583387)) (node (lf 9002984002601856041108) (lf 1008926177526235220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007707) (lf 114356189265928) (lf 1007707) (lf 1007707))) (node (node (lf 10805829787) (lf 981890281211904064) (lf 7969930297422576746566) (lf 10805829787)) (node (lf 7121298999747529801888) (lf 1026930672914726964) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69825364451407) (lf 1103475377260806166) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 8191029990041315360788) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8781559988681230073878) (lf 1597579)) (node (lf 1333122667527847944) (lf 3490021400) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 48933703852041) (lf 8043645209526441345082) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108012517094375590) (lf 738671705165299720) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 3383707) (lf 828759099465662500) (lf 1433739)) (node (lf 1387172460461703204) (lf 125359358771224) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 44535523156041) (lf 9150611986836148224064) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023669) (lf 855777391849848840) (lf 2023669) (lf 2023669))) (node (node (lf 48929945346057) (lf 112155286732811) (lf 891809490222497840) (lf 48929945346057)) (node (lf 69823350956063) (lf 1035944469373550636) (lf 69823350956063) (lf 69823350956063)) (node (lf 14966907031) (lf 1035951074228093018) (lf 14966907031) (lf 14966907031)) (node (lf 141304358953151) (lf 7453151215494289850380) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15100813471) (lf 123158725222472) (lf 999917871512141912) (lf 15100813471)) (node (lf 15235342531) (lf 1144030862041055284) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612319) (lf 134700912672800) (lf 140202699612319) (lf 140202699612319)) (node (lf 3490073) (lf 8781388850795878055956) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 909828290133966874) (lf 11074183301)) (node (lf 59926403964965) (lf 112155286732824) (lf 59926403964965) (lf 59926403964965)) (node (lf 12175202411205714526218) (lf 9150503897146556252218) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15235375275) (lf 909809593067159560) (lf 15235375275) (lf 15235375275))) (node (node (lf 5435957257) (lf 116557292929048) (lf 972867686445547556) (lf 5435957257)) (node (lf 135802505339063) (lf 119852807651372) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085524113) (lf 9150539933640156676168) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 111063023042568) (lf 2007269) (lf 2007269))) (node (node (lf 12550627475) (lf 139646432870411) (lf 972888582535184458) (lf 12550627475)) (node (lf 140200551866551) (lf 1144050653250650156) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101272277) (lf 9371981942711529554020) (lf 15101272277) (lf 15101272277)) (node (lf 17249018081) (lf 6125057699778824273932) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013838499) (lf 1026932871938015243) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 7379535399074901999670) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564909216) (lf 134701315325990) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408169) (lf 8191210134026410508308) (lf 3408169) (lf 3408169)))) (node (node (node (lf 106507) (lf 3506533) (lf 7305658338692754096160) (lf 106507)) (node (lf 7449468967) (lf 900822184887795736) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939107644646129676) (lf 9371972912422530613306) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958119) (lf 765699900402040840) (lf 1958119) (lf 1958119))) (node (node (lf 10403094675) (lf 100059182366731) (lf 1071957877524906022) (lf 10403094675)) (node (lf 136902151184567) (lf 954865381221548076) (lf 136902151184567) (lf 136902151184567)) (node (lf 48933972369429) (lf 9372062992111659581512) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023655) (lf 999906875724562440) (lf 2023655) (lf 2023655))) (node (node (lf 87971266199692) (lf 918836583665713163) (lf 972881980096708670) (lf 87971266199692)) (node (lf 106115691421881) (lf 1035930175722176564) (lf 106115691421881) (lf 106115691421881)) (node (lf 104576584825608357357961290) (lf 134703730999304) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 7969786150348663422988) (lf 3449251) (lf 3449251))) (node (node (lf 11074289796) (lf 123159932780551) (lf 11074289796) (lf 11074289796)) (node (lf 8412670172896167501956) (lf 7527172402059630149686) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859779) (lf 134704134553680) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 999880488116797460) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 936849887629803542) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 1035953265466703883) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852103) (lf 9371927874227233570870) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 738667307118723080) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 3506553) (lf 936836690403262496) (lf 385035)) (node (lf 1466419) (lf 1026932871938015256) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 9150539929242110165056) (lf 7449862223) (lf 7449862223)) (node (lf 17181573296) (lf 792724797103849480) (lf 17181573296) (lf 17181573296))) (node (node (lf 10256524826167014998022) (lf 136347495268363) (lf 1071947978162110502) (lf 10256524826167014998022)) (node (lf 855787295844221082) (lf 1035937872303685676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564352199) (lf 9371927890719907987540) (lf 14564352199) (lf 14564352199)) (node (lf 893021) (lf 130849266532360) (lf 893021) (lf 893021))) (node (node (lf 10671579287) (lf 1026926277485690944) (lf 999907975907491910) (lf 10671579287)) (node (lf 9445602264933327044768) (lf 954875276826345524) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321435) (lf 1103500666028621846) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 6125039689778361270292) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 6272613645666841002010) (lf 7158066364012550996100)) (node (lf 32438613270563) (lf 112155286667288) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455614661) (lf 9150449853951027707962) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273498697) (lf 891794094777597960) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695879) (lf 9059893259) (lf 7969786163542802956324) (lf 1695879)) (node (lf 1499191) (lf 1035953265466703896) (lf 1499191) (lf 1499191)) (node (lf 1513254010252492816) (lf 9372062987713613070400) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023651) (lf 972870983906312200) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233353) (lf 119856096297012) (lf 909831590682116158) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 1026940568519524396) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999917878626533526) (lf 9150612001129799385178) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 140204310257855) (lf 666609717644263436) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15101075617) (lf 1035937872303685643) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 1117012562409111604) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 134702523777060) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 7969741118750436147220) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3391835) (lf 882790196339834906) (lf 1105927)) (node (lf 11068532859376786292748) (lf 125351036878872) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698520779) (lf 9150539925943575281722) (lf 14698520779) (lf 14698520779)) (node (lf 15168258218) (lf 82470351585288) (lf 15168258218) (lf 15168258218))) (node (node (lf 10805715085) (lf 15032582155) (lf 828759099599880230) (lf 10805715085)) (node (lf 105015642841255) (lf 139646432870444) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 8486484168583169130568) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 12348882952) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 918834384642424843) (lf 114361558171728) (lf 120409073868947)) (node (lf 140200551833759) (lf 981884780365135924) (lf 140200551833759) (lf 140200551833759)) (node (lf 16711950553) (lf 134703328747588) (lf 16711950553) (lf 16711950553)) (node (lf 17248821441) (lf 7453223273088327909388) (lf 17248821441) (lf 17248821441))) (node (node (lf 15235080355) (lf 123159530496084) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 8412553067204515938358) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 134702523875376) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 7453376399873705295892) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155211) (lf 3457383) (lf 7453250305681208459296) (lf 1155211)) (node (lf 12819243183) (lf 1035930175722176536) (lf 12819243183) (lf 12819243183)) (node (lf 114912724033677) (lf 7822320312737077985344) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 891800691847462920) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 105557411594251) (lf 7305793449980110340134) (lf 12013723795)) (node (lf 16644513974) (lf 1035930175722176556) (lf 16644513974) (lf 16644513974)) (node (lf 51132995510293) (lf 1008926176989364300) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872496543863466164312) (lf 936857579513495560) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103364831641740) (lf 123157785665594) (lf 891820485338775620) (lf 103364831641740)) (node (lf 106115691389089) (lf 918839882200645684) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245066955) (lf 16442523656) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 999900281742016524) (lf 3178761) (lf 3178761))) (node (node (lf 125355399856260) (lf 1035947770123173978) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027628456416746422278) (lf 8486403093894271664182) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930430971941) (lf 1103492972131467326) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359031) (lf 828750302432985110) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 6125057705276382412822) (lf 90117)) (node (lf 3691372583) (lf 1144034161180262490) (lf 3691372583) (lf 3691372583)) (node (lf 13490512067) (lf 1008918478931460150) (lf 13490512067) (lf 13490512067)) (node (lf 107598678076771388835266596) (lf 134703328591940) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 7453340377673756033056) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 123158187737112) (lf 12819226791) (lf 12819226791)) (node (lf 114362968211596) (lf 9150485886046581620800) (lf 114362968211596) (lf 114362968211596)) (node (lf 16040911055) (lf 87967909806088) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 119852807585799) (lf 7969885243834116915238) (lf 1220629)) (node (lf 34638576050203) (lf 981890277923356716) (lf 34638576050203) (lf 34638576050203)) (node (lf 102762974726248130400518164) (lf 1035951073288568908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303956054201) (lf 936859778536783880) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6375612447) (lf 1035930178205564986) (lf 972885278631592004) (lf 6375612447)) (node (lf 106115557171377) (lf 1035933474257109044) (lf 106115557171377) (lf 106115557171377)) (node (lf 122060489244826) (lf 1103469879568367636) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178765) (lf 5903633724897170210836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597573) (lf 3195205) (lf 882787997316579350) (lf 1597573)) (node (lf 7046750217) (lf 1144039659006836836) (lf 7046750217) (lf 7046750217)) (node (lf 57729259986953) (lf 9371972910223507357750) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 891789696731021320) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 3391869) (lf 7453232293481722200100) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 1035944469373550616) (lf 3959840787) (lf 3959840787)) (node (lf 13893198023) (lf 9150566950839874437184) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 909818389160312840) (lf 1007715) (lf 1007715))) (node (node (lf 12282224791) (lf 100059182432267) (lf 972870984980430890) (lf 12282224791)) (node (lf 1548475) (lf 123158993141804) (lf 1548475) (lf 1548475)) (node (lf 16577667271) (lf 8486529211176512684116) (lf 16577667271) (lf 16577667271)) (node (lf 17181868220) (lf 6124985642184786214924) (lf 17181868220) (lf 17181868220))) (node (node (lf 14966841503) (lf 918844284475113544) (lf 8191327257303536304202) (lf 14966841503)) (node (lf 5033746499) (lf 1117004865827602484) (lf 5033746499) (lf 5033746499)) (node (lf 17114603743) (lf 1103492969715548186) (lf 17114603743) (lf 17114603743)) (node (lf 3326229) (lf 7305631310497920057364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 828753601236353050) (lf 1409392645)) (node (lf 12550791339) (lf 126450682658840) (lf 12550791339) (lf 12550791339)) (node (lf 972891882211819716) (lf 1008916280176607290) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66527500738633) (lf 81370839941128) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 9328558104) (lf 101166076461092) (lf 1187857)) (node (lf 11437512780695877238806) (lf 1144050653250650136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101206735) (lf 8486421118188385828936) (lf 15101206735) (lf 15101206735)) (node (lf 1728691) (lf 909823886718533640) (lf 1728691) (lf 1728691))) (node (node (lf 10404224882845061103626) (lf 125351036878859) (lf 107764488405060) (lf 10404224882845061103626)) (node (lf 106115691372719) (lf 136354475212844) (lf 106115691372719) (lf 106115691372719)) (node (lf 1777753) (lf 1035953273654001764) (lf 1777753) (lf 1777753)) (node (lf 1153061708313116862) (lf 6125012663782550487052) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 2885984291) (lf 1117002668079775816) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 139653010145332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490593) (lf 1103500666968145956) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244321) (lf 855785094202769428) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3277151) (lf 8191264180520473935898) (lf 1237127)) (node (lf 3288719399) (lf 864791188308672536) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 9371927876426256826426) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 882790193923571720) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 126450682494987) (lf 882806693175001126) (lf 14027202705)) (node (lf 135802505322647) (lf 123157516566572) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 1117015866312949832) (lf 14295916691) (lf 14295916691)) (node (lf 17114800375) (lf 972881979022753800) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094669) (lf 1035927978913873974) (lf 7453376422963449479230) (lf 10403094669)) (node (lf 9371810785588483047582) (lf 1144014369366392884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136904298930377) (lf 134701180551176) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 7305658327697637818380) (lf 3227907) (lf 3227907))) (node (node (lf 3557072931) (lf 1035944471588290644) (lf 3557072931) (lf 3557072931)) (node (lf 125907840311429) (lf 7527136373262611120182) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 1103500667773452336) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 7674755343157132083220) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548871) (lf 3162431) (lf 7305658333195195957270) (lf 548871)) (node (lf 127005875298467) (lf 126458870685798) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503843527) (lf 1008922876978036790) (lf 15503843527) (lf 15503843527)) (node (lf 134155788370084) (lf 1103500669518282826) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 13758505101) (lf 3506547) (lf 7969885240535582031904) (lf 13758505101)) (node (lf 3288719405) (lf 918844280247222296) (lf 3288719405) (lf 3288719405)) (node (lf 6376005711) (lf 1008918479602548800) (lf 6376005711) (lf 6376005711)) (node (lf 17248936113) (lf 101166075904008) (lf 17248936113) (lf 17248936113))) (node (node (lf 10182981044251920580612) (lf 125351036813319) (lf 7969903258232626429990) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 1116998268757737516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 119311307415701) (lf 9371972922318135263308) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 1071967769371164680) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112407) (lf 1144016569262653498) (lf 7969903275824812474438) (lf 4228112407)) (node (lf 141300197695665) (lf 954873077803057204) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241869901) (lf 134700107366420) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 7305586274501646270484) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3227975) (lf 7969903249436533407766) (lf 1597575)) (node (lf 7046832137) (lf 1144040757645852683) (lf 7046832137) (lf 7046832137)) (node (lf 48933166948361) (lf 7379562422871689527354) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 76972793364488) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 3506557) (lf 6494019616045590200356) (lf 1433745)) (node (lf 12550824099) (lf 1026940568519524376) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 1117015865776078912) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 91266444738568) (lf 811059) (lf 811059))) (node (node (lf 48929945346069) (lf 109960223064116) (lf 882802290967740464) (lf 48929945346069)) (node (lf 69823350956091) (lf 981901273039798316) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967005335) (lf 9371981933915436531796) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902529086) (lf 7010429357724455305228) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297054836638023696) (lf 981894679258415176) (lf 8781650089261079969866) (lf 1297054836638023696)) (node (lf 15235326147) (lf 1026937269984591924) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 134702523744288) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 828752501322055700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 7674611231267590848538) (lf 10000375941)) (node (lf 26941055131661) (lf 102258474123288) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761216090308) (lf 9371846811632964010042) (lf 118761216090308) (lf 118761216090308)) (node (lf 16040878283) (lf 101165136265224) (lf 16040878283) (lf 16040878283))) (node (node (lf 5435957261) (lf 105562176487448) (lf 891802893152731172) (lf 5435957261)) (node (lf 101717107957911) (lf 109955995041836) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556881) (lf 1008922878185996360) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 104465953177608) (lf 958549) (lf 958549))) (node (node (lf 85232590957989897410068490) (lf 126453166161972) (lf 108864000032838) (lf 85232590957989897410068490)) (node (lf 140200686117023) (lf 1144039658134208556) (lf 140200686117023) (lf 140200686117023)) (node (lf 66526426767385) (lf 1144040764222718054) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067233) (lf 7453178237092054122508) (lf 17249067233) (lf 17249067233))) (node (node (lf 3422904355) (lf 981896874993221643) (lf 3422904355) (lf 3422904355)) (node (lf 125907571876035) (lf 1117019159478976564) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345375905) (lf 134702523793446) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227943) (lf 999900282278887444) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899151881) (lf 3391845) (lf 972862188887408666) (lf 4899151881)) (node (lf 4228243499) (lf 1116992771199516696) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 1144037463137697850) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648386740299874350) (lf 972862187813158920) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1812111379) (lf 136348770959384) (lf 972878685722574886) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 864793387331960876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569923) (lf 9371972920119112007752) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 909834881834975240) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684894357) (lf 864793392365174842) (lf 8191264200311683235902) (lf 12684894357)) (node (lf 175926223028272) (lf 981886979388424244) (lf 175926223028272) (lf 175926223028272)) (node (lf 51133398278171) (lf 134702925594632) (lf 51133398278171) (lf 51133398278171)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163))) (node (node (lf 6778429477) (lf 1117009263874179083) (lf 6778429477) (lf 6778429477)) (node (lf 8412634141899923931268) (lf 8486367065097252634678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 134703329247300) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 8781559987581718446100) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3309887) (lf 7231916392896497319958) (lf 286739)) (node (lf 1035927981061849222) (lf 139653010219134) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 8412697182392592056374) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273482279) (lf 134705073422430) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 385041) (lf 3424633) (lf 8191264183819008819232) (lf 385041)) (node (lf 12953460911) (lf 1035937872303685656) (lf 12953460911) (lf 12953460911)) (node (lf 7449731147) (lf 1008922877649125440) (lf 7449731147) (lf 7449731147)) (node (lf 17181819056) (lf 90166933094408) (lf 17181819056) (lf 17181819056))) (node (node (lf 1237015) (lf 126450682658827) (lf 972868785957175334) (lf 1237015)) (node (lf 105015911276715) (lf 981894675969933356) (lf 105015911276715) (lf 105015911276715)) (node (lf 1098995421161226388) (lf 8412697198885266473044) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007675) (lf 118754235842568) (lf 1007675) (lf 1007675))) (node (node (lf 10805829783) (lf 123158188318784) (lf 936857581124190278) (lf 10805829783)) (node (lf 9445602264933595545776) (lf 1035937872303685684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1576312102422429726) (lf 134702523662358) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3244303) (lf 675621314945531924) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3457353) (lf 936831192845123606) (lf 1335443)) (node (lf 1333122667527831560) (lf 102258474057752) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 57729796874249) (lf 1008911882130030650) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720617126) (lf 747678904554258440) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695883) (lf 3408255) (lf 7010555471708161441828) (lf 1695883)) (node (lf 1387172460461703188) (lf 126458870415384) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12396576851988690042896) (lf 9371972915721065496640) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 891806189405683720) (lf 2007267) (lf 2007267))) (node (node (lf 18143619751945) (lf 116553870114823) (lf 909823888732012592) (lf 18143619751945)) (node (lf 69823216705591) (lf 1117009263874179116) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577716375) (lf 1117015867520909402) (lf 16577716375) (lf 16577716375)) (node (lf 141304358887647) (lf 7674512144379207122956) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454623) (lf 1026930675263766600) (lf 1071978764487688286) (lf 123708011454623)) (node (lf 14161633475) (lf 123159932780596) (lf 14161633475) (lf 14161633475)) (node (lf 17114587343) (lf 1103473179177041956) (lf 17114587343) (lf 17114587343)) (node (lf 3162395) (lf 6494001592850987663380) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 101165405372442) (lf 13221666949)) (node (lf 26941055082509) (lf 116553870114840) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 8043735281518988918842) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973761226) (lf 936831191234035720) (lf 15973761226) (lf 15973761226))) (node (node (lf 3288604689) (lf 119855827861528) (lf 1071946878650482724) (lf 3288604689)) (node (lf 101717107859607) (lf 15032811564) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027399313) (lf 9371900862525073948744) (lf 14027399313) (lf 14027399313)) (node (lf 2007253) (lf 114361557975048) (lf 2007253) (lf 2007253))) (node (node (lf 14698111123) (lf 837769595577647158) (lf 999910180299456586) (lf 14698111123)) (node (lf 140200551866543) (lf 837769590141796404) (lf 140200551866543) (lf 140200551866543)) (node (lf 14564368585) (lf 9372063007504822370404) (lf 14564368585) (lf 14564368585)) (node (lf 17249018049) (lf 6272631652368769122316) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235063971) (lf 1035940071326973963) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 7527109351664846848054) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564843680) (lf 1103478677137915946) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457321) (lf 7305793440084505690132) (lf 3457321) (lf 3457321)))) (node (node (node (lf 221195) (lf 3539301) (lf 7453232291282698944544) (lf 221195)) (node (lf 7449600047) (lf 981886979388424216) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082885) (lf 9150620990736868098106) (lf 114912724082885) (lf 114912724082885)) (node (lf 2089199) (lf 101165807435784) (lf 2089199) (lf 2089199))) (node (node (lf 12013707411) (lf 102258474057739) (lf 7305766428382346068006) (lf 12013707411)) (node (lf 12886417590) (lf 981886979388424236) (lf 12886417590) (lf 12886417590)) (node (lf 46734814781461) (lf 1008922878454431820) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 107759119400968) (lf 16577781943) (lf 16577781943))) (node (node (lf 103364831690900) (lf 918836587893719098) (lf 7674737355146901635140) (lf 103364831690900)) (node (lf 106115691421873) (lf 1116994970222805044) (lf 106115691421873) (lf 106115691421873)) (node (lf 104576584825608357357961242) (lf 134704133701640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 855785093665898508) (lf 3514795) (lf 3514795))) (node (node (lf 15302172834) (lf 123159932780555) (lf 15302172834) (lf 15302172834)) (node (lf 1630279) (lf 7822320307239519846454) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 134704671424600) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 1071938082557460500) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 972878684648833046) (lf 1106053)) (node (lf 2617548809) (lf 1035953267949748324) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874311) (lf 1026943872557416502) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 747674506507681800) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 3539321) (lf 999887085186564128) (lf 647179)) (node (lf 3691421747) (lf 1117004865827602456) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 9371900858127027437632) (lf 14027448523) (lf 14027448523)) (node (lf 1007735) (lf 101166210138120) (lf 1007735) (lf 1007735))) (node (node (lf 10256632912558071889926) (lf 136348770959404) (lf 7969786166841337839658) (lf 10256632912558071889926)) (node (lf 855787295844155546) (lf 1117002666804314156) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564352151) (lf 1026943874570682452) (lf 14564352151) (lf 14564352151)) (node (lf 1711434936395595868) (lf 5534689831825006821388) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12819095707) (lf 1035933474257109003) (lf 8781650087062056714310) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 981896874993221684) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025195727) (lf 134700241584150) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178773) (lf 6493974571253223391252) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3260747) (lf 7453205266386399789082) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 116553870049304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 9371810782835944980538) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274597) (lf 909808493555515400) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433759) (lf 112159246352395) (lf 792723701350400036) (lf 1433759)) (node (lf 34638307581975) (lf 1117018059967332376) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573325) (lf 7822338331533634011208) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 93465468026888) (lf 2023635) (lf 2023635))) (node (node (lf 10330573011789929414664) (lf 15032811527) (lf 936853188446388286) (lf 10330573011789929414664)) (node (lf 106115691405495) (lf 1117012562409111596) (lf 106115691405495) (lf 106115691405495)) (node (lf 1108007568621060246) (lf 9371972930014716657754) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 140203773386943) (lf 8781316788803793485836) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454609) (lf 1035937874786959432) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412161093) (lf 1144034160575987764) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490649) (lf 1103486373316771876) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293467) (lf 8191102047635353419796) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3440987) (lf 7453376403172240179226) (lf 73735)) (node (lf 11068532857727317475340) (lf 126450682724376) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120410416439491) (lf 9371900854828492554298) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693645) (lf 738675003700232200) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 15033524248) (lf 7305703377987562766374) (lf 11879456909)) (node (lf 105015642841239) (lf 837769590141796396) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107603027) (lf 9150566955237920948296) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 130854232637448) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618172539877081226) (lf 954863185621057590) (lf 999917876880851032) (lf 8043618172539877081226)) (node (lf 7084410014100092207262) (lf 123157516566580) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16711885001) (lf 134699569741832) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 7969732107153134878732) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 123159530528852) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 8486340043499488362550) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778806339) (lf 1103486374122078256) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 7674737328758622568468) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1269899) (lf 3342701) (lf 855785095008075808) (lf 1269899)) (node (lf 16040468655) (lf 1116994970222805016) (lf 16040468655) (lf 16040468655)) (node (lf 114362968260804) (lf 8043681241621995257920) (lf 114362968260804) (lf 114362968260804)) (node (lf 16040911023) (lf 909815090625380360) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 105562444922924) (lf 7453367402570055188518) (lf 14161207443)) (node (lf 136352328261814) (lf 1116994970222805036) (lf 136352328261814) (lf 136352328261814)) (node (lf 102762974726248130400632900) (lf 8412697194487219961932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583272) (lf 972886377069330440) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302559) (lf 123157785698362) (lf 7674755369545411149892) (lf 1302559)) (node (lf 141300197744825) (lf 954868679756480564) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610245066907) (lf 1103463281961631756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 101164465848332) (lf 3211529) (lf 3211529))) (node (node (lf 15302172804) (lf 1035947767908483083) (lf 15302172804) (lf 15302172804)) (node (lf 98531217785703672605851654) (lf 9150485880549023481910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 1103500668712976446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 7453205264187376533526) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 6493992586751244533782) (lf 155653)) (node (lf 6912663591) (lf 1144034161448697946) (lf 6912663591) (lf 6912663591)) (node (lf 127007486189767) (lf 8412634131997808754742) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304034852) (lf 1103496271203270726) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 7305793446681575456800) (lf 9887797105876965343236)) (node (lf 16040452263) (lf 1026926274868150296) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 9371846814931498893376) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 747687700647411720) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 119852807585803) (lf 8191246172719034187814) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 123158187737132) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 119311307530437) (lf 1117015866581385292) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315284696) (lf 972888576092618760) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2080595991) (lf 1116994970222805003) (lf 999906876395864132) (lf 2080595991)) (node (lf 106115557171361) (lf 1116998268757737524) (lf 106115557171361) (lf 106115557171361)) (node (lf 122060489179290) (lf 1103472078591655956) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195149) (lf 6124994653782087483412) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3342661) (lf 7453376400973216923670) (lf 1138823)) (node (lf 3288637449) (lf 1117019160485757030) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852101) (lf 9150620988537844842550) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 909804095508938760) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 3416479) (lf 7674593222366639472676) (lf 1187979)) (node (lf 12550856883) (lf 1117009263874179096) (lf 12550856883) (lf 12550856883)) (node (lf 14966972619) (lf 9371927879724791709760) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 936839987327189000) (lf 1007699) (lf 1007699))) (node (node (lf 819742003734659206) (lf 102258474123275) (lf 855785096081817648) (lf 819742003734659206)) (node (lf 1581245) (lf 1026932871938015276) (lf 1581245) (lf 1581245)) (node (lf 14564253847) (lf 9150611997831264501844) (lf 14564253847) (lf 14564253847)) (node (lf 2089087) (lf 6272559594774731063308) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 954873081225707592) (lf 972888577166475338) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 1144026463994478644) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 1103500666297057306) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 7453205263087864905748) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 7453232287984164061210) (lf 2483134469)) (node (lf 12550758563) (lf 136347495268376) (lf 12550758563) (lf 12550758563)) (node (lf 114362699792580) (lf 8412616119798322495546) (lf 114362699792580) (lf 114362699792580)) (node (lf 8121032805) (lf 720658405899026440) (lf 8121032805) (lf 8121032805))) (node (node (lf 1140957193) (lf 102263641554968) (lf 7453340379872779288612) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 100059182432300) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085556937) (lf 9150503904843137646664) (lf 123709085556937) (lf 123709085556937)) (node (lf 1108019663920054450) (lf 936845484885409800) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10404368998033136959498) (lf 125353654517812) (lf 909835988728627270) (lf 10404368998033136959498)) (node (lf 106115691372703) (lf 139653010145324) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426865737) (lf 1117018066946818148) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148553160883421374) (lf 6272586616372495335436) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2886000675) (lf 1144024265575612488) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115941660810297348) (lf 1035953265466703924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345441489) (lf 1103503965503078436) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277089) (lf 891813891221798932) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3318163) (lf 909811794104107034) (lf 1368199)) (node (lf 4228259887) (lf 900819985864507416) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 1026943872825851962) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 891797393312530440) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 936845490254913676) (lf 126453166161944) (lf 891813892429758502) (lf 936845490254913676)) (node (lf 7010591510958326464662) (lf 1026920777309929516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794259) (lf 1144037464077221960) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 999903577189629960) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684845205) (lf 1035927976698888203) (lf 891817186803892286) (lf 12684845205)) (node (lf 9371806279240076607646) (lf 900822184887795764) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1117015867454554312) (lf 134701314785288) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3252619) (lf 7453232280287582666764) (lf 3252619) (lf 3252619))) (node (node (lf 3557138469) (lf 1035944469373550603) (lf 3557138469) (lf 3557138469)) (node (lf 125908377182341) (lf 8043645207327418089526) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 1103503966308384816) (lf 1876195) (lf 1876195)) (node (lf 3391789) (lf 7969903248337021779988) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3211583) (lf 7453232285785140805654) (lf 155659)) (node (lf 127005875364007) (lf 126458870415371) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 8412670160794827784246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099004218327990436) (lf 1103512764146368586) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 13758472325) (lf 3252619) (lf 891800694129475616) (lf 13758472325)) (node (lf 35737416622125) (lf 954873077803057176) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 8412634137495366893632) (lf 7449747535) (lf 7449747535)) (node (lf 16040730801) (lf 855774093314916360) (lf 16040730801) (lf 16040730801))) (node (node (lf 14295408787) (lf 125351036813323) (lf 8191264187117543702566) (lf 14295408787)) (node (lf 105016045559963) (lf 1144019866924613676) (lf 105016045559963) (lf 105016045559963)) (node (lf 1098997070630109380) (lf 9150621000632472748108) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153058410180837560) (lf 972891874627551240) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6375596055) (lf 900825487650652224) (lf 8191264204709729747014) (lf 6375596055)) (node (lf 141300197695649) (lf 981894675969933364) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820749) (lf 1103469879702585366) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 7453160227091591118868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3260743) (lf 8191264178321450680342) (lf 1204363)) (node (lf 1333122667527847972) (lf 1144040758518464614) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729259970569) (lf 7527136375461634375738) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846534) (lf 693635708220506120) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695889) (lf 3539325) (lf 7453250307880231714852) (lf 1695889)) (node (lf 12550824083) (lf 1117012562409111576) (lf 12550824083) (lf 12550824083)) (node (lf 16040845519) (lf 1144037463540351040) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 1071947978161569800) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 109955995041803) (lf 7674737344151785357360) (lf 18143619768329)) (node (lf 69823350956087) (lf 123159530078252) (lf 69823350956087) (lf 69823350956087)) (node (lf 14161600663) (lf 9372062998708729348180) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902398014) (lf 7231790286609372577804) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1297071879269629976) (lf 123158725189704) (lf 972891875701358672) (lf 1297071879269629976)) (node (lf 13624729795) (lf 1035944469373550644) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 1103492970118201376) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 7674584206371291693076) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 7969759136447480545306) (lf 11074117765)) (node (lf 59926672416811) (lf 105557411659800) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 1008918479199895610) (lf 1663051) (lf 1663051)) (node (lf 16040878251) (lf 882787994900283400) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214731785) (lf 109960223064088) (lf 909817291662245924) (lf 2214731785)) (node (lf 105015777091751) (lf 112155286732844) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027432081) (lf 8412670170690432434248) (lf 14027432081) (lf 14027432081)) (node (lf 958517) (lf 107764488110088) (lf 958517) (lf 958517))) (node (node (lf 12550660251) (lf 136347495333899) (lf 1071965575314260038) (lf 12550660251)) (node (lf 105015911309487) (lf 1117019159478976556) (lf 105015911309487) (lf 105015911309487)) (node (lf 1549287205720621080) (lf 1144050659827368056) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 17249067201) (lf 8781343810401557757964) (lf 17249067201) (lf 17249067201))) (node (node (lf 11208532131) (lf 123158993625164) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1144040757645852724) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564909264) (lf 1103486373450989606) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260711) (lf 101165002719252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 7453223284083444187168) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 1144014369366392856) (lf 7449468971) (lf 7449468971)) (node (lf 100344827939109294114947140) (lf 8486529196882861523002) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538181550126) (lf 84669374873608) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 139647037456408) (lf 999900283486847014) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 900822184887795756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569875) (lf 9150620998433449492552) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 936856480001851400) (lf 2089207) (lf 2089207))) (node (node (lf 12684894349) (lf 900822189115768890) (lf 909831585313407038) (lf 12684894349)) (node (lf 175926223028256) (lf 123157785034804) (lf 175926223028256) (lf 175926223028256)) (node (lf 52232909905995) (lf 134703328296968) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 7969759128750899150860) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 1117009265149542484) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 9150449851752004452406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 134703463465030) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 936830093333495828) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3326271) (lf 855785094336987158) (lf 548883)) (node (lf 1035927981531652230) (lf 139653010145291) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259987013) (lf 8486484158687564480566) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 666609712007053320) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647185) (lf 3449251) (lf 909815092638990368) (lf 647185)) (node (lf 12953460881) (lf 1117002666804314136) (lf 12953460881) (lf 12953460881)) (node (lf 6375989319) (lf 8412670166292385923136) (lf 6375989319) (lf 6375989319)) (node (lf 15973613744) (lf 1071946878649925640) (lf 15973613744) (lf 15973613744))) (node (node (lf 30238247673875) (lf 126453166161964) (lf 999890383721447462) (lf 30238247673875)) (node (lf 105015911211163) (lf 123158724673580) (lf 105015911211163) (lf 105015911211163)) (node (lf 1098997070629994644) (lf 8486484175180238897236) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007725) (lf 1071975465952673800) (lf 1007725) (lf 1007725))) (node (node (lf 12819112095) (lf 123158187737099) (lf 8191327255104513048646) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 1117002666804314164) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1576329145188204574) (lf 1103489670912180246) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3260687) (lf 6272586620770541846548) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3490121) (lf 972859989864153110) (lf 1597587)) (node (lf 1400875) (lf 105557411594264) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 8412580091001303466042) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870067985174806694) (lf 101165002031112) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 3441023) (lf 7305703376888051138596) (lf 1302663)) (node (lf 11363716796102272647188) (lf 136354475212824) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12396576851988690042896) (lf 9150620994035402981440) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007251) (lf 909820588183601160) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233365) (lf 116553870114827) (lf 882809992917844030) (lf 48930482233365)) (node (lf 96111964126363120197550110) (lf 1144030862041055276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577519767) (lf 1144037465285181530) (lf 16577519767) (lf 16577519767)) (node (lf 141304358887615) (lf 7969660049559096819724) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12953329809) (lf 1026930675532202056) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 1026940568519524404) (lf 15235375299) (lf 15235375299)) (node (lf 17114587295) (lf 1103475378200330276) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 7453340374375221149722) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 119852807651352) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893214411) (lf 1008922877246472250) (lf 13893214411) (lf 13893214411)) (node (lf 15973761194) (lf 972859988789870600) (lf 15973761194) (lf 15973761194))) (node (node (lf 5436088337) (lf 119856096296984) (lf 828755801064947750) (lf 5436088337)) (node (lf 135802102669479) (lf 125351036878892) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206673) (lf 1008926176720928840) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 118759604551688) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 864791188308672523) (lf 111063023288394) (lf 14698373275)) (node (lf 140200551866527) (lf 900819985864507444) (lf 140200551866527) (lf 140200551866527)) (node (lf 16711885013) (lf 9372063008604333998182) (lf 16711885013) (lf 16711885013)) (node (lf 2105569) (lf 6493992581253686394892) (lf 2105569) (lf 2105569))) (node (node (lf 11476983971) (lf 1117004865827602443) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 8043618185729653817398) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214162190496) (lf 1103492970789290026) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522857) (lf 7674728321559367811092) (lf 3522857) (lf 3522857)))) (node (node (node (lf 352267) (lf 3359079) (lf 7969741125347505913888) (lf 352267)) (node (lf 11879702699) (lf 123157785034776) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 9371981919621785370682) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958095) (lf 855771894291628040) (lf 1958095) (lf 1958095))) (node (node (lf 14161191059) (lf 102263909990444) (lf 7453340380972290916390) (lf 14161191059)) (node (lf 136352328261814) (lf 123157785034796) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133264076821) (lf 8412670172889455689804) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023607) (lf 1071964470836232200) (lf 2023607) (lf 2023607))) (node (node (lf 103364831690892) (lf 954865381221548043) (lf 7969885260326791331908) (lf 103364831690892)) (node (lf 106115691421857) (lf 1144016568389681204) (lf 106115691421857) (lf 106115691421857)) (node (lf 104576584816600607743361050) (lf 134704670638088) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567))) (node (node (lf 125355399856260) (lf 123159933182042) (lf 125355399856260) (lf 125355399856260)) (node (lf 56629748359235) (lf 1008916279908171830) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 134705074077790) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 7453178242589612261398) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 101165136936982) (lf 1138821)) (node (lf 7046750245) (lf 1117018059967332363) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453641) (lf 1035951071812173878) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798886) (lf 101164465094664) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385055) (lf 3187075) (lf 6494001601647080685604) (lf 385055)) (node (lf 3959857203) (lf 1144026463994478616) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 1008926176184057920) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 855775192826560520) (lf 974947) (lf 974947))) (node (node (lf 10256632915856673923078) (lf 139646432804875) (lf 101166479114282) (lf 10256632915856673923078)) (node (lf 846779546229620890) (lf 1144024264971190316) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967054535) (lf 1035951073825439828) (lf 14967054535) (lf 14967054535)) (node (lf 2105589) (lf 5682263784414951669772) (lf 2105589) (lf 2105589))) (node (node (lf 14966579355) (lf 1035933476740448320) (lf 7969930299621600002122) (lf 14966579355)) (node (lf 1597507) (lf 123158993141812) (lf 1597507) (lf 1597507)) (node (lf 140202833862875) (lf 1103472078994309146) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195157) (lf 828750302298767380) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 6493992588950267789338) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 119852807585816) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311039013063) (lf 7527172404258653405242) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500755017) (lf 936830091722391560) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695903) (lf 126452897726475) (lf 855785095276511268) (lf 1695903)) (node (lf 11437260579116744491030) (lf 1144039658134208536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14027448525) (lf 8043699260418551283784) (lf 14027448525) (lf 14027448525)) (node (lf 2023603) (lf 101166881308680) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 15033491508) (lf 972881985465417790) (lf 1269787)) (node (lf 106115691405487) (lf 1144034160575987756) (lf 106115691405487) (lf 106115691405487)) (node (lf 1108004269683425430) (lf 9150621008329054142554) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1153061708850118878) (lf 6272568601973985820684) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1008911880453079184) (lf 1117002666804314119) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 125359358771252) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179297) (lf 1103489671851704356) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326235) (lf 747678908983590932) (lf 3326235) (lf 3326235)))) (node (node (node (lf 188423) (lf 3162463) (lf 891797395594592282) (lf 188423)) (node (lf 11068532859376786243596) (lf 136347495333912) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698537163) (lf 1008926175781404730) (lf 14698537163) (lf 14698537163)) (node (lf 7315693613) (lf 747682203089190920) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 125353386082328) (lf 7453277330577507614758) (lf 14026940557)) (node (lf 100617327796375) (lf 864791188308672556) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745107) (lf 9371927884122838220872) (lf 1745107) (lf 1745107)) (node (lf 8523800679) (lf 891817184522125320) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797013) (lf 981884783653765174) (lf 118759604682840) (lf 10805797013)) (node (lf 9371810785588751548590) (lf 1026920777309929524) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123709622493385) (lf 134700106678280) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 738667311682322444) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 1026937272333533268) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 9150422830154240180278) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778806307) (lf 1103489672657010736) (lf 6778806307) (lf 6778806307)) (node (lf 3260715) (lf 7969885233938512265236) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1400971) (lf 3285391) (lf 909828290536620064) (lf 1400971)) (node (lf 11745452199) (lf 1144016568389681176) (lf 11745452199) (lf 11745452199)) (node (lf 936861435992506508) (lf 1008916280579260480) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718415) (lf 936836688792256520) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 109960223064108) (lf 882796793409601574) (lf 12013756563)) (node (lf 16644571321) (lf 1144016568389681196) (lf 16644571321) (lf 16644571321)) (node (lf 102762974726248130400632852) (lf 9150566957436944203852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 999907975236206600) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846491) (lf 1026922976333217803) (lf 909834883848290372) (lf 2214846491)) (node (lf 106115691323553) (lf 981890277923356724) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245001371) (lf 1103466580496564236) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 1071957875780075532) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 1035947770391609434) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 9371846809433940754486) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304280644) (lf 134702925938750) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424567) (lf 7674566193072293806102) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 738672809240461334) (lf 286725)) (node (lf 30239724199971) (lf 125359359058020) (lf 30239724199971) (lf 30239724199971)) (node (lf 15503794375) (lf 9371864823832450269238) (lf 15503794375) (lf 15503794375)) (node (lf 125909316706469) (lf 1103500669249847366) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 882793494874718240) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 1116998268757737496) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 7822338327135587500096) (lf 5436465227) (lf 5436465227)) (node (lf 17114718415) (lf 765702099425329160) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801122309) (lf 15033491500) (lf 891803992664358950) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 1026926274868150316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 119311307530389) (lf 1144037464345657420) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315284664) (lf 999910174259494920) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4228112411) (lf 1116994971498381370) (lf 1071964470836527172) (lf 4228112411)) (node (lf 106115557105825) (lf 1144019866924613684) (lf 106115557105825) (lf 106115557105825)) (node (lf 120410617757850) (lf 1103478675661520916) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244301) (lf 828744804740546580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3162439) (lf 891795196571336726) (lf 1204359)) (node (lf 7046832165) (lf 1117019159478976523) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874309) (lf 9371981917422762115126) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941351) (lf 936825693675814920) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 3441021) (lf 747687705076613156) (lf 1187975)) (node (lf 12282388643) (lf 1144030862041055256) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 1026943873228505152) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 972868784883023880) (lf 1007667) (lf 1007667))) (node (node (lf 18143619768341) (lf 105562176487476) (lf 972878686393663536) (lf 18143619768341)) (node (lf 1564735) (lf 1117004865827602476) (lf 1564735) (lf 1564735)) (node (lf 16577667223) (lf 9371972926716181774420) (lf 16577667223) (lf 16577667223)) (node (lf 69826438225983) (lf 6493920523659648335884) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1318945) (lf 954873081494143048) (lf 8781623067663315697738) (lf 1318945)) (node (lf 13624713411) (lf 981901273039798324) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 1103472079396962336) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 8191075026037589147668) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 7231889373497756303386) (lf 4630618117)) (node (lf 837765199679471754) (lf 139646432804888) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118760746303684) (lf 8486403096093294919738) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047258185) (lf 738672804676943880) (lf 7047258185) (lf 7047258185))) (node (node (lf 2214731789) (lf 102258473893899) (lf 7674728330355460833316) (lf 2214731789)) (node (lf 105015777091763) (lf 102258474123308) (lf 105015777091763) (lf 105015777091763)) (node (lf 14027432137) (lf 9371864833728054919240) (lf 14027432137) (lf 14027432137)) (node (lf 991349) (lf 972874282441244680) (lf 991349) (lf 991349))) (node (node (lf 10404369013426501148682) (lf 126452897726516) (lf 936857586492899398) (lf 10404369013426501148682)) (node (lf 140200686117047) (lf 1035953265466703916) (lf 140200686117047) (lf 140200686117047)) (node (lf 48933972287513) (lf 1144039664711090276) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067257) (lf 828747003226963980) (lf 17249067257) (lf 17249067257))) (node (node (lf 3422871587) (lf 1144024264971190283) (lf 3422871587) (lf 3422871587)) (node (lf 97926681115943860034904068) (lf 1117018059967332404) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709622460577) (lf 134701181108260) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326241) (lf 909828289731313684) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1630343) (lf 3342687) (lf 8781559990880253329434) (lf 1630343)) (node (lf 7449485359) (lf 123157516566552) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 1035951072080609338) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 909811792090447880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 136347495104519) (lf 909828290939273254) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1116992771199516716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 8486529204579442917448) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 104460584468488) (lf 2040055) (lf 2040055))) (node (node (lf 12684845197) (lf 1035927979182309430) (lf 7674755366246876266558) (lf 12684845197)) (node (lf 1581121) (lf 918836583665713204) (lf 1581121) (lf 1581121)) (node (lf 1794139) (lf 134701985955848) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 747674510937079820) (lf 3260675) (lf 3260675))) (node (node (lf 6778363941) (lf 1035944471856726100) (lf 6778363941) (lf 6778363941)) (node (lf 8412670172896167502018) (lf 1008911881861595190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 134701986414640) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 8191264177221939052564) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286731) (lf 3244351) (lf 8191102048734865047574) (lf 286731)) (node (lf 819750800901554310) (lf 136354475335800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 9371900852629469298742) (lf 1646665) (lf 1646665)) (node (lf 134155788124324) (lf 134704133898320) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 918813498284261508) (lf 3375481) (lf 7674755349754201849888) (lf 918813498284261508)) (node (lf 4362477613) (lf 123158724673560) (lf 4362477613) (lf 4362477613)) (node (lf 5302214727) (lf 9150503900445091135552) (lf 5302214727) (lf 5302214727)) (node (lf 17248690353) (lf 891802890870751240) (lf 17248690353) (lf 17248690353))) (node (node (lf 14295408773) (lf 125353654517804) (lf 909818391173873702) (lf 14295408773)) (node (lf 103916399648939) (lf 918844280247222316) (lf 103916399648939) (lf 103916399648939)) (node (lf 1098997070630109332) (lf 9372062994310682837068) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1040507) (lf 999913472794427400) (lf 1040507) (lf 1040507))) (node (node (lf 6375858207) (lf 954868683447631936) (lf 8781560015069509140550) (lf 6375858207)) (node (lf 141300197630113) (lf 123158724673588) (lf 141300197630113) (lf 141300197630113)) (node (lf 1826911) (lf 1103472078725873686) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 7969669061156398088212) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3293511) (lf 909809595080851478) (lf 1335435)) (node (lf 1333122666856742920) (lf 1144050653250650123) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57730333810761) (lf 7822284280641524072506) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720846502) (lf 720657306387382280) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 3359103) (lf 7969759141945038684196) (lf 1302667)) (node (lf 29140480991253) (lf 1144034160575987736) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 8486529200181396406336) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 101166478606344) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48930482233367) (lf 109960491499572) (lf 7969885249331675054128) (lf 48930482233367)) (node (lf 69823350956079) (lf 1026937269984591916) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577716423) (lf 1026943874973335642) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544365527102) (lf 7305577262904345001996) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12953329823) (lf 123158724673547) (lf 999913473465630800) (lf 12953329823)) (node (lf 14161600707) (lf 1117009263874179124) (lf 14161600707) (lf 14161600707)) (node (lf 14967070879) (lf 1103496268653133856) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 738671709728833556) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 855785094605422618) (lf 13221601413)) (node (lf 24741897609229) (lf 109955995041816) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 8412634134196832010298) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040681643) (lf 891795194289242120) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473609) (lf 112159246352408) (lf 936838889426518052) (lf 3288473609)) (node (lf 105015777091735) (lf 116553870114860) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206729) (lf 8486457146985404858440) (lf 15101206729) (lf 15101206729)) (node (lf 2040053) (lf 108863999754248) (lf 2040053) (lf 2040053))) (node (node (lf 14698143899) (lf 136348770959412) (lf 936859785516154954) (lf 14698143899)) (node (lf 105015911309471) (lf 1144040757645852716) (lf 105015911309471) (lf 105015911309471)) (node (lf 12691900403601361141784) (lf 9150621013826612281444) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2105593) (lf 6272613637970259607564) (lf 2105593) (lf 2105593))) (node (node (lf 11476967587) (lf 123158993657932) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1144050653250650164) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976446263456) (lf 1103492970520854566) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 7453340371076686266388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3457381) (lf 828753601639006240) (lf 1138699)) (node (lf 4228243495) (lf 864793387331960856) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114947084) (lf 9150611983537613340730) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538181550126) (lf 747685501624123400) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10134659219) (lf 3490021387) (lf 101166210678822) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 918836583665713196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 9371981927318366765128) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 972885277557686280) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684796045) (lf 900822189384204346) (lf 936853183077679166) (lf 12684796045)) (node (lf 175926222913568) (lf 1026922976333217844) (lf 175926222913568) (lf 175926222913568)) (node (lf 52232909840411) (lf 134703462531080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 8781415867995595816972) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275589) (lf 1144030862041055243) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 9371810780636921724982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 134703731900490) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 972858890352525332) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 909828289865531414) (lf 548899)) (node (lf 8486322024707295297670) (lf 1035953267681312868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9150566945342316298294) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 675616911396012040) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253963) (lf 3473785) (lf 8781559994178788212768) (lf 253963)) (node (lf 105564995960976) (lf 1144024264971190296) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449731143) (lf 8486457142587358347328) (lf 7449731143) (lf 7449731143)) (node (lf 140753461969072) (lf 765703198936973320) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 84022336846697872777953286) (lf 136347495268359) (lf 8781650069469870669862) (lf 84022336846697872777953286)) (node (lf 855787295844221098) (lf 1026930672914726956) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967054547) (lf 9150566961834990714964) (lf 14967054547) (lf 14967054547)) (node (lf 1007709) (lf 122052770775048) (lf 1007709) (lf 1007709))) (node (node (lf 14966595743) (lf 1026926274868150283) (lf 972886378143219782) (lf 14966595743)) (node (lf 9445602264933595480224) (lf 1144024264971190324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 12913288357382577569822) (lf 1103492969447112726) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293455) (lf 7453178241490100633620) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3162443) (lf 999881587628425238) (lf 1597603)) (node (lf 32438747504683) (lf 109955994976280) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485861384) (lf 8486367067296275890234) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755045) (lf 882786895388639240) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433735) (lf 3539327) (lf 7453277329477995986980) (lf 1433735)) (node (lf 1387172460461588500) (lf 139653010145304) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1513254010252525584) (lf 9371981922920320254016) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007219) (lf 936842186350477320) (lf 2007219) (lf 2007219))) (node (node (lf 48929945329673) (lf 119852807651339) (lf 891817192172601406) (lf 48929945329673)) (node (lf 96114251527134608856825886) (lf 123159932780588) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1108007568621060294) (lf 8486529214475047567450) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 140204310388959) (lf 8191020978444014092300) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15100813457) (lf 1035937874518523976) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 1035947767908483124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161129118) (lf 1103478676735262756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244315) (lf 7453232284685629177876) (lf 3244315) (lf 3244315)))) (node (node (node (lf 882795696851353733) (lf 3359067) (lf 7674728324857902694426) (lf 882795696851353733)) (node (lf 11068532859376786292772) (lf 15032811544) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980291) (lf 8412670162993851039802) (lf 13758980291) (lf 13758980291)) (node (lf 15973564586) (lf 999881586956746760) (lf 15973564586) (lf 15973564586))) (node (node (lf 5436219409) (lf 15033491480) (lf 7453250308979743342630) (lf 5436219409)) (node (lf 135802102669463) (lf 136347495333932) (lf 135802102669463) (lf 135802102669463)) (node (lf 8265082710607389065360) (lf 8412697192288196706376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523817079) (lf 122058139484168) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073901723) (lf 900819990092513334) (lf 972891881070067792) (lf 120409073901723)) (node (lf 140200551833775) (lf 954863182198259764) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101272265) (lf 134700510175258) (lf 15101272265) (lf 15101272265)) (node (lf 2105537) (lf 7010501415318493364236) (lf 2105537) (lf 2105537))) (node (node (lf 12013854883) (lf 1144026463994478603) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342661) (lf 1008908583326662710) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859683) (lf 1103500667370799146) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 882786897804951572) (lf 3162411) (lf 3162411)))) (node (node (node (lf 614411) (lf 3424615) (lf 747685506053357600) (lf 614411)) (node (lf 11879702695) (lf 1026922976333217816) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 9372062984415078187066) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958063) (lf 882793492458504200) (lf 1958063) (lf 1958063))) (node (node (lf 10403111059) (lf 105562176487468) (lf 855775195645329446) (lf 10403111059)) (node (lf 136352328261814) (lf 1026922976333217836) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972254741) (lf 9150539935839179931724) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 909835981346619400) (lf 2039929) (lf 2039929))) (node (node (lf 103364428988556) (lf 981886979388424203) (lf 8191246189211708604484) (lf 103364428988556)) (node (lf 106115691389105) (lf 900825483422728244) (lf 106115691389105) (lf 106115691389105)) (node (lf 104576584825607806998102042) (lf 134705073340424) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))) (node (node (lf 125355399856260) (lf 1026940568519524363) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630151028807) (lf 8412616117599299239990) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930162520101) (lf 16443179112) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522869) (lf 6125039690877872898070) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 7453340372176197894166) (lf 1204357)) (node (lf 3288653833) (lf 1117018061242564708) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745223) (lf 1144037462869262390) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214755541699262988326) (lf 855760899175186440) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647199) (lf 3219847) (lf 828753601907441700) (lf 647199)) (node (lf 3959873587) (lf 123159530078232) (lf 3959873587) (lf 3959873587)) (node (lf 14966989007) (lf 8412697187890150195264) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 882796790993436680) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 139647305891884) (lf 7674755355251759988778) (lf 10256632915856606773254)) (node (lf 855786745484361882) (lf 954875276826345516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577716441) (lf 1117015867118256212) (lf 16577716441) (lf 16577716441)) (node (lf 2105533) (lf 5903624713299868942348) (lf 2105533) (lf 2105533))) (node (node (lf 12819095703) (lf 1116998268757737483) (lf 8191291228506517274698) (lf 12819095703)) (node (lf 4765294659) (lf 1026932871938015284) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 1103475377529241626) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 7010483405318030360596) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 7231862351899992031258) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 15032746008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311039013061) (lf 7822320309438543102010) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032807) (lf 972858889278226440) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695919) (lf 2952986635) (lf 891813892295540772) (lf 1695919)) (node (lf 11437512784544503578662) (lf 1117019159478976536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085573321) (lf 1008918480139419720) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 882802288551657480) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 15032811531) (lf 104465953521726) (lf 50031738740763)) (node (lf 106115691405471) (lf 125359358771244) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108007568620961942) (lf 9371981937213971415130) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1153061708850118846) (lf 675616916899020812) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1335331) (lf 1117002667811340360) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 126458870415412) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490641) (lf 1103490771363348516) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178785) (lf 7453250299084138692628) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3211615) (lf 7674755346455666966554) (lf 319495)) (node (lf 1433647) (lf 139646432870424) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 8412697184591615311930) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 101165404733448) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 125351036649483) (lf 792724800862027814) (lf 11879587985)) (node (lf 105015642742935) (lf 900819985864507436) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698586323) (lf 1026943873765376072) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 909831583300042760) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797005) (lf 123157517230134) (lf 1071975470918910040) (lf 10805797005)) (node (lf 9371810785588751548574) (lf 1035927976698888244) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 136904298930389) (lf 134700240912392) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 8781388846397831544844) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 1026937269984591883) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 9371783759039157452854) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 1103490772168654896) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 8191246162823429537812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1663115) (lf 3309935) (lf 972878685319921696) (lf 1663115)) (node (lf 12819226795) (lf 900825483422728216) (lf 12819226795) (lf 12819226795)) (node (lf 114362968260748) (lf 8412616123096857378880) (lf 114362968260748) (lf 114362968260748)) (node (lf 17114718383) (lf 972865486348091400) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 112155286667275) (lf 7453376409769309945894) (lf 14161240211)) (node (lf 1531963) (lf 918839882200645676) (lf 1531963) (lf 1531963)) (node (lf 102762974708232082422267924) (lf 9371927886321861476428) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988130267224) (lf 108858631045128) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2214846487) (lf 1026922978950807610) (lf 8191291225207982391364) (lf 2214846487)) (node (lf 141300197744817) (lf 123158187737140) (lf 141300197744817) (lf 141300197744817)) (node (lf 120410684874907) (lf 1103478675124649996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 909804097522712588) (lf 3260681) (lf 3260681))) (node (node (lf 3154436131) (lf 1117012562409111563) (lf 3154436131) (lf 3154436131)) (node (lf 12027736546106405347334) (lf 7822338321638029361206) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076773038304280612) (lf 1103490773510832196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522871) (lf 7969714098252183502870) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p37603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x614944414780e6051a998c13903554cbe4148839913e20e23d2c07d04ea03023aec75d0f4920ae051878f0f2622744468779105601b400483f8a65b210425c532b80ca09dc0605329885212ca993c4c90d314c960c3807301da0aec944532388c612d2990c03b010d1e5e051879710ca21fc336531d890e016c1d1931ca63f016c98ec41d07f54c6e44e884109694c6602d841d07fd1e663cc80a2a62f1c9c19c53158a16159208cc05b025a0462989c215052e0ae41b38334a6230d9c14b530f8572083a986c77d10894c2e11f801302854c263c780a2a60f107425c4887914a221c357530580b60104216806ca607016c096811c902321f4408530181da061403a83030576050c97892ffa51a1eda3efc8650fbd4bf607792b49063205c41852fb839e07c23c8c79101451da618180a30ed2050a8f0c0a3097247843c752f984f61a4297bc2cd072d4a0e0e69282a5cb04b497252f580b60314041806d25e71df43c352f181da045a11dc3030475499e0329266a5df4b4411687d3112d4b4636392d0a5db0a3c1b752eb86560daa974c18d0316493418392e79166200e4528802a5cb016c066817f0352045c971d28d0f854b8643e87dca5bf211c40b878c8f171f7c432878aa5bb036c14b52db9126207296cc04d02ed4b5e13b820ea5ab1bec969c71b1122229445147d391061f4a37ec6c709b615242c486fc8ee71dcc428526784ee499a968c6d70df521664528858a59f1b6c37d82bf04420daa966d28d0fb548e614486630d25200691c88009127225444952cb8f2e028a964c55505f94b1e26785d49097229442552c58d9a0a7415952c386d648f691e8800a583132434b52bf853a0ac295ec637238d4aee14f8333060d22be45888af24991e763ce889f0ef54ae625080c0a56f12b42db52a78d9a4a9a95ac063033e0b3c09252a7853a4a9a959c05f0f2a1f34051866504111f6611e876181461d843ec47d7913a1f5a958c1c50c3608223e5c88d0f954abe3e1877d911a1df2956c2b925114aae02e8118a55304b40d4528980ba4a22953c2b124620c1a952c8b110014a8e07092a18b8e06f292dc6cd0562492c37d4785913e1e12396d25b0e594a7e363925b24991dde3bb88af24694a7644f87d8a53706e41cd529982fa028c042878f113a1e0a3b7c83101461dbc3cc52978f26028a94ac88d10554a4e1d18400a52301fc947c49b01814a2e94580a2a51b22343d4528b8f2a47d408b528981461e4c3b2c7650f52047a943c04d03e14a1644e87a4a4eb017493a526d814649b43bc528385060194166820ea50321f43dc527f88720faa93ec185022d49ee14182ea9077227c3da4827913a209a3b4c7b50ec3227c3c8400b828a1ed43dc87610ed21e4441d80a30016113a3aec75d24f31efc0d5527781520a5a93ac0ed24e7028c3c987650f520462938c0ef02491eae3d5887d0f9949be3d2889d0ef11f3e3e0876b913e1e720fdc76b0f9d07ce0f9802103f5056e03d80f702b549b644e878ea4d702a40558364a4d301941419267839a083a932c50b0221498e0328283039a0842930c02324bf00dc0f8525d8e56496e45787771143228438d51c180f6056a1afc6d723810d761af80bb06b949663a486790e7d1ffe36983d30a191dd63ba87fea46348c440052578da61554384525583ae07643625211864a484237ec4fd10a21bf43b9c7731131494e3698722a4a3022c241524f8db218f437c524d8dae48d2910d2211001492e44887ef914a1fba3b8c8930ee220741b5524985120daa923c2a700714916374921ca4871ba4367875305e21c22920c6f50e0b1b3c3a78704a47f47ac01c523d8eee206291dc6df0e5948e63bb881906d948de1b682c110321fe645887f8a46b1c3c39647f18fe20db43b8881ca46722bc918c8b10fd948be15991ed8e3647b43f8522d8d8e1bf2915c753243948a614d8205057d222644486aea44f133434b484d912a2132912c6e30e7d1ec63b987b0a447212442bc8b110ad4886458888ea43f037c14b521d8d9e1c1290dc1b90ba948663b887fd0581485e44a87f0a42b0a5414980c0a427022c0db8174a42306d40458174a41f1acc8e6520d84fe091a905c45908f518263688608a4131d1c38352078dbe0cb415f5205803e00d41f4520383a2073c18e5201839e091a8ffc3410631477e1d691dea3fb47f4786841b1df547f68fd8f11083e3be2385c6e70e15202e44e880aa3f710bc20c8efea3f3019c378840c800300240028001091210641fc811923ef20b48fac87d0f5547ce05980b9007147c6364860523df1c6c43691ed912a229a8f5c1d103a61b1229cc6f10a72019c251840ca3d31b9c38251e78d221a6413d91e5895a03028f1c6b90d7e14ea42ec89d10b91c36367870ca3c3227442051df80fe128c230453f8a7e1aec29c51dd8b961c8a8edc5bf0e45476629d85390de2475a8e9c07f074e474a8ebc49d00ce10e41d2840ca3ab065c2e0849f0b6d474e239849b08c1474638d836b1146229440d51cf8d6a47361928722a39715c438d8857116222828e4c1d5048d471e36386fb0bfe4716448886b914a21aa8e1c2570e361fa444188a8897f12fc26880c0a3831bec39591bf911e46f645888aea3771b1c36d86fca37313842718038a36f1b1c37e86a1056146d6389829f06520c1237cc6c70df1) (ReplayFast.packedGroup 6 0x4f7696e93db86e60dfc39151e5834647929ecc5eb0cb14f5e2a987ff89ba1ffa9b1c17d26c54f561cf83f8a7a719d4060536b833e018c9b553d1835602143c287c0a79f0ea41f653cd8b1a1c6a8f2c28723c94f2e2f28658a34f469c24c91a2a7931ecc0a24045849e01129e3c29d06094f162358084a7870ae41ad535f8ef24376942938c9d874d7c76190dca78300dc0fb53bf85621fbc9dec81b06d54ede24e84d6a6bf4edc9af53bb90fa19aa9dcc03707d54ede10f82211e114b8e97192aaa76b13dc08553b38e3e1a6293cc83724f14ec695592ff02894ebe2988e50a75b219433553ab89163c2c39d8f06a7531f6c0c280ed25e94e9e01481f0a74b0bfc1ad47b982861ee411f53a3a3d607e29d0c5c90e454e7e25583a508194e7601981f0a7371b3c17b5399891242229cbd1a50c32462a9cad1550c3245129b9c2cf26e54e4e8ee81bca7231bb439e538f833e49c29c6c18501da4aaa9c5c3d50c114e262638698a70f07c40e98658a70b47bc3015383a51a0462003c083000e08f29c0c0830f124dfe3e281aaa6fb037423c808ea21f10cc887478b874a0fb2022c0450386020c3c5823ca6f70b3c1795379a51a4aaa9bbc71b103e0db21d4c3ab07521b129bac189106d1cd6143873506c54dce95a80f9063a0d6c1ae828726bb1d2c37685a30e794d2e94292aaa67b1fe43f653298b1621a2899c0e109ad20fe236883f11451f363e691f5023d3b0e761822322654c96096927ca6431bd4177531f847e203694e880ca6271bd41735309847e1f6c97ad28d023d0bb6075929285cb0b9435e82eca5d300ec04152bb81da047a3c9c0650f254ace03293128733063c1cc52b1831249d2005c07700151cb6387872ca54f09c49595299818e4a6294fc18525d114e629c853aa52709ac985423b80ea08ea91dc0d1265147ee24584b8a3d309bc99248b180c24ac2456c491252522ae387929e915301c497a435f8e1e0d7a453c6cf23d11c2e367870a914b05fc9a5489f80ce4cf208cc17f02312276244931e912b01c4990488d8e264a9a445c7132575222602881f091071c3c91d4881886247ea036c05b00d915de38885768ae31c442b846018d921802301c6c90c05050e0398142810f01c4043423d80ea08f20a2c0730289052e039814a87fb01841fe43fb80c20fea041c0710105114603b845087f301841fc440180c210021ffc06107fd082602f8208823f017408f411b80ba046a08ec05d0239045e02e8116889f01dc227408580e2021215ac6cd05690ace36682b2856f1b3415b44ff8d9613fa281c6cb0a051406365850089fb1b2c27e42b18d9a0ac211fc075047d114e03b84528df71b1c37d47298e1e1ca2182c713060915d638885748ae71c442b9430b8e260c2a184c71306110c1e38983068dff1b1c37f44fb8d9613ea395c70f0e551cbe387872e829301cc0a446058d9218122fec6c90bf917fe36485fe90ff1b3c9ae4879912a222243bc89510ed1ff644a87fc90db22544364869914a222a41ec8a510791f9645287e48ec722343b1479f911a1e7a41bc89d26111d6e44e875a9043227441b481f9042207a404c82110111fde41087f68fd720843f547d590421f52428c86910a120fe434883e906b21a441a4875910621e2419c883106521be441886e8edb22c43b64817916221d2330c8170cc121f640b888090cf205c4334847902e211a412c81710492196432887e90c721f4431485590fa21523e2c87d0f891d7e44f875e9047227c411471b915a1c6a451c8ab0e35222e451871a910b22a438d487b914e1c6a357c88b0d5d1db644286ae8cc321ec33040198eda00623b3c76700311d8e3b180188ebf1d7c00c475b8eb6006219ac303030e09ac19a527d81da017493e537182fa4cfa96bc06525ad4afe36692bea4af1b9c92b520d80fa4832904c6cf2411480603e920088c301fc230408f80f2023a305c6d10c15083e032820e842f019410b421380ca084a108c065042108560328214848f01f412351c980fa4722287c6d30a1d1036033840c824b018c092460f8da2183a306c6d10c19145636985148a231b4c288450d8da61432289c6d30a251c1e36787068e131b3c384536f8dca1c129b6c74b0e454dae14392b8a6d3064c938c06324e14cfe039933ea6cf17c401c53658fe61fa644187e8a6c71ed40d453618eaa1a629afcea30456443a9aec55b23d14d56073930b80ea061c181935502851ed603a87c50f8221f444f87dd0f6a4c2a3b2c073030e0c0c076805f04de071415d8764a677034c99d52f1830e017c15d92f0a6b7210425b535780e64d5a943c1bf03864a1c8514399a512047c2c887ad07320ce29acc1691f6d1d9611f87650fb5203e946880ea6af052c9aac7b9047d4d4e13785b7090a4c929a8c5b7269f13942c352e18ce6204e3a487428f734b843dc439990ca204a1c8c3990e3e0e429a6d0e70576405a3d9c89d0f654d2e0748127022d4d2603d819d261d4d1e0f591c6a68b064c0605343806e0fba3cac4070a79028e051879510fa218c2c947618ec208fa9a0c79501454cfe0758142a603017c980533d81c61274060530f81c61ea624f80c08f4321f43d0479380b6028c02d8793111a1ea49878116a6770da40d45339899e1a6299bc07525114c6e41387788f1f028c98d878ea66b20ec414533381da)) (q (ReplayFast.packedGroup 6 0x35c478187d71efe41160de816b1da2403617e8fb78ea21c8a7bfc37d1dbe3d96181931f27b937562d185cc9b5b3b0c0228dad20a2373e76180451b5a037c9fb93e89b5b399c1c480df038a4f8c89047d782f606540cb8edf1baa3c1a022c1ad208a3a8c02d804520e603340998139025a439c7db910b201a4bf429090f5221a1f5c24a852521fd1f5e839817d06e6004c3b040459d4606b4761804501a203148848f6526b2037c094813721ce4034885838903264a82022d0e71d8606b47518dad1f6e037c1c481691eca1f5c884804521ea065497e8f7f037901161c48dcf04d60114851805105e60bf444481f30dd200cc0e991eb022214243044f7f8b8e4034098910a8faf3a8c76181ad208a36b47db81691eca00ec1c480df1b9e1f5c13c8195037a05ac9b693e68faf05a47b283891b9e43d47bf90a300a20bcc17e86e90fae1e0c042846b111243ec01991eb0a1204427bfc26b0089375624583729b5b037c02d904501d604a409b90e7201a442c1c48193037a171c2de9109221a0624245876121ea1da69b994028ec301d4135876886e701d413583030ec106b67618373035a3ad406680d1018a41e488f8f6b1baa1ed20d6d10f035a41941b981ad018a443c6d682231efd36b61b981ad01a20334761916d02d2423c6d6937f82de4f828b6c373035a03348878ec322da088c84a827906fa4b72980c3a907d145b60d6910f04463fa4075916d038a4a4a966c38f070e1c8a3dac16d27c112c624e840c835b399c1b980c31d8606b425887b48fc3137428647b59c4a031c9fb8e7a896312c476841ad86e64c040d68e25018e39ea0d6d301259a443c1b980950122024c7618e7b038a3b7c181823f0fba218c40887db0f961ed43f080ef035a082419a83671e12185c785827b25b906b615c812503423c1c0d6832d0b294c069668ec3221e0dcc0b48ed10126030c1c48d711c4a1f8406581931e0605ac9c952cda21e49f60e291219dbe0bb471d47e1838a3b7c728830325e24b3411f437386e6443c3f088c9844644823f0ceb506e7443c76193011192419413c837302fa1f8483e80df205f0df414b47e186e605f40c4809f02f609e413481c506ee40bc9fe9093059e500c1b182ff0e4a1cec11f909727761f82817c37727e112c61bb941e86e709a40e2805f06e6088c8aa93e5015240bc7bf9421007612c49bf502f86ee09e403a92cb252e1f7c946823f05fe500c1ad82b924fa40ba258d3e501c63dfca1091a109624f42a10c0df21290dfe245883686e709e496e837306fe0ddc6f7cdef0e45507e13c92dca83b17040de48c9a6022324832910ea8370e0c391506584464192836c6ed0e96168c3a048c9a602443c76188c901be41b4a0cc22322d9503e01d842908d64e1e03692f3a5e60212836d28704d20714181823f0fba4a043e2821b27d603aca079387035641b2464d301221e088c464818722d9505e218941580da504e3c0884709712326980910f044623248b650cd82d61c8a464d10f2602086c1118269038a0c0c11f87dd25021f144649413219a4e1e0289386a8274fac075940f83563e92464d10f00be09a403a81c5060608fc94e8791090a1f6c94692f10fba204494087cb0efa3b0c9808223281e5044031819326d20ae40b5833904124fac0a3831b0cca00142c888c900da03041fb827b231e14c48d55411844640baa07d3eb01d63fa2a05c1a10249501e3458722a603443c7619301280e399a343c6870e79501e13481c5280e02a406f80e31cf63c0c0be940b281b394476892fd280638ec17f80eb0f71502e0be827904d2071403a805f01da1ee417f940b06b60d8415c927d23ea4d049d5c48d2755502e1bb8ed0a813067c1bb92fd280638ec17f823f0fba4a049b88e7b037a4dce1919372a80f4f947685399a732423aa02c5e50c11500e0cf827906ee0b3c1ad54018ce6195a9ffc377052d4ff60be81851ff54f9e1b0836306464f9a9fbc37d27c54c0688782691d864c0406f93f71ccd4c069808e66a7f70e248285301a21e09a476193f704d2071403a805f1dbe0c0c0c382ed260208fc71d8e510fb61f7494e93690f9620443c882b904124f7419c86651e164fe613d8296a7ef4a1c76f8e7b06061ed40d553e9a272071494980eb1f8d4d160319344a50f061c0be9082a21f3b0c8228ea3250e3d949fb907302fa031401d93e901c64424887937f80da4dfc3bf53e99d864fa49f1837721cd4fde76193f327d14fd62ec8602a7e70df49f8c0df27c54fbe1369296a7d33a8c9438f65018a435c82290f504d60c0c0c387b527d206ac83953ed817e135a9f4cea321ae43d413592871eca031402290a3007641143eb877900da1e0c04293e91f6e443c884840f08c6061c02d80731b9e3b0c06f816b27da02fc2428297268220449ee53ed81be477426b53e98fae1e6c07582ed021606fc1dd81f100aa43ea9eec36707120cd415c936926994d8e3a6873ea50f373c761928704f24f72943d04521ae4a1c83990f504d63a8c066830326c60d9c76192dd04f6195a943cec321ae41146e781691f6e4a1c9f490f4a50f03ac94392928faf0c0c13587b30fae4fac009823ea7d306541be827902da1c8c3a493e8a7d70c0c0c38142a7d30d841b193e7854a0c729f2c37727c709e414b433f867e03029f0c68f0e454f7e13c81a3261d) (q (ReplayFast.packedGroup 6 0x41e484943998b964a1c76181ad008a1d940a380f9038a017c2c881a1066e0dcc3eb83988fb717cc9b3459184d207142c880ef024a148415c85311c1a04e48b48303047e1f6c3e593970411383694381c500be420c844837310c7125c3eec68d212d164694381c500be0cdc1b985910faf04e4096902b0a3a409424b90f48b2307141348303047e1f744088ffb01da04c415d935721220ce42b385b90e4a4d4a0a3c14704f21644054819f0fae04b49ff90168faf09e49ff907c8b23051c07c826900be01d42c887d725fa454c83e914f0ed2060c2458525106e4514420841d23f51f5e134805f00ea4ff4705812d20521f5c4314e0b844642522c8c14701f216446f7d2fd0a421da683e813922a116460a3827904d2071402f807527fa1da496587df10ca08fc17f8335025a405c1bb83610e4a1cec3359030866b0714134807500be4b2c3ef823f05fe219413c907d06ee0d84392873b0cd6425a0a3c0f904d2017c03a9287028e0cd40d0859122ce45ac6cbc48b10c720dc420806b097116460e2805f06e6365c09c85910a4a218c24584952311218e8cf8489231916468ce848b23450cd607c8147250e071402f8337034a0dcc19a8399838a09a4181823f0fb64a348518ffa828f4a1c13481c500be01d41cc80ef024a0ae4431814722ce420c8b58139091645a441b852510824c1c8b1414784d2071402f830306e608fc3ee928110220ce411181470b2246a2431d2870a4214c44318373210604e48b44863a73204e48ce848923150e669438269038a017c03a833706060dcc43187d701da04b415d93570732424a431c1c5066e4a1c02f83730ed31da419ac139025a40ac814848906691da68478ffb091204c4844851d21210cde841812d203d0cd628e902481f309a40e2805f0ed2018c7068335066e038c4318279033e0b3c95a940306c600b407c86ed27be4dac18e871f0e79218e0e2805f10c60bb43b48fa502723f9429085251fb10cde02f81c504d20cd4706876926f64a1c431833706e5365e847848b21250cde17687691f4a365c09c85211fc90cd6706876906ce0ddc94388631c160c0c1b98335047e06843ee8811066e37bc3468fea9c1b3f1c099907c9c170d9c3b4928710c60c0c1b98335047e06843ee8811066e365c6f7c0eb02664d5c2c890929b2f41947f148639f9e04cc841433586ce0c0c11f87dd10220cd415c935502491da63b48ffb02663e323b4c129025a3e922e5c765008a06b476185cb0ed23e5c9fd886301be43ea431d0511b46037c3dcc1bd02d640323b4c0df025204dc8288ff520c20e240c981bd0b8e16f482f90630f721da482a47b9891609a402f8075031e4d0443187b927f2419a3dcc18f0e4e16522e5cec301be1d9402281ad0b9638343dc8f6504f206540de816b27ce171c6f780df032a05ac0de92fd1b2e04c4705900c9ecb3b0c0d680450eca172c3dc8e0d20e63d940bd8193032e44e413481c500be01d4181934d22a63f9c80b4f6581be07140de85c70b823d9480b936905723dfc89c507381be43ec839502da05a126487ac68d206141ce06f81c5037a05ac2e385c11eca365c9b482b920e63dfe3468269038a017c181818706e608fc3ed87dd0f964a044088209028e0ce42c8866523553d96076813121e91ee613481c506fa1ee2706cec3035a01143b285cb27e638326f7c0df06fa06540de874b1bdd38367b28e0d2272071402f818706e64a4c076914f1efe405c245853122a5383606f8e0d21f702ec14b50a381da0aec08f4e0d81be06f40b58e0d20e737e48064e0d81be09a40e2805f0606061c1b99293047e03b43ed87dd0f9620449fc8e0c9b2f365c8064e0d84d2071483993690572082419c86651c1a4032839d029091a40c27b2c269038a1ee61c48f652271172e06f87b920e6428c0c990fb04f20df40de93e70b82172ca0f817706460d6c34682e30e7943ee9f490738f72037c1c49073032a06f42e3876921f604a409b902aa1f73e340988fe4a0e70e2406f81c500be43ec14b4fe781da41ca7eccfcf1fce3f640c3849506e543ee06f80bb04f606f42e385c11fd603ac09b90f5a52645a27f5cfcf1fd63f9c0c3849906e51ee606f93f70f71428e85190168f731ee49f450a382523f1a3dcc0df07124f8c3dc506589163f9a3dcc7b90712037c0bb871f25f20a5a3dcc38904d2071402f87b925b93c1e0b693a08faf40a4245902c8f73037c05d827b037a05b43dc8fcf1bf204dc9d091688f73061c1b9930b01d63f8c2468fea8ecb011413481c5035a3b0c3eb8e671cf641147688e670f72038c3b293e51dbd1d963dc80e304d205f46b881c500be0c0c1b98765047e39443ed87dd01de1f2c4088f071e170a5c1c5c38b28353c1e05d827b024a3c2c15c82090cca0ce23dcced11e063c1c76f827904d205f40e2807506ee4bf472880ed27ca02a43dc82ff06b60d8415c93ab25113c1e0be81c500be0dcc24584891e0e3bdc3b293aea08b39ec0be8e3b024e50348904f7fa272453c8a2848906e51f5e0228269038a06b476180df0fae41947338d711efe411413481c500be01d40bd81950326065c76f8e511e0e0c0c83cc0ed057641ce1cc9356a0cb037c13481c51cce38ec890837d032a06f42e385c11e0a3c1c0958189281936b6377873c8faf3b0c06f804504d2071402f8dad1cce) (ReplayFast.packedGroup 6 0x157c47189e50b1240b40828948930309fc1b1491389be1432185d0ff00e601c403a8323122625244c0829d0616201c3f48e670cba197c50c89d308b238949e5906522130a0490050ff8bf2289c86bc6cf21ad43ee1d6840ca1eb0ad41f8c6ab0c050f9e1f3802307e1435e3a78722a18b03740475091809e11dc7f2c3a707d13b0e2fc88a7144d37be14d87f70561228e42888a29457069c2e8496589be143a2fcc96511223f9451592d10bf2191450c496592ca17e476149659fca28ac363870f10d228343aa880312ca27ec2c489e50da642424b2ca0d0eaa200c6f787230d6a1b4c4b289e50b1a274a851c70f10d1425e425886b0bfa1aa427d44718b1a0f04238509389ba154428745f9941a1d5436887230bf222444018deea12337bc3914e0b89be144a6f7cdef1c1542261958308a1071b4442d507d82aa05da815c3df0a253dfe37a8540917b1bd417445f98bf222f47bf905b13ca41f4815505b87b214527bfcfe514561b5c7bf49b98eaa4b1a4cdc29b065a0b0245ecfe514561b5c4dc922d0bf2150c2a289e50fff137428745f98ffe27ec82d89e52106266c26c86bf09da13ac2fc8a19117a224481548bd820622f40378803109637bc27f898107720c8c0aa860d00a2480c01c45f99336136484185f920b627942c689d3141a1ffc4fd81032112224442584ff07720efc4dc84c5241525964018def12c9266e50687ff13f63f9451590891122223c40191bd1bde26040aa899b0b06423e2c7924ca11340ac841d05b13ca41f62a488e2a0f30f7c306507388b20cda82dc7ff13f6137c0818949141a41cc4c081550b32160a4b2c98111570554450c4590b0d1ffe2fc8103117a01bc2c58589141a274c4f286d3021a043c47189490ffe22443f7905b05660a6c4b2855109ba1bd428686c5075217cc01c47ff9fca28ac36b922d0a86152c3ff89b88bf3040c50688ab13f622844a485f9130241ce6f79061900a485c96245f9864617e44f290178da6216e3aa87228bf33f9451586d700e601dc45884db10b6485c449884d056e1bec28081e10bf20ee43078a18914322ac4fd81031fca28ac363870f00e601dc450887b10ae485c2ba86ad202d22ae2729061141a3f9451586c70e1e22849528def1302266c0aa88ab0b1e160a830c4e5141a16642c1858120c2286436890678eaa059439150618cb64182832c65d1432418e2f28652a0c311644e9499b864e3f94515832302aa0c6435b82a50e4625943ac832d133537be03980751bdd417e0dc8394a0b70a6480b5055864e0c62822c4590b0140ee0aa8582a0631c7c348502d80e601dc45884db10b6213427e502b9fca28ac814c6d724594096448922ca03f1d5c3914fe58e923f9280bc2b3129140361dc85fc9ff7043c2894ff58bd2179c01c4feb82aa3f9e27285829fcb28342d18673272122c62c488b09fb319fc33e80c11f1a13542e94fcf8cfe03027e3d2db06d93e962a885d09f1b06dc0d880c09eff150c9164f65834e174a76fc32706d93b0e50c865d12253ad638d869b2459399e0f2825a9c4b17943054e0da5a61be2705c323130137e6339873e9bdf25246e7c29d061515862b087049b2f4b4c91647398e720c626b8c49f09aa0302464c7590e4522c626d857490c7007c0f8433986060ce23eec05103ed1f5e3c288288f53065c07087a88f73017445691f7023d1da694287828ecb17ac329466f8082105c1fd85cba63601b22d5c5ab0b2313942c043998d8a47ac01c85e703f10dce0c582bb022d0cde27285990b010cd6065804708d6021a003c785253a001a022c04521ae232475a41ad82d64e8207cc16d0e4501160d680f900d2011211fc3230639051e0c9837d03790116733814701f201140d68ec3047e0cd473d80c71c4a35c49bf433584d20714822423f828e03e419a8e7a828f3b4407c80c31d860e247338147047e064c0de816902d635c471280cb23ba3c0a11fcec301f2030c0228269038a051ca04927c828f051c07c8091018601140e281ad1d860e2419b8d711ca208fc0ca87b8847f03b411f433787120dcc19b85c7037a065489043739f1a4fdc176901e866f03b494993f71f9e04ac8b4414781f2051c19ac0d51e05051e73d8335028e03e219acdcf1cf508fe13481c51dbe0c0c15d9308828f3c0c06581691c4903e60228269038a017c03a81ad1d861d942e580f9207604cc09c812d20a23e5c8308ff525fa148482a90630302051c82f852520b6125496581fb0fbe219411f833506661a34833861b0cdd0cd613488b10d1a419a0a3d05102663e5c0968ff525fa41540c0813920c21484831826900be01d46cb40f98b961d940228269038a017c03a81ad1d8603e40a38337066a0dcc07792fd033e04948a9907d0ed20ae42928183228a125496581fb272a08221b9c3731c150cd66f793fd066a0dce0969410866b068c7fd83350262424428e886321110cde76181ad008a1d942e583992832051c07c8337034a164409c9287038a017c1b987d70a4a1a343ee8499092a463a3eed18d092e46aa3ebc68d234d0cde94381c500be0cdc077812505721bd42c881390fae0dcc6fc91690a36086c86291eb11111f5e7bf916922d6149424a91628b234a1c0e2805f2106424c1b984990fb90cde94381c500be0cdc1b98591025a40b22c8c30304d2071402f80751ff6)))) (q (q (ReplayFast.packedGroup 6 0x39c42a18e2f00c63e3c4d64e719f76019c032802b003639c47218e331c7218644d684151c6e0fb4a518a0a9ce30c9474080b7016a019c032806300523f447378e831cf2391430c80e90646091c1b08e711cea09a40e2818b05761f363e682089fa3019c03280630056006c4ec89ad024e04147248e4f1cb2186420a8e4d07da528c4a34fbb804e006c0884fa78a3e1b3c2fc87030e453b96094901886f315541bc4e81816a029c72bc32503790de637385f911ae1b9c03380630a821afc032863106f23eec013801b0222395c88a8129025a3e9a72bc0631cae403c74043799f7602d40538067004e006c0de837905e204447e88efd1e2e3b9488b4fd180ce44540948fd11fe23f7c15d91178c32258a88ac063044640da807c1271c813b960318e5705763b927ddc06500c6009c00d8ea9201e04a40888fbaa20b466488a91050c2a445a8ccd1b32332185c8cd51b38c32186c8d954b5865a220ca59c36b2963207c45b54af84323b22a4fc15502e53e3e09681331f26108c7c7463380ce019433c8632a14b108c819498d820a390a493c9270e8e2634a4f8f98931b006c01481f12149249e3a380b7014e0a5c7cc48f780ce019421182232201232e4c688cb00d602dc0538065003600a4493829703e223dc0f28e851d263a261108e889f3319cc34948c591824afc4624e2f80ca3ea47cc82231c5d52ae9f892c4a74f006c9d350a580ca52aca5790a504463a42a57c065043a52b61148ea4a957019478891112953086c86752098dc64822a53c21f043642c2a52c957040a26daa51c06700ca52862f18630a17f019c767821b217d527e3a9868d244a1b8c1bb9208a93b1dfc416841d07f20024036549b8c9e19443165237830a061c91b5499873e104c1fc54978a1a04428f9d1f308195256255840ca9271d2434354918d0617ac316548f88ee52361d38460a91703ac0a254898dde1cfa2bdc57b2381521e92a820ea90b0c8c391414b8ade052a98bc18f04e64c5a95dc1852575520e02e818d259552062be91dea8ff09a4104547d8316047aa3dc3e500a21832a3cc64b0d8951062ab85cd231e12fa310c5a326ba41b43a5855121264e5ca2085cd26d20b6c26e86d30a6e14348eb86210d8951de7c685d2941b0c84506547580ca084401780c0a8e7224443585fca8e30c84391546f8cf21bac39e546d8db21be2a35c4dd28d31bd436250f5877e43d427f86a90d5a180ca1382b2a1eb213c429886f0fee43d29fcc69f0d424fe29f2c6ef068e4f92a33c4e50b023e442a05465832a4542a31c6d70df144262f293cb2212194aa30c4590901517e2f186089fcb182c30480551fc9517637a8536a8b70f2c1ee8038a8b319740f3828f04b9515e196836ca7b301fc03e93d8a8331b34a0c54559d36438c20b90e4a8a7081487754518bc6513e2038630a89b1b94a25c7530e0d512643d9217056149663759258a88f079c30254458dce1c1aa21c269106d1c362ac870ca88313742d186ed0a7550fe26285d4a86701fc03e93cb00f200c400e9432a87b50eca1e46af8d5e214427d543d864a4fa2a1dc325286150e6331872aa86f11ac2815435864e41b2a19c48108fe13141f654318da6407aa17c2b3285b1fdc44d922ca857157428654298bfe509e43787f2a84b0a6c1595403864a01e403d9402a84713743cac6f10f2950869fe82f8a83f1b1c199835ea83718fc3228a1aa83347b495f541191221fbc95f494583ca079c4a2540d80fe01e4264847ea81301fc03d859d0b09500e0dc8174a7fb0c949fdc7530d9e1c8a9f4c079005a007403d811102ed3e7e26d84fc9f3701fc03d93e89f073e647178f830576087c7cf83771f354fe627e93f785664fc63fb8852a7d3137c2c353e58e9a1d029eec88510de17f29ddc01d005e07da9dac07f00fa50029d5c6db2755486690c88b4a75f4e64160536d8fee4db29d5c2c1245a4e663ba889aa72f168c2e8539580fe01ec9a753938db60a7c159933d05814dfe01680af02494dee45184faa6e719cc34b536d91361bea9b3c27d03aa08429acd30526af49bc08b535584ee4c7a9a9c04f011d4d360ed81dd0d894c7e0e68210a637123c1d18401265e114a985c0df07120a5a984c4930746186c20053078c360ffa97ec077092220da963c22b21dd4ad6137818f252d4a8636e872aa527037c943c195018149f606f9273832e03028d5c275240146a67bd80431f9922be457888ea31f018c8c751a7a2a2030403d831ca3471b6c37c519f8d8e4b4c8dd45cb8b960fe28cecf3502623c6a384c2f30e11463e033853e858b038406c8f32857b0af435082c4a31b00ec8c5c467010946262b7844ea2db0144088516b8c52085a8b4c18501da050a8b3c27906b5458e3c28084a2a701249da515180fa09fc060514fa3a63cc28a2c79f02151e7621584f70f3a01b289cc0e901da3c723cec79d0215448607e91c0a23f0174939510f80aa00e2886c74b0e79442e2f686f30d8943fe13081c3049208f287dc4970c2a0fea7c8c4a321f53e3e7c78f910a3a3e2a832c19b062a09fc1ad4ec3862a4832733c5510aae0fa2513c0db011d286690b881c941b0cec152831693f70ccc8dd91bf2469279613c836493a70e6c9ef85d4929317642ff48e38dd217e63a7870686170c2c2fc8a270e9e3b0a185ca0d0bf2289c18589fb0a86) (q (ReplayFast.packedGroup 6 0x49d60328eab1222019ca768eff081e53948ed80710b82018c02c8e591d0604bc0bf80c724ea1a3478c8271092e186ca7352759d92170474180c700c63964097816524ea16648e954ed80ce3bfc2098ef2a9cf447ca738015080124460338efb2336103ca798e290056006c1f58f130b7e53d46ba80b7014e2444a76829729d524460328ea700ce3bec30c80b7005224441258eb90646091a488d4c5122153d66ba8722a9e7006c86254f180522222a75c06729d553be371921ca4eb0194031841f1cb23aac7418f091cda098c0bf8077091e49d2a76c06723b60e0ca75cec91d82107c76354e9899238faa72c02b00361b4c36883eca9bf009c00d86d3022153260aa82a5063150b62c48f9ea323108c8ac508b80ce1074a64502b83923f4471f5021a85a4b127f8c50b1f753f462a88fba9c7f40ac7f88e3f14160de4507863d1fa20724207806521163b647558ef30c3610442b291911e3138fe7e88ff1039240841bc8a0f081e019c03294c121163b342b28e3f1de610448c8d4df1e213b3676c84151d99408620e90209fa346441bc8a0f22ee282c31e8fd0a3373bbc20a8f12a3233eec0e44ff186f2283c0338ff1232227642a2919b1df645d4a4fc42d232d466e1bc840f0ac9464681586d306f2019ca728ecea117103c98a4ff186f2283c2078ff113b215142b28379141e019c8cb908b0c7a282a7f8c1c906f2283c7f8850b07be281c3218fd186f2283ca4f8fd1127a284c37a92d112be3fce44887ef28493fc620780b9014e00ac00d84d707d2142c7f88fd10dea1bc47ce4ff180ce0194881919b22013f7e7ef84310866465a7efd191086a464a7eecfdf1c7107260e480671c723f747ed8fdf88663f827eec1c900ce38e47ef8fe1086a3f742dc8379141e38fe31e8e3e8393103c05c80a700ca072420e8417084610847f78fed1fae3ef47f885b909ae118c2398fe9265e282c30d8fc19f823fca815c06b11ad07260e483791c831b9c2ac8751243907260e48e409c7f190c50594c5140d07260e4841f1c85072671f902b0b720722815ce3f205607267c28e3c838f07240e3876c8ee71dcc37c54e7905a4a548fa9297001a4aaa815c40f0172029c26b84630aca40ac26e851308e638ec0328e3300ce38e4721932f0c32285c51254e59fa60bf2a71c66300ce019430a94c10c922892a70c4151dd9537e1bc94de9deb3c6420a8ef4a9bf1b4c34491950e4553762f1860a942f18f43218a16a9ab1afc35c853ca95f52bc7555195864a0bf28bbc6f11fa14086810806500ce53042078379262a45dc20b90fd23021a3410f912aa2ef019403394c12326441c3469085843e44c2810c06500ce5304207837900c610d42168423210a422c98a91772042147c09694a329a9422e03391950c661bc47c7508580ce4214703919121163a043448722a10b0de403393151bfe536484254db8eae51c2a6cd4d31d02407a7e0c68d043e3f02a6bc7ef056d4cbe1d1848f017202d430886330b6e159c9978400a9ab23a432188dca9a702d405381bc9f8b3f14a68c4231f99533ea6784350842452aa67d149084645728a0d141085a105c8a55141a282108c8a154cd80ce532e03290e50446452aa64c4332295531e3688722a057137481554c58de2528aa61c6d70e51530637885eb0c6952fe22c86528c671bac319532fa65e113aa5ec32b249952ee1918360a973061493a54b7816a009ca4291c0a93f1bb47e8544b9122511e3f782b0a88b07ac95f4fd38eae47327d9c0b5014e06f44ab48bb80e201dc45d8e1d08ee3b427d7c0671d9e106c76c4f8580ce390c20d8e389f07019c0318e590836393a2adc0671d06106c73c4379a03238bc38183790ab612bc34c8e31816e029c14b4e2f8e9e51124c6c323293d156e2ad88d692c71974a23495b80ce256c20e84291fa5256e0338e39082238da4abc0631c5d1f5e3bc882707f11d4e3eb80848ab74064490855b0ea5248637482f128951d4e3a9901906f2255ca2280631c62107420d8e5908223bcc0328eab0e0200ac00d80291242528c0fb83ed1d26142c10c8e431d92049c1c48e82924338c420d8065083a3aac3a984af004e006c4908963040a1554088898d12b5258e0318e5900ca3aac4b182bb0d320ddc7734e3180ce01940358ea11dfe08749d38e8e936f107420d8f1692af40644ab8e3100ca018c013801b0dce15544d2892b022204144db8f849c630194031802700361b9c2aa944b134a24ac0888105136e3ef4719822b025a3ecc1c48f82936f24ac00d8029040a26dca5189b303ee07ac71882231f5d4efe0828502a4571b9c91551b385364efa88ad36f136d436e88a918e8cdf0e7c33750a180ce019475090a1044a436a8cdc06700ca10642188ea0a333019c031853c924324841028946a22f509c15851158dce3e3c3a3921c9f1f02e405a806700c63e3c2db437986f240663738704a01f1b9c7e84ff780ca018c7fb8e49026e3e127fbc065026204ac7194fd180ce018c26e853c9f4f208c1e14f9d92be08145054f8f89ca14f27c3ce7300c639d676a812f1c9538be4938e2f1c6a018c738c1271c9538be0318e73124f249c09681331f0d249e7ce81291ff10de646b89270ab60de47d38e810aaa147c03280631ce238bc09981292002088c7fb4e2f924e235c2ad83790a3e15547d38e811f76) (ReplayFast.packedGroup 6 0x11e487c842d220d3c2e031806700ca402c07480b9014e135c231803d1df64e0c3c34e3f9e1638fa7ebc0e926f13c2e26494f29c7f072408181791c5b07040338721299a388c9d38e3f2142086c85a4e23816e029c78541c180ce0724031801b1d9e393c0748e2d1cf2049c0bf92ab251a1f0c0e090db1df246440638fd71c45464603380631c9e05fc09381aaa1b7019c0318e4f1fbb05fc074812725564a343e18fba8383019c0318e4f03923b3c7168e7902fe03a409392ab251a1f0c8fa87a7081e070477c8fbb81aa06aa0e0c0b9014e135c231878500ce018c7278e7901d201947508059003600a477e8e2308f211d47748ef700920e8403b876703823a3ca0281f89e0301d40e2875e9dfb010c77dc0c7010938b60338d6f1c5a3bd6a698ec99d020e343914e398e4a0d8a716c0671c5a3bec2e380631c9e16f477e818d1c7206e417e4ec18b86463a716c40f1d9213bc015801b00ce13dc77483e908c615140318e4f025603a405b8ef51c46010c7168f011cca061495587a70f0a02140648ec09c5b019c71181031cf205e40638e2c9e03150c0338d6f02c21c8ca4f80671dfa170c86d8a0e9deb103c015801b07d2019c23c88811df13b2603380631c9e04ac2a181030ffe2342760d30b1d813afe021810a9c73019c77c85bd1dfa122c2e480651d4235bc20780b700b200ac00d80290abe46441f4872308c605b41918e23048e01c402180cb010a3acc71bd4430f0538b603380631c9e05fc07480651d4202dc05a805903561f0c3e0928d107622941b982b91dba0dc41ad82ff061a4dc4732495b8d7e144a0e4c067039253ac7168f0112b64c24a708fdd1c6e38e47dd8fd3259138de0328ec91c6e3a7c77982211d7e1a347dd8ef50aaa538a764c40f092a3f7405c80a709ae118c0328059082a390ca6c8e831d5653d434686891d92098c391816f1c5605940388047253239b2a7ac06700ca530477a861b141553c626e8512a9c33c047168fe180ce3f82984ce2d1e024642932c0671cee39f42088e78a323019c85f8ee91df2109c77f50bf9f0a3bcc2088f109c4f10447524e219c4e10447104ec59d7e10447624ff1882a3a0a4adcf011c5a019c4ad8fe19d9a3b3a4adcf011c5a53ac0338fdd12b63ba471c8fe11dfd3fa62e287229fc3019c2138ef90b8a3fc27e8c06700ca1bc43184f85883653824adce2d1e0253ac7ee8f850e4617147e8895b1c793f76013801b0da604446ae4f859f0a10547f48e369faf13248624f859fa2390a780c06700ca3c047c2842d220e3e142168f0129d63f5c7ee8fe1003600a40f890be9fc317140338e091fc23fc63918fe9a3223eea7eec40f1f0a10b47808e2d29d60724033914100ce3f842c78fdd0aaa3eea7eed4df00ce018c7ee4fd79f0a10b42148f0100ce464a7d0c6f10a813e160338e2d1e02019487c82231f093e2631e864311c2517c46e4f859c5a3c0403391789e033f5c20e84171c5a3e147eb8f01082e38b4a7580630b8e3fa47c4812d1f413fa6a758fd11faf3c0421184171c5a018c7eb8fe9025a408a7f4d4df29b2421a780ce2d082e10742118f009f0b3e147ea4f01a302019c03290fd043e44ac34694c11e02461a7eec5650a0e15047e986f505ed3f069558f8b8b26219c3d74f859fa253aa716d4eb081e02e4053802b00363e2c71683e90a163e1420e84231f7a3fb27c2c40f0056006c1f4850b0172029c7c28e3d1f7b399c26b4e2da9d6009c00d92651c593e8e42584fe9c77207c1b54e2d9f163f747168e3b084613247f64e3b899238f2716cfdd03923e2c2078e2d084638b4231849500ca3fb47de84731fd20e8c71d93091f8138ee4148e3390721142716c463092a539403280591c7a38cc23984791c760e8c7218619115a20a441c844f0ace15bc7168fa329b205e27eecf8b083a106c7214f8b80ce3e2c7f88fdd1fb5465643385929fe33fc4a754fc580ce018c35f86b90a813e2e7e294eb081e3e2ca7285c50e4600ac00d84c907d246462af91949f4702d4013832323813e2e20794e529d63fc403380631f1638e4a6c8fa3025a235a7e2c0671f8a5334767508b8fee0ada7e2d08b081e3f140e491911c6a00ac00d83e908e63b4423194e51db20e8c0328e9b092a016430c88ad105220e4227856f1cbe05949f094d184423af28c8d4eb1fe253427e2d4eb00ce142c7e28e34a117422ca7891911da553c6845841d1f5d422e033914700ce422c76754eb8392527e2c7918ea2eb02dc05a87590e960d8a7c3c067122247f47c384191e2140ae8159175086a45e2815c42b293d244621089109f0f019c8fe8f129223107421191ac8393072481589111f0e108421180650052222486894e98436444aa73c65d03da0adc866d4270c093e1e815891100ce01947c391030446465a7c3c911086a07240338065220e086ca7890ca9c7f0a2410f90a0922340ac71f81c9122243343aa80671ade3e1a866d0cd1aea1d547c350cd88321d548665275915e4b42866cd731f0f43342ea49119c7e40ac8c7806700ca16fc2e089111d9e3a6c76a8f87083e168c38688ed11d21b5c9688545111e23448de91770e523c0630d88e0922338fc0e4902b231e1704033806500c653a44889275083e393c7508e79025e539c34694c11e02185c47054e780ce0194750822129d549d693a94f31c55))) (q (ReplayFast.packedGroup 6 0x39ae0e481270236235c2ac81c9024e235c207817f0772046c2a180e9038200ac00d88e91c960fb446892ab0f5e219c7538e6b245a12542c982079122162426d82069d4f1b5436c94a311c139ae207811b0392049c4748e4b11a200ac00d83ed117205fc2ad83b90a8603a40e0806700ca48b44488897111e212c41991bd1cbe23b491a87290cc6125c13994c1223e23840668615086d397e03380630dda168ca51854128ce1364469858909f5392e4db81c89c731ca48df922c8e07010c9e8455b83923f740e0841d081e07fc381855b29ca3bd2381c7030382106c20e840f29ca046c71c8e2b03723c1a381c1c1023607240ff81030e06424c20794e529b238e271fc38d0e4538e620e855a871b0e34a6949b78206424a1c5c38b05f91c0e021840f29ca1074015801b07d21c0c23180cb00e2106c24480b700ca0164014855b1d5617242de8723136e06341918085048e1e0ca218eba8e07103c2b287030ab63a043914e378ce25302719c6b50d62150245dc17f117538a63a4873c9c4f06ac0bf80e925c5387633683771c71233e0328e271d3d21267f88e768ec705fc074875d11ee46122dfcefb091e0e8c3c1882108a1081e42584fa823707047c382070392046c09481c1082e00f421080e90206019402c87631172527c2df90930b46166446888ed11a61b2c26d870f0b1213ec42488570ae215cc24783a3030a4aac3d387af10761d7c41884010dba17840e3876d20ea0a849b84763a1f2081a2dfc1c1084610848d842078392046c09488d6823707047c381c902360704081820721f2019c031853f0ffe163c1bc89d90a8a283a103c12b081e019c031853f11ae16fc2cc820729ca0804a5b8371820605c2103c41f29d9046e0e480e90382040c2078207023639fc0bf837109120fdc2478f0d11c24aac78291770f4e44b446887851dde0eec02488cf1df611d47144371840e0724081811b1cfe019475381ff03821d8c15c82bb1dc6387478984151dde08040bc817106e23d8a70ec8d722ea175245dc0d3223d1d8e45c817f01d201643b1928b01aa031c78688bb1c511d8e0328ea704c609c47638f150d1a3e1a08dc1c11f0e35d40ff8763081e02e405381c90382081c87c84d708c603a405b88bb1c52010c08d87a70f0a021406482971d8d046e6ba80651d4e02dc05a83732556046c7718185057239ac1b1816112af1d2439148bb8402466a103c1c9024e39fc6ba81ff016a029c1038ec90379081e0e481ff024e39fc6ba82070ec70e341c28722840f07040e481271cfe081c78687631aea3b0439147638912019475380e9016e02d402c802902da05841918e291cd6091c03880cb030a3ae4134876126664f0c77142079aea43e4a6c41ff839207fc1038763025204ac76a4763840e07040318e4b0842406a103c1c9020607fc4ab81c100c6081c7258d93083a436c7724207839207fc0948fe1040e07fc0e481291ad2040c4ab81c121b63b4c24487631f6617242de8ed7031a38cc23188bb0e46019474d80b700b200a40b683231c3a091c06580851c6e3aba719c02b0036399a3b1c76303fe072408181b912ad1d8e0ff81c90206255c74081291ad2407a103c1ff039204a46b4810312ae02d405380431c3a05b439185c90eae06f20ffc1ff040e3ebc76942078382081c0ff8ecc840f072403181ff1c96019474d8d69038201641008e1d1c7e118c2398ed1091e0e8c1038e731c661e9c3b181851cbe05849f094d11db11d8e0ff81c900c63c2c7254207808601c4074817f1df6031c3c38783251a1d8c41b8207022d38fe0e48103081e02e4053802b003638fa100c01b26f907fe0e0840f0172029c033841d084607fc06280cd2282533c8ac8f7b210211e42e384d683ff0704211841d22b2019c8a0840f0382108c05c80a700ce00ac00d94cf03fe45542398fbc83ff070421181c900ca43bc10f912900c64074074803d00b201dc24783a303fe1e9c1b9913f04024204452817f2142080c94b4201816e029c81741ff80c6407403290ef016e029c02c875f040207fc945817f03160a5c840837d227d402e0bf8f0b81d24aaa716c183035523de0c692aa8383070403394cb11ee0704033900b1c5a3c2c897843522613c2e71681c100ce019488184351e15440e0338065043e440a896c02b003611cc8e9896507d138fe26b909307d138b62078e3f29ca070447b90db1c5940ae0c681169c5b402c7164e3f91ee07040338e3f2056436c83850f98b82463a86dc5c729b141c68388429085a464a838d173086645e2805c0b726153c1e78394d29c7f103c03394e5201537fe2168dfe91ef070447b806700ca41c4111908c91ef38fc47b81c11c5b019c0328e2d2202087c8964e2d8382019c03284331c5a3c2e10f91069c5b019c8984ded89de042a47bce2d0392019c08180b711ee37b4785817911924b7247bc0b7014e4ffc0e481c111ee10cc8c890f901d2436c1b38e30a323019c0329106a1f3019c0319026a1b7019c97282bb22c923de71f81c100ce23dc8c950c9843643227b1c0b7016a0c341ad4f0b8382072409988d69c7f07040e48e3f1c5a3c2c7b19084a1434a3407488a504021d8a842c10302f13d8e05c80a7081e135c03384791ec6402e6ff842d1c113d8e9f0822300ce4212785c0b9014e103c26b81c100ce07240328f0b1ec6) (q (ReplayFast.packedGroup 6 0x1c0e06387029f0f0344a4e4f858c7e514a7c1c05f25693d8e06693308f7306343dc433984d60ce279fc70f253d051e06f81469d7f03ac75f4f0180be3c0278ac4231f09052e0c4814a9e1b1b4ca354f07892e4c1a782c0cb27893bee13c92929deb1d2c9cb4eef8eaa4ce2772c0cb281d08ee135823a9dc703548fd44538926114a456c061115922a601d88a886bf1b1c1af49e383ae278a2adc19d0ab5188637686209daf0a148b54ed1865a220a766c5892059229602e88a4912b031444a4ec9864247fa763c61b061538fe3a68e3e8af706742bd4ec58aaa403a760c74729dd1c363a8870c9d771d24a374eb98e8e4892757c27d23913a9e0aa85849d0305542c186c3063939f62a987e09cf701cc03a8dce9cef12b414080c09cdf07b412d4e6b82060ada72fc55d0b9939460dc85d29c9b05543b14e4b839a083a723c5990aae1732722c55d122538fe1a394889c4718ec0f3865d1291388613b82149c2f18ec0f3865d045e252443587d09b5b00cc00f81f6905720ac00180110b9528963769362942f0c8c18b49e38592084a4a3c1cd0425244641b88ed80220fe2470c6c10c610ff61cf83fc91a712b40d1873b0b6d23460e2947e919f1bb427285ad0a6d23163a587408b9f038c06f85ce91731bcc2f1862c90cf219c8fe488190ce3c444408f1290cf24447ef48498dea14c4175457b81fe15ea0fac1cf03e920ce0358ac28ec7137c2c1475f8bde00e22e4c7570d2d17161b2836306420c722dfc0ff0afe47022b6c3611b5a0d6a2adc4a50afa16da279c5f108ae194a20fc023074e525a1c6c0ef0596049219ac6f10c5908060e6821683ff09dc10841c9873e122419a8787038f4a541fc41c18cb617f208dc6d90bb251cc37d40598bb218dc37d889110d6221c38a85fc8057018c0e080590056046c21084232069046e0318e55083e3962015c06300b207fc0e0802b038e046c0e48d5f1c8a436c1c641c9881e105c2ad842300c607242078417083a156c0318e3f1ff9072686d90008237071c02c81c10392040c0d384f302f2105c21180630236080481144f3839213cc0d381c7210913ce02c806303820e34031820109e639320e3c0590382018c0e3841709e7105472c41c780563a0403180590382072420780b9014e071c7228e4d09e6394c26b820108c611cc70b8e51008616fa279c0591f05071e031842300ca404410d93a7200d00ae02c81ff0382072420781c709e6105c0158fe90ab7018ca728d948057108c2dc85c700c600ac2ad8183206d156e03190008057108c2e380632002108c20b80630056408c03182011e7d00ae09980cd0e4200f4031806527a2118c71193a70056087c11290028057105c031802b0036399c80944f380c6016472c805900c6019472493a7043a391a0e3c059038e018c1c6cf831ca5071e0e080590237018c20e90a480b3070402c8417083a108c1c691810236103c0e390db07ef171c36986cf0ac9071e0e48059025222e40e08423082e0e3408d80e90206103c03281c729e215941bc908721fa063424a80cd043e447c89582710d1a461a0e3c1c900b204a40e08423082e0e3408d85b9210e03343b14059871a046c0e481c100b2049c0e383f70b8e21221fbc1c90382046c1c68059024e071c033806324ca16f471981c1071a046c0e481ff00b2049c0e392650b7a156c2e480e907ee13ca2adcef108223c3a279c495031a233c391838b070a3b1478382631c420bdc03880c925590fde36790bf095e436c1fb84151ced071e081840f038e53c42b241c78d9e15541bc90bf0b1e12bc7e28fd10ad901661c6811b0392103c02c84f30aca0de40e3858f1f8913ce08194f0838f15547e888d111c2182446e83bf0c723bca02cc11b00b215644744059871a3e2408d8543039203a40e081032126234437f889110960164208848907ea234c2cc8ef1031a3f0202cc11b0a860e347c486ff112e20cc44887ef111e0724081909311a21b1c45c80e90382019402c8437073e012427983bf11ba1b442e288ed0dae071c7528fe90b72156a0e3c70f237a071c3b391f511ee0dcc91a45c58392040c84988d1077e2374368838d0e96168c391855b9f8a231430643f58b12136c27d438d8ab6103ca72811b03fe07040e481030172029c0328e6b07ea04a41fb875f0aaa0e342e28e6f1cfa18645128a1707be424c26b45c5881e539484994d8871b04a403380652982219c2e2838d0d1239f2433c129081e1d7c2aa94e50056006c391886707d6528c379832505ed219e20794e502521d7c39185050206019c03184630de2424c2a08e811cfa11cc9978e7a8ebf5394015801b07da53142b645c58b8a172473e456d80ca0fdc2b686191d4a436c737456d93c604144a343f79e22436c74143f582360fd42ac88d687eb22e4735855b081e0ee408d8543039203a40e0802b003623a43638e4b07da0fa42b288d11d4e48b44488897111e212c4198e5f11da1c3c75794a311c20fd41fb863d086e00f42b6818d031649d22b6d4e500ca016495587a70f5e219c3af8eb921b611cc2dc9077213642540e3856d0b253ae6033806500c6444484c81c70b7a13642a04eaf91d200ac00d840f1c960fb4753811b0a8653942b2922d11221fbc735855b0d721bc430588e1118a18f47f487230b924262725ce4b11ad23160f083231189) (ReplayFast.packedGroup 6 0x545aaeec13d02e510de323806b086e258aaedc5550ffd57660f58ad8abaf07b4aeac28f04ad574e3738555243952ce14794b2aba30ee430155cf9da25736919949ea20707b4881825aab971fac4394e17840a385aae4ca190565571e0108033022151260f69448929318e44a455c5a84e180aae1c1ed21e9566e082959a906b0efc5c4443790e220d421b55c182aa55b2adfc17302ea56f60258110ab771824adcc05503e156de91691bf0e5556d605e84d6ab670a0451244e789ce4ab27dec6c71f7956c63a7887eab5f139c36255ad809e05daad5c3b907e956a6a2d8608ab4f182c30495a580aa497e92f83e893030c744c08318ab47225c43a861c9a23178c68855a18cfa1304348544f8de2513aacfc285041d56762038448ab370a6c91755998a9245d2688c407066933e667c8d10ab2f041454a559582e605dc06c808eab27008401b83e89a2333cc2c58d109d6b3ad43fb82b10d4e1a846cb55898c7e5622ac8c5ad1fd5563e1919556ab0f561c55a558d8a8a562e2a48a8e8ee71ab43508772ab1319246675007811a401aac3c54719c5561614d86db057d560e9b491d8ab031624699557f83ca2cb2abec6d9179955ee147836aaaf32f045c78545175155de5f38f85195155d62c48c9c919b00ac466402580f60094ab450bf8b1242faab9d563062d55c636b86db0db2309aab7c4a5094e5332ab6c3232aba0c64ab5c19502e53ece3638fb2aad30c6418d807d2ac5559e03d807d0635559626e92acaac70aac1568038aac301ec03c8176aabf06f40ba522f8d9a48baaaec17302ee03640de4eb591363ad2aadc3b70071556618b864d0d89042e08587cf0355555e3688956aaab1b5ca175553836a0e5a910c4d90d5a4882aa8d4b30e55553e0f282b0aa9b0a14318554b8da25212910d2210a25440e88187e6aa930794a4f53318db64cc2812c711204953363a394ccaa8f4b44a23d1c711221aaca2355458d42445a87ed0fd0dfd550ea138948aa83197408d55398cba54e2a9fc55526dd54f613b8692aa7734cc2c58d04aa7307b46f755378de617bc3624bb3973a162c5d95535811a0f842414e518eae3942a99c6c71b2d54c6645858b193954be3a494849c1b1b1c706546da49651b2a96c2a51e1954ae26f850d12ca0e9ca94c05307d5549e0819424aa4b07945a25523a8520adaa90c4df00aa01442895055a49a04f482a4def8d9a37baa8fc32d23a1547614791d0aa37346c7118b2caa331b3c15286e90d89545e90b949eaa2b1b3443447718ee21beaa89c2a5063d54460f6950f865a46caa86c86f1c45542e32e8868aa1316242c68cfaaa0f16242c68b9a905f21944175505841e18d2a81c10509f95406436881ca9ff01541f6502589b64dea443c29b110e4092a7ec3c1212d53ee2c48bb299f316242c68cf8a9f3162469a5175820a45d2a7bc6bd0d8218b29fbd3f70a0522162c68884a9eb055c1aa85830d761d0240bc817111d3b7e0d38edea9e71974a77c1ed257b176436c92bca4930c9c92454ed8cc652da97cd2f90d3153ae9248692a6f71b2c9bd54e58646435aa71c1ed26134c248dd545386460554a2954e18992174aa6cc4c90b9953462638690a99f139429b54cd8dc61cf2a65c6e10d9218dc96a54c58ac61c129c0c6d9270152de1448694a94707b4a4fc29b05613a061918e80a117422c38d549d8e9e1a4245cd4dd29821a5445c9266a8ff07b415b5473a0621a4c13b946f81c60a5aa35c4cf0d21514e2c1944b8d6a1c8a6f7cdef0e35510e19082a506760c629e2d3c50569503e31b946ca2eb4fe48ba53ff89ca3dfa9e2c6ad0a0147160e091c528c53fc684b8ff0a7870c9c1b553978936129c34b538383d625229c0c6370df54d8e3fa87f710a21c6c3528500a68f0f0499cc65b02354cce1a886ef0e814cc63668d96a65f47bc2ff53098536512a983c6f10d894b8e87e922ca593337c2a58ab0a56b02f41b152ad8dda1b127fdc3e11ff54a7e36386c9178d4a660ae85d0a5271d1c7e85265805627124dfc02b137d48c6196902ca44b00d40118110a44700cc8e0522182060aca8ffc10505653ede3678fb68dfb041437e51fd85fa36e28fdc6df065a1caa8e4c4c90eaa1a428d8c6f10c69466e91893c6a3230cac9689221278d461e962924b25a10ed61da83a70c11408e81188b4a2f348cc395517787aa517a8bad22d1f8322443f7884b1f8145aea2586fea0071c3c801514191221bea898c8910dfd44be2f1912a9147228c280512d84321872895c6e50c59440e90b82b6a1fb535c44850f980720ab4440c4e90d89219e4338880a17f136c85f88b0a1b703dc29f50bfa44613ea852c4e902423dfa850d0971121426e2748100a12b190c93a508781ae1e3a842c645268d41de01181f6a0eb1d542e948cf880e233a6e7cdcf24624afa457c8af245940de1958c6e8ee71dcc27d502f87ae120a7f9cff3237540b67e391ba888b131c1ea8444a047224c96850138d8e1b2c5d7500f83220302803c3e30905400e434889125a13ff6195888c9fe32244a31492b805624aa7f0c8910df13f7e28193f1056d269601589a49fbb10f4a604fd18dc61d027e2c33311164b9c3954fc189fa1ab41594fbd8e1e1b5c6cb4fb3a5a61bfa7d7c6d70db62d8a1b8c1a706e127ee36f89fa9f13031c9c04761830e1d8208dc6370235))))) (q (q (q (ReplayFast.packedGroup 6 0x55deb5c85e52d965bac14b84cd200e55dc345860b25f61952abbd6cb21225ae42f296eb052e133424183b908fe116490f92772a965b9cabb860b03c2218cb3291b72382599c0b8810321f955deb6596b90bca5bac14b84cd2a965b9cb6c86d10e4655dc81486d7111e46f481886632dca45aab75c27504f61952abbd6cb0bca55dc345868f0c16195480392faaaef552cb739576add31164b6e56e78bca537433891ab0ca955deb5c96e705ea3884abb56e7ad72552cb6c85e52dcb182cadd93552c971bd4b2556cb8bca1b44b6587230d163f9483156cb86465b2ab71c275048d5b861028ca0adbf52cc19f55b5815256d2b67d6cf1c495b762f2860b2d8a59fab6dd5890a8a18fc6705277817649dab65d6cb1c495b66b4793e2adaf4bec7ff56d5ada64bea63dc64918f55b4e2f296c4ada302b414b4f05808e3c12b67d1092d9e39faaddc6c103a256eab67c675272e418ab66c19901ee0492b65c5e51fca4422b64c19b2381218e0198862ad8f4becb62c0550c115b0e1d38038ad83310c2a28c54ad7f02fc1234815840a3472335c66b10fa2052b5ec00d106d3ffe2f286550cb219d473fc3b508c1395673f8e5502663ffa73fc127025239fab28d65118b15aee5a181e517814246b5c9090a7e34fc495f56b98eae5ade19294c6ad6b0ecc23056b391fa55ec46547f18fe20ac2b58c6630ca9404e3669012ad5f41d4b4185d4ad5b0a0c10856ab89521032b21d64316fd266e36f899a985331dc1948c28ad530cac1b656a3ad460d7c19f88b3116e1fbc40f96a7257e31a2b53d57b15ad5a8eb2f96a30dfe2d445e78c772d4b55ec50c92bead47224444d87ef103e0dacb5192bf051e2bf2b51c28f15b142462f290910c11456e8ad872722bd4cf6a4f933d13355a860a78582ad3f0434ab6c1512ad92c6631f8b18a8bb1594a2e53af8dae4ebc814569d8de6491c3625673acb259cab4dcbcf1fbe34b2b4cc32b17a15a5e01e806c98772e1c95f8c3aaccf2ec41fa8bbaa94f07946e7523d865655ec91e83089d7b3af474594a7213d08b60f2822caaff599cabf569583ca4afab49cc9906563162abfcba92afe4afc62a5691834614fa71dce3b11355a3e05580a906c14246027909101b6023c14b847704ea4f2ab43c6492d0d5a3620d84331d9d5a0e28b851f23d5220637a8880a1234df434a96832122192c305804f03e207440e68f0d2d170bd4b35d64d2cd55a2658d96878c822d32b42c6590cee091ab41c04f2cff179432c92fb0c15365e36395711b2d491e153967ea14b42949238f0ca6fb013c9be56818a4e146c362566fac6a561a75ed66f1d7959fe1548038acfb127c26b567b850a0842ac5d58b199556de36b95b6acf3448c8b8830320d538e636b8e38acef1a7c27d56758bd2182ab39cc3906662fb2ac3d5871a3d59c61f485e70c1559be11282191d3559b637a84e905521b128b5d16b0e5559ae76c9129043e43bab34d1b90072043428756678a8a310ab32d66519e219046aa5665ab1246dc1fa863f1a7d46de42988510fee22648db8bc2acc7163c811565f9a9a597c69052a191a616dc0d09320a2d747ec1958bd6867f4a846a442078dfe0cfc103916aacc332ac649854518f9597e2a28ce4acaf47ecb2b86dd1849595e8fd96570e55493e65c8cb7190a326c6528207249d5976195830494fb0ca453e4ebda1b2529c75e482b80c220aab2dc05302215966196965786562f72b2ac14f0b0d594e3fe88b4aca30fd4630564f865625b207ac0f301ea1b12b26d63b21b2088c75e564b85fa0b9a8cdd2bf0656466a5efd49f17bd592631f8a0aac8f504496855cdab9a47ea7c2ca0f12be3e145055645853e0814903564398664afc3fb889b0df64b4436c8cb6ac8313b42c1563f8a8a2ec2abec6fb25a255f2b1ec329236558ee110822b1d35408e81194c2a2d745ac5d8433fa2d62eea19ec33d067d58e6557854719b9548e0f69522ac6f294c2a58b8aac6b58d42a28549146d58d6588854b147558ce378862ea19b433415856318a7a502c29b554783da551a47ec02b11f958be0aa8586ac5b2ab42c58a9aac570bf41725629815602a41b15627969a07b45e54c018b12163460056258646216a71dc28f1c75588e2c785d2ac4357cc92c561f86a24962b0ec32d06d5581e1e09606ac37168c75d543f8aae50fa9f8d3f107e958662ce903aac2f155c4dc4dd58e9637527f5c5991fd5585608290f4ac27158c4dc56118dd25312ae5d5cb04b9583ea58872aac1b58342c4858b19ed583668b858d19f9582e2c79074ac130c8c1aa814d0631581e1df8cc4ac0b0ef432389629fb30d4c33f873e8e87169c3a144cb8e963f6439e44bb899612ec06056038b123042b00c757242a0e6aa24c6c928915516aa285fe8ebf17b43af55d18cba5742affc8470f8d3ad63648eb4a0ab22444478859237a41542b948af8dae22baafec32302aa57f47f555d18d9207b443d886d242e0adc15881030d56574428955fd8b5e2602afdc5530ffd57e614482568883101c22055f78fca206aafad2df09653ad60f68eb4abe71d2433c8ebb0d264f7c34855f190421e0aaf7c7490e7d57b63a49488910f1b6c44355eb846a095aaf4c3bd0235579e1e083bf197d57963a795d2abc7101ca6054f9a9f23482af0c2f3241147fe14d91feabbf07b4aec551783da) (ReplayFast.packedGroup 6 0x449489b8ecb21c244ec80a8073091204c413194b8840f137c7cd8543040d0fa60a096b92b4a0f94b3f845d1f2200642a182fd07a2137c7cd85e521221b4410381751fce44cc2c785af037a029c05580df2dde085434a86632c9a408a103c55b231e14e485296cc828305040bbc0190bca05dc30483df2cbe05dc00c96b921220f8c1ef83cf2cfe561cb3083232db64b4444d881f040e05d40d3836d11fa0c9cab44207adb64b4444d881f00fe0c8c2a1855b231e558cb7b83172abe59ba0bbd6b9212205dc0aa820682ef1794191817502ee0fa4306920311110fa6029967f076a0fa4a69956c840f5ae42f286092b4a0f94ab6967f017239fa00cc6d1040e5894b2280188cc3249c7398e711c69178614e877286e3461c14e96a906e21dca00cc2072122245c33096b900320bf42f08cf11aaa20cc3208ed88bc3245c10381e909be0064368885b064617942f0860b2b76078436286d5245a22443f789b7257e2f3431e8b96936f31d431e8c4a8bc3245cb5c820703d20064368885b0646179430485e10dfe226c40f8f9b24ca1b441e883e515ce26dc5ba957b06525bbc5b149b78dfe22443f78f9b170e26dc9624b878dfe22443f792652dde2f7a573cad915fa2d3c14e86d9136e50ba48bc01924ca081c2f29091122e50cc264847f200e115436887550c164be40f88f8d2d5d245e2f295a68bc332dca368b868033081c84880190bc2198626483df0905178600c96b9040e07a4368885b064617942f08bdd221254841da866109be1b44a9081f123d61b542f292fb0caa198c0e89109076a245c5b98b850656583cb534917aa4207844df84df1f36179436889172d0e2b9ca34965897bb1794368860d07a20f943308bdd17962dcc5c286dd06565a9c40c91bd0e5648d4331858f0caa1d8c11a813d24792f7626f89172d1226fc7cd8ae72dde5962573c1e5051e46ccb778bdc922f26fc7cd8cb5187252cc36e891706665bbc5f64917a57e1fb48de888d246a04f42c787628cc326fc7cd8ae7161517862f286092d72081c368885b06461b5c916889b103e42e400c81e91f3617941f28e2522124bec22e86550cc619dcb2b8e3909aa163c060814f0ec507a6368885b064605062f28e810c1500662f28609040e1b4442d96b9212217d41dc95a508c6132423f844d08b25a94191801902822ebc5dc8b73170a0fd41958853103e5a9a0a0c323028207a42efc32b119507a61918c592ca231844298589217e0a3c0f2881f249e3f7a0a0cc99187252cc9f88ca28033404c3878b3315ae2d3457d8b3b122e24648db86dd053a162481284db07ea050433086af10a617842ef87f7003207a495f56a5899211fc22a845928661b4442d86d7245a224442596f52062595e33186771c723e34b0555a58bca569430548cb83ca5a921ccc24906d5081e2f2860911965ae4103926507be0f94ab696571a9a137c7cd85e524ca1b4430588632b760e6436a922d11221fbca92cc6b2a4a2f0ab2bc20707be595a631c7110e26318ab51d2fb2d3719c432a4e318052019471881f11d79599612493c69197081c2f296650bca182446582072d7226fcab68cab0bca595c26f8c6917825aecb43568983ca5a1e195919b1ffa4afc11a813d0fda19542c191bd2ccf198c2c7872e95cf5bbc573565787ca595a465c5e5040e232cb32c3df0c11232e2f288cb0c113a068848fff1cfe073cb5f48cbad7240a444d881f2122081c74088cb07ca223c8de85e50da2595c30595bb25f6195433195b723f60caca348bd6acaf5b5c7124e8187ca0c8cab6967f017223f473f81a702aa05d2465d6b9040e3a048148891119655b4b27c7ef18665a545bf556d87ca0f44191967f00fe55b4ab18fff02aa0c72740c5e50c1217941f28b050c1656ec97d96d70caa198c71c95b70b1e3a047868c7aaadb01fc12295632cd23dc4285956cac8b179433886552c873abcb195589a2123892573cb4d15f62b9cb2287fb0eea200c45b91b52cae08d4b58557780f601f418e555f864e55eaa59c1e51709488e195957a867f347c2c68d04840f081cb5c85e52dba182c304844d1fca11640f095bb0772015497d86550ce20cfc5e78d2d29f25a6c0828ac2867f198c19f9223195652cc1958c68a9675b7c655522395f62c2cb44832b2d450cfe1918317063a0c9c09e833f236e52cc911524f86de0dc609e8370a447326485f8ca2a36f2ccc85f8b3aa237488c12350b9919600acb2796b291fb232c97688fca15f0294057955e9a0f34842c68d069ee301fcb614f6d83460c627adc71f0d252c66b438b189c7738ec88d8f71049e42e271dce3b0492094c7b64e3b9eb6092c8574c7b865a0cac56d477386560c1a103d5772d721794b6e860b0c123f940f095bb07720f8c239845903e24bec34c8695039a1c7c33186710ee60c9c18b8c7b2cca46dc1039667053a5be263dc3270772078481486d7111e46f463d964b22d531ee81488911096590c63d83f52b111dceadb94f9249e599437f82071c761dcab7ccc6307ea316ab7bc245007205440ba8edf2ad15bd64d2802b07ea26a2b79c58f1fcd5496a9292be98770cac61d56f1814a02c414b47738ee62cd261dc63f17b52f7e5ba8afd03ca2f7a5c3cb87161a079461d56efa48e51a2b20c1532c8151a62729468addb178cb1956e5a6a21612b68c0bf2da1)) (q (ReplayFast.packedGroup 6 0x5ac637685b50e814e6619986db0c7e0afc9cc92d09fe30eec2c6865b0c863fc2a57c4ad094a1d927b6c19d1ed9437e37586810c5d42ee27296b4857f081415f50a7a14e52bc74950a7a14e087c10d90baa14f429c11290de9f6f3edc17e55478dae1974aa356afa99a4f7c75c410b81d205fc08556a795ee07ac56356a5a1261544b51c0530a195a7e199829f06095a6e2f5969aad13132423d56878ce21d9265bc07d05023f3a5f5ccb7186e0ccc5f5567fa36a0ca496141c1877a0702a2bd4b128ad59c63a8855f243959be0f281e7178d2b165628b5d03ca2b92562c1eb03ce2b12b30ca1f123607b44a7501b807e01b273ace75027204b480d5659842a084416a9254acaf47ac3ee565381da0512120c68504821952b28c32502e94d369a68246ac9f12942be948cac9b159cb24c4a5291959161d583eaac774d34906454d8efe21542a655c98746123c1fd55af807601b2183c29f060d3d1603a80731e8955b6303956c8f1b20943c655a78ea21752ad2c1d504fa083a417c82f0cd10b0e02e805f058555fe2ce8582aa8b0a1410a5447a88e1a74aa25447a88e1bea443c6cd110d4d0e02a934303f112d624384b4aadb01540fc555f899e397e3aa8e5eaa4b17b42048630aa17129423055078d861af429d54e9947e152459654d38b26051441d885ea98717ac31754b3a37214329cbd3970cea194aa36c629088d4f0e7288ad2a70f01547b8533d8b5a1642947c6df2679486636f9219110548ce0c8807b01c24a3a8a0d25504252f7601e80eb019a05145ee806ca02306347854f9d892a52627c2c48929313dfe24783a307f13d8e2158469270d077612381dd0ca51e760c18f62870300f43ce437587020dd43914e37831a047a509cefd0ed22292507c5e50ca9282e3398654940f1b0c18c499393260bba4ecd23325891ce635e86bb02aa40ec1918738939b05544d6c3230631264e19388ae92f30a7418342bf853e0afa0d4c0cd03524abc036495f819a05fc0d487c30efa4a340368005255524f68fd9653240d241e09481271d05235e3f78713053a48843b640b98172283c01595b11359111614f8329057d02e671b8a0b0db259248a0844501721d244358e371416241c71196b7140d13663399062888b02e43398e372c92282c36c86f70df6226c40f89930e9201943498289088a0bd47c24445a786522205cc86b1c6e282c05c8a071c46241a05cce372c92282c36c86fb112e1f4c42587ef005626b4033806500c611144e685e50c12182c1dc83d903c227642c680b9231e235c2a1901109f63e7426c8f7e81731b4450980b9016a163c2db927528da257ca34893d054a4afc4bc546d8da20cb4199899329b625e246bce372c92019c031918f11ae150c27d850309b204a47bf8f9d045d38de03380651c6d50ce36082eea7e30f64a2f529f8c5259ea7c3c4891f0d0ce60c38338a017049c8054fd98e923f627e8c7471fa1318e3878c62883f1b3494f43b38766107a959c27725654de60959378a59f1b1c96740598d920162945c05d251548de0be9236a56301cc95852658852010403645cb825a3e1c20e91f50232005400285caa49f01cca5c52038d92542a8dbc58b10f542e63a590b89fa31b8c39e82871fa145e62d485d29f9f038495c4fc79f8e1bea33ec67d1f9d44de2d39492a24b09ec93e50d186960d2406050bf83760e5a85cc59d0ba542beae496a88c6b19547578634a14b01ec03c90aea12301e403f8480a09f01ec03f8586a04b0484a6a500782420baa789d24711013a0616886c49cff1aec35e81009ce3022c23f4025864601ec03e80af01624f9c0124e318bce0f443044c3bace2183a614c58920492fb61958b6491b7236c2a589b097bf1b0435c82e897bb20ec3bd4ba78c4e1b125c3c325037205e25b1c4db0a012c662c785d094c30cac53045ab8b02161c2d5819d01812b9e665858d197d28ae3798630936f558cb4f8038924f0aa48e04917985232e2489c64f0d2923f601c81512ad120ce37a95ae8c1b4344a748f128033006416bd45f29ba178c02a96a282ef0cac8bc92be82830b5c362401982821d5400c85432d7205dc26485d525f2487c34c41e98cee5bac34b417782821d5400c85432d721b440bb885b03d23e6c4b2891300a605940b583d105fa1d8c2ea859f0bca38c4b348d71048219dc32a41e983d2050229cc58f14560db20bbc6d102821d5400c854302ee216c1f4c59904c605842e842638b323f9a0bbc6d1028258943aa8176840f541c5d3858b173105deb6596ce828305dc10381410032150c1b881412d7205dc84880192b0e150c131837187be1f820a0c1770282081e6a68ce51a96549432486d926d905060bb96b90032150c8488141040e244cb30957904c613942f2860d03c25a1c6344263acc255e4b6d92d11122226c3f78803103e0dc4abf4207828205dcb5c80190a861b442f295a51f36137c4b283d107ca0bf4103816502d6161c2c18f910b1e098c4df8cab2dde0d74b2c91371d9641ec09c84211529098e17e85e50da2182cadd92fb03e20734a3486550cc6408ca618b19116622dcb27881f2c760dacb0e8c3a840f56941f281410032150c4b296b905fa0f4426f8f9b0bca05dc84886d12cfe3e4422e83e9137e32ac10381750b0644cc0cb81bd2dde02ac06180df2d1e4da410a9659209e) (q (ReplayFast.packedGroup 6 0x1b04b7f4953939e162c4fa494ba836001a4a2c65b1145070ea2b8ed0800f001c0e1491587b239f2487c74929a123860b593e0901b02cc057807f00f65b92003c007006200b400e802f101a56c48f9480d901a029400e80af11c206f403c807b02e200b448788a70aaa0442487c71f2149238649094212899203672081c28edf0c84abb40258062007401245c5853a42ba003c00703862034a1e80a501620a5c114822b00b601fc03c806f003a01f4017807b03e2171485890b7207a42d47aa90ab04220b4c166848f0746108c0628611200a42cc1fd818504d61dba42fc2f31c5d2036717943d05e5171605880a5003a00bc14b81f1089f088c11582292139070e03e93cb0386287a18fc2a52aed001e9e5800683ef1af447041c38c765a6c514400780fa01ec003831f03860d44a8941c3863e001c9ec8e8f0b8a41e430a86190e4a0ae40588079003a01f4017807b241208440fb8e851d2e397470d8ead0386093c2278e9d0672203411d444f8e4a0b3c39d8e49089e3aa22e2c0b1003a01f4017807b143628a44c18921133a08440fb894b03d64afc72d8e871d0a1fbc181822127790c7e00393d9016202bc18f85c5145228b44c1892106c2267419580b1003a00bc10881f71d3a087474645c5863e001c9ec8e8f0c3218ec05880af005e287c511897f12420d844cc832b04223a7218fc00727b23a3c058801d005e07e418f86190c76243c4a282111d090c7e00e802f00fa07e450680b1014a286c4a5891503da084414b80459d123a12003d3d91d1e4ed44a9861910be28b44b386df016200bc10b8061015e01fc03c806f00fa01ec33196ff008a1b0424785c5287a0c7c4ce8983065a47ec8cc8e1f1cc23ac445b817d018e09a440f87912af6001a4a9c0b1005e085c057807d00f63a5c72e96ff0d82171474e943d063e0c0c4b58953065a262a42fc07f00fa195a2cbc55507d9113e03d8e5d030a01fc75183a3091e00c400e856f0b2e218442f929510720fe4227840f082a118c1f58e9e8bf31b942fc533580fa01ec190831a915b22b499a814a9d1f4f6474750798c76287a747c0b1003a00bc1088ea1043a07dc747495b864a555a1efc3df12b641e2b7dc7192d771914b5d560f80720564ab453cb80fa01fc9e553c18b5a4e428ccc32b2c1e5aa282ac6d103e53f3e14386549f6f155c6ea4ab989564d1231ec63d178928ee0e6929e888714c422149e18db64db4a4f49dd977a079c56948e980aa4f041f644f18d6613c246ec1eb03ca2cfa460c6ab056115362a6806c86030554a2140598d9e016409b8d6905fa27744608549026a1b4436983011a3623745d448c1826e04d446096fd0da21b4c3678baf1a4a23760f581f31ac52306367971b060306e46b0405980b21b3c2a1919906022ad2278c4a5095a194a180c6cf14ba1b4455d81eb11d21c7418081b12e090c06390871d0d9e5c0c1808fb705f248540dc85d50ba20e5c1a18d7086031b440f98db880b346644ee85430da21adc39086d311ba294c4608a5914ae13dc27884f50a8a3f3c5278a5f2e2e1b5c2c7859914aa278452d92d124ea0164448905510b2292c180857291bb27742a188dd2df62ae42a191990da62a7c7e78aa72a8e28eab7dc54511ba46644ee86d32e225becaa39634ae2323744ee971d09e213dc2a1971113c25582b8ec54313ba26e436781b92e370bf46fb5719905e0ffa46ed19913ba150c08186d10d6e1c8436988dd154213dc27884f50a8a2a445588fcf157a4b4444888592e2e163c2cc9275155641542b98a77027a0cac0b981b915095c5e358871d0d6a14dcb8685ccadf7150c55c86d32b163f3c54b52d3a5a64e02b7cc65d288d5106b7c96fb036e51027e7d06d26ba375477a82872df63f3ab8ac1b90ba15c4e35886b50b5e048c29d57118bb21b6437d805911220abc4358600a8831c74a2080c0ae1f41b49ae8dd51dea0d241a58fceae1b10e4701570b81963dfc2338752ae13062c785570781a24992b82c5a50ba15c0e38e85a109861732a49c5b329255c062a28d1aadff01f403f8658adfb1b3c0828bc0adf71ac435a8197032614eaa20c5a128815be655c871d0ba217542d284beadef29740f68abaadeb1b3c17b8deaaac31524559519982061c84ab04ab98d621ad48cc49e9a24a1a424eec54313ba27a431d86450c8e2ae4acb89e18d621acc203862d0d6a14dc256853d034219ecb7b89e0ab2f1b3caa6cabf020a2f2a55cc6cf13db565c5ca49e98a86277436886cf13d2151c2a28aba93d3150c4ee86d10d9e27a45e38105157527a62a189dd0da218fc2a489e91522150c4ee85490c7e1b442038ab893d31b4454886b50d62150c29b853d03421acc22484d3093e2784aa686d1099e350a4f0c06302061c84ab080c093bb1b4435986b10d9e1b4c35a89e913c234944ee863f0c92348c66696f52df127a635986b10d9e1b4c35a863b0c8a191c69489e913da334420396f98a7a18b429b81a1095a19ec06096f789a61122b7ac6d10da633342038d22adbf1bcc17756db8a8214ec2a99494adaf17ac32a56cf83d6591ab57c673293b1d1ca4e96af0d255b2eaa28e210d255b0e2f586810ca9511e0f69446aa9b553431653b980424ee2b51d6a30ffd5afe33c86eb080e18b2b5dc1eb288d5ace3408e3e9e273c4c01c5125895a4492753c4591d4d) (ReplayFast.packedGroup 6 0x119425a4e1f80823d8a6c4c727198d33660c992a299030344a0b4bf980b23622531c7c51c5929866c582291b0928b617e88bc94471b3c17e8d68943f1b3c17a8df69437034480d92651b79284e37289e78ce2530a4e7c01507f126764cc90c321de086c76c49999332088c10e8e8a9333427c1148e9a8ebb3884ad2969a81e703cc86b470794c2298a1c2d5bb03e50c3e10e82231d290c36082865d2b8503ce192874f0dce487428b875d0cee1b3c079864d269a0c3c36240f3800e1d3c373921d0b72127c1bc89990e0e03cc1c289cf0eba14844ce84d701ba0bcc3a7921d0a42145c1bc830c933b19dc24f84cd13c6068c0ce899d0cb21b0417782f293c716dc40680c08ebb001c3a786e7243a16e4383849f13320de43ae8692939f1d3c3738707000e278c4e7869293c71d3c90e87070cee19c428b86cf2cb1273e071838304ee0a5a3aec0e3070659f493b85b70f4a116432b43858b7203841c2819703790c360b8855b061a1d724cec47502e103ce3a786e70e0e001c90e85b92bca0de436783250a2e1484191816502de273c4f194052cae03cc088802113ce1b1445282c9269a1954227c68d008b429c4ce844f0089279e24f86c113cd03ce36795e50dce1d3c90e89e3139e05bc0b28323000e16e42908517064a127c1bc803301e603d44f3c5eb13ce135c055968f04220bba4f3c8a1090216dc32592770d25278e029965b006a03d42f283ec939f1d3c3738707064a0bca4ddc32d2d31267685382270452087474c49838cbe096a452d6eb10cf19dc34940078e9e001c45348538e1e1c4c62540079c82001a2cbcb8f258a310a2b8c65b161d007665d865b10d1001e00e94050a86165c3a786910ce2198c34c828925f2163c1bc86cf0dce155428b85210e0e001c469965910a60de4672874f0d2219c43318ccb19c2335436e84db0b121ca445988590ae2113423d485390a6333c6698ccd0dba1ca4459886b1c462c42429c8532bce337a429c86719ca214c39440078aaa0074a0285430b2e1d3c34886710cc6163c1bc86f724162b9c4528007137627244d389b513461b741e0865b0e52425c45948a58b2e155400e920b0b5e1d3c34c86e70e0e148428b94050a861a44338867525f226641bc86cf0182485406d9659114a0bcc0f9934f0c96117cb77805702062c545738ccb19be2e3c0f295e71fbd22962ad90d7061a0bcc3aed4330eb90c36186968e8ebb1b3c3629519054e5a1200ec74f0d2219d497c869913320de400e875d033a155406080db1c82156c50f475d9c821d3c34892f90d320ee42a185970ce2198c144858f06f21d7437392b711a606842aa899d10a6339439488671995214e67286dd0dbe333c66c8bf907ea248417782a510a632044c18c4690cf22cc42583f519a91d763a78a1b0d21165e3a7869125f21a6433889cf0eba219c4f189e7114a108c20d8597034606747708e690aaa2674752861904de0aec95d87ad0f5e07ec41888d104123adc00b864f0802123c78145978e9e1a4433889cf0eba279c452841b08461a6443389e3003a19d497c899906f21b3c2aa80c1133a036c75286191c82165c2db80550ace389498d83e708b23c0a4f3c9e70e9e273c3ae8a130846106c7294a1393ce1d3c4e7875d1446107472c49e78e9e273c2908866914b26643a786910cea4be434c89cf0eba219c4f1801d24fa288c20e8e8306f21b3c4528ee723ca0a5406d96290aaa38ac15c859700aa014c7128e4307ce118c50948a58e9e1a4433889cf0eba288c20e89e30d32219c97c88a505763aac4f38ed8914b1d3c4e7875d1446107476c874f0d321a4433889cf0eba219c4cc867525f2278c00e927d14461074741817f01aa122403086cf13ce3aac13791e91cda06742aa80c101b638ac2cb807100a64a5c721928d1149288e4cc874f0d2219d497c86990ce2273c43389e3003a49f478890991446479c8f281a1033a45bc8199069145a03b498892e4945b0ae415d96cb2221288e3a786990d2219c44e7886722b24be44f186cf01b615544f3859722220154a5449e38e9e273c3ae8f1513c6460420b8f1093c710742088ef2939f1474297921c8ebb278c4cc874f0d2219d497c869910ce3bfc83886710eba452c2aa801d0182036c77f86cf13ce441c2cb80550436432a2cbc9cf07ce0fb41d3847e803b007401893cb0b2d1d764f191931dfe41c4433874f0d2219c497c86990342068c0cb819d204e41748a589e70eba441a4f3c6cf133a1414b2c475d81a205ec8b2908d025a1d7497849e393321d3c348867525f21a644a5927d0ce20de443389e31df239e42138ee91446390406a85b711a606840ce85551dba393c732899d01da3a844f382bb090e4aec77b87a70c9e20ec9f58eb294471d3c34c86911332286c2be819d23ce036c2aa8a1f88fe5b741f34a1ba69e1164325855513eb3f941f349e78b6e234c0d0819d1dba393c8f48e6493c710cc83885550e9e1a4497c86990ce2267488089e311d243224f1c6cf1c4a01544e7c9cf03e238924e7d6831c4926769aa8e25133a085c010803707d9267636786e90e0e08444f18021279d266672080b886f31d3c76093b50ce65abca6686910b1e16e41bc494ba796252a4c5c4dd260d260e40f92ea929701f4b4d894a92ff01e403d965092d715744dc48e591ca15244f349678ede)))) (q (q (ReplayFast.packedGroup 6 0x2ec10781cd0672385205acf391c2a02ec114822b1e423ca47938e4b05a60b3478d80b50f274c2c78f466d833e5a4219ccea51e4107663d7883107fd01a679c81d91e3e064c8ce80691e51076609c8f291e6a01a633180bb04463c8c0348f1b05a6083c10a81d90a4a0cd2034c12d1e3e017403481951e5609cc0cb8f370e4e12640c88f1d00e605ec05d93410f32204443e866d0c2208549b382b906723c921fdc0111e4a10043089366816b38540668f2b02f602ec05a80af1af61e4c79d8eb704523c8479481cd1c964d5476e82d505920ae430886231e5e1b142118eb31e6e067478e9139264a4d643d791f51e5a20c43bf83a900da13b4004889d07f63ccc247914e9d6f3adc70a4ee1845638523c9ce150f263ade1158f268f27385406687931e3a067479b84991d6e3cac0bd80bb016a02bc02d8d7b04523c8479481cd1c963acc9aa82b905aa0b2479786250d8a03fc1d48f2d260a4d64b5e87789dbb02ec314931e9d6703340bd8423092a20ac2e5827304ca3ccc79d8a618d1a3c9a3c9ceb71c2a298479784970f2608a40e68f2094c3069c089813d034a35ec53080ed1d6e38543c9848d09263ccc7988eb3075a05ec05d80b5129638546bd8e4b05724d64796805523ae3dc4923862511011e4e076807302f602ec3c94eb79c2a09b413982671e4a3cac7938eb71d653b5e15c820e9d6f499c1a791aa9d6708a47904eb184ca09cc7938f3b01c612849954ab984523c8479482d324cd1f3606f934488a3121c1d084508f970a1455c42098316017415d800f252e4a243e580130411003e006800f0f993aa612f827704f23c8c79581c5057608243d592ba9d4b08a479c4a1b81c63ccc244848b14363cba751d26f26053a8609681251e353a7e1ff84231e713a7624591e09d1b3854741c22b1e7139e603a826b252d39ce79482d31e450ea61d4910e9c773ca41698f1a9c6b186479c4dfb9e4e089c79c4df187123ca26f5cf310c9e3c926ebc0d7097136be20e8e149b4b0b4c7944d99892e0ffa6cac22304523c8c7258f209b230b347944d8384423ce26c0c94b1e7135ce2f59632943714c479b4535864605e2201d2bb25fe45a21c5d57b1432553a16cd5872b1656342a58a9e835306a431484ab1f2210341d88658835306a40cd81a3033e0654057862900ca100c50d82e1068a0b341ac834f0a6a0b6435f851909ca13a432c91df098e0e2c01c81cd1ae612ac6c081110cc23eac71a8fc91f9600fc74b4d81820605c4a47844a9ae7019401c81cd059a5b64893915d044e430216cc1a91436068c7468629087610f4170819f080614d416c4c7b8cba196c59442d983520b3416c82e10572066c0cf819502f63a0c36287212b7e039c6f88d691b2637dc6f58dab01a204b49ac453589ba5b6a0ebc5491a3506a63148e791f2256c40d4871d0eae075c091852d0a6a495476b41d785fa075a63ad0371961309e64a832b18ad2fae5f58c750652309a638cc2319660ca46384b0d961a2fa41998c34961b0cb41958bd895132fac196832b17b529f629185190d8929b65368add15d60ccc5864a6d98f62ba41948afc94c314a42979254849309243834a1b8c525512124ca7d1511075e3148285042a22f40eb929e835339e412481a88e0f1c1c536495fa0fe39cc0988ff88717008494f41a9850a18a473c864b071606a248bd673122d203e8dd8c2287174c7c30542498c523e4414293d70aa613748ef85af1d1a08520d4ce790c520a143258f91075a02bc032929f042a00840d4843d098e477cb8996ee847716bcb5041a9871601940578e79075a18a4142821502464a7c0108e8f057207340198f912b62103c0bd823b03520924b2c8dd71b22147421d869905fa0444985836712bd092635a85190a52473c4079277034a1c8c0b38e3a835308ec03280af1cf20eb43148285042a048c94f80211d1e0ae40e680331f2256c4207817b0492147421d85190d32596417e811126160d9c4af8d811b1a357c09981a892bf257c08f80e914c1257e3d7928d23ea211c3e1877f12be286c51fc0cd2551286e6d78d830252286a4afcd611ae63b8c6bb4249871601940578e79075a18a4142821502464a7c0108e8f09563e441248e8d2176473c93b9388901f4c2c07c8e3a849318a4142821502460ae494f81cd02f602a40ce85292cb237ec6e18da51b3209ac12483032576378c40792b284770e2c03280af1cf20eb43148285042a048c94f80211d1e0ae40df895f033a147429496591bae37ec6d28d99275208ea4afc065015e39e41d68629050a0854091929f00423a3c7c895b112be36540d2495f83220e2c03280af1cf20eb43148285042a048c94f80211d1e3e442e995b105fa28fc9e18b2d16862cfcb7d9174871701940578e79075a18a4142821502464a7c0108e8f09563e44ad8854312be3a3435a90bb07164e2274cc03d1d2f122c6404d95835e0bf24afc065015e39e41d68629050a0854091929f00423a3c0e685291d2e59620d4c1a912be01046ca4e9780b200cc010811114c329846ae4e95a9d22d0a747d24711793a360918e898dea14ea743c7492d613a167428fe308d23cca742c46b08ca3cc2741c1d9253d39e694f81d90cb1399601b81d90c160fba730c39f21f52fe65fc8df29cbb19c43484e5b80aa0fba729c71d0d21393e36791fc9c93) (q (ReplayFast.packedGroup 6 0x47e05a8f23022e3cbc3de8f1b0296047c1098f3b0c36082479582792009047e05f80b51e46003c79b81171e5e1ef478d80e701223b9c0ec8f331e4e3bcc13d8275023e3cec79287ad0c363bda109c0b51e461ef478d814b01ce0a1c1408f2b1e4a062c15d9336816b385410986110f7a3c6c02e80b504ee3c9c0ec814b04fa3c9403a82831e56062c94b9295022e3a7c7974213816a09dc79381d90f7a3c6c1418f2b031609f47928075207902d610981171e5e1ef478d80e70066385420e8ba70c220ffc41691f5041e0ae4a3e80b48427003c79b80110f7a3c6c013802d1e661ea478f817f1c2a04b40078f3703fe3c7408b8f2f0f7a3c6c0a580e7223e20ac03b84171e623cb42be91d28023009c016806901863b9c060849f1e65003e019800f1e46084c1418ed7001e3c8c10982830f7a3c6c0c681171e5e07fc78e80ff01fa052c07380331af638dc3d7883107f64a2403a807700223c9479884010c22085c32882e10d890fee01987aa8427003c791803304260fec0ec8f2704ee1eae3dc861104210fee79583fb022e3cbc07387bd1e36084c71b87af10624a340078f23031a07fc78e80fd00ba052c01992891cf20044792840104fa184445e821687f7045c79780e70f7a3c6c1098e370f5e20c4946800f1e46063402e814b0f564a2473c83fa8f5707fc78e80ff1af6076479382772cb218443dc4213801e3c8c15c87bd022e163c0ff8f1d01fe00cc7d08212801f1ef478d800f057639fc795400f9b063c9c08b8f2f115a3cec30d87ab0f7a3c6c0c6814b01ce1ee400792889cff360c79381171e5e22b479d861b0f56163c03482b91e520ddc7e483628f571ef478d80e704ea09e47928f2b05761eac71b48ad9b063c9c3de8f1b031a07fc78e814b01ce01a413d8fe31bd64a2445682b905763c7c795837d02a20d6a456cd831e4e09ec7f187bd1e3606340a580e7223e04b470a41ff83fe22b479d87bd1e3601cc08b8f2f0296009c016806904f63f8c73f80c101be038c70a8f1f1e6604b424494b89cff22b479d87bd1e36061403981171e5e01740a58485094e12843cc8f311e6620c41d18daf07f107fe79381ff1c3b360c79148ad83fe3c8c80288ad022e3cbc0ff8f230c361ef478d82751d523c92456c1171e5e07fc791861b0f7a3c6c0738027005a01a473f8e1d01863b9c0ec87b901823ccc79382bb093e126c7958f291e6e3cc41bb93a5115938760ff8f23200a1ef478d81ff1e463adc79482bb1e56045c7978497030a052c039805d2596219473f861b00d2387275bc11720ba3cba73fc1171e5e125c0ff8f230c361ef478d818500e6052c07382b925121ee608b8f2f0f7a3c6c0738027005a01a40618ee701823ccc24f849b1e6e1ee479841ff806639fc75b81d903fe3c9a75bc13d1cfe40cc01990371d6d40ce08b8f2f0f7a00cc24b8f3b050a40cc10b4e7f9cfe3ce282ec4971d6f1ef478d8073030a039c0a592889cff04f408b8f2f0f7a009c01680691cfe0a1482e848509123adc060505d8f7a045c09e8e7f050a3f8c78d818500e601740a5934123ea417495d4e7f9cfe53dc31686bf0201045e7748e15022e0ae401992d71d053bce3de8f1b004e00b40348ef2a0e33c9c13b88109de74f7c0718f2b26560aec7914373825a3c7a08bc7bd1e36052c0738117090a12a4251849d1e6e3cc4799818d00ee3b9c94441179c2a3acc7918e83006601a408b827720e1045e3de8f1b00ba052c0738035022e09ec13b827904ea3cec7918f2b1e4a062c03a92f5252e3b9c7998ef3087a3ce430b88d103f61eb470a919d06e53bce206861128fa1eae3d588d0822f1ef478d814b01ce009c01680690182227c06180df1e66385478f812d02fe045c94591f500061dfc779507189263cec3148210a0bb00cc76b503d8296039c0199289206f0ae410950338552426a3dec7bd1d1a3c9c13b8ee8a04f087c79147bd8f7a3ba280dc2231c2940166c18f269ff33a347934fe3804e00b403480c31dce03042508f328f7b36943de462b8c4a18ac3624eb79e66038c75b4ba7806608420a5c14b174e02d41548d7b04e609ac79d8f250c9a22025d3c14b04be1ef6019820e8c471ee478d44e98c462e9a0a5cf2304d23c941378f2b1fc60c5401a802d004e007cab182711e7600cc6bd864d02963cdc27490f90a6604020a5cf2304d23c941388f3b0c9e3cc41378f2b1fc60c5478e82ff01420274073856f029646543de4fe39e4609bc79582691e4a00cc9064fcb8e7a1ae43294fc9a99a0bea751ce1508623a347938f391dce3a8c80d8f2104464d547914ea389163b9ca094e9d83063a72249c48d092e124c7998f2f1e6201fc44f4e839d063c9a0a0c18b025a05047518f639dce3bce779806c8283062c02e8ee700060024002803f022e3c843d7928d26aa20c4308889d1e5e18a479d848d04e64a5a07dc2a901f605027aac4b308c6477c2c9c5670b253c5613d92b89dff033409c806c9def07ec4684ef388663ce2774cf231d673acc70a4ee781a2385276ecf231d67088c79c4deb80ea01dc6f54ea588224f52034ce151e7201a4408c2231e4507660678e14816b364479540699c2a01a478d80bb1e520ce41698e4a80d302ec40882b91c2a02d4034812d00d63cec78f83390322065c0e6931f22723cdc94f86111e5e38dc24a81d89023) (ReplayFast.packedGroup 6 0x4d47dd87cf22a50e060758380940712448c449fd82ea012c0b946a380a24b622fec87b0d4617f24fcc64519d526be339895f8dda57ba493c65f0cb62ce2488c59f2d4122f601b8247050213ca39bc1eb0e6e0ada45dc459280122b618a857a913f572c2ff488183d60a7492d482fada63892408c6cd23a10c3e187911921a6086c78c430f861e3ab411490a88f7b2ed45688e23176d1ee6b43969b23be526a3d5c67727a51e4e1f085128e631a8c8e346d5846a0c121d4c3a90e624d721d4c7310dae1a8434e8d35075234ec5dd864503d60ac43f9886f0c0217fc36a865b0eaa3374a688cfe8e6f509c30046d5877e1e4c39b45ed8bda102431643a98f561b5c36d8c190db234fc2f186d1140a280c36a8aaf0c5a101c66e864900d65374a2f83a91db11eae36b86d92dda34fa3c9c4dd1a311cc639886d70db219c469f43a98592082c44083a88e6f0ee41df8d190aa21432398c6790db234c436c86db182a168c836835913f227f436a84ca8e0f558468e462780fe12949394623898a120a2e7c19d238112ee1528926896359ec32a44ab8eb20c9482f4493a0c6591432944859cea257a202c25508034d9415843fb87a614521bfc663141d0deeaa48ba886e747b4aa44339848a516ca0242d581da4ec2162d4b706d509f6196957a84930b441bd873106c5084e01c85f3048a083e22c865884130f342894203ab02347a0ffc32324a5076636086b905cd062e245818f106d0506143928681433f4c96e40958e0e0924196833314dd01a61928396807f03541bf401188aa1d92007cee900223c7c00780a1012a029470a806903163cac1328eb11e4e3ccc0a0803e8023025406f8ff8801f003c77480951c2a0764790821300223cbc70a848b091a3cdc79d8629041100462448497092a3ccc79d80111e6d07660e68095015638541088e83012a02ac03480e309263ccc79d84890c523cba007c00f1d663c8c0c5cd911c2a49a419c414b82fe28fa007ce151dba0764793800f1e5600fe70a92671e4200fc04a814b1e36037c78f812d01c63ccc0c580c300b656947928e790efa3d8a0ecc00f1c2a089410f81d91e42073479141d9812a02ac70a821f041e3c8a007cf2b012a029c70a800f1d663c8c0ff807500ee3c9479881d504063cb49c38f2103b2084e79980e3044a3c9a0ecc00f00ea3c940ea80771e62025405393871e4207646fd420383fe003400182b902963c6c0c58095018638547468f2701c6037c7998f1f085204b49ab806c83ff052c78d818b012a030c70a805b106e1efc0ff81d91d0507fe0a58f1b0316025470a8f33058a038c78f8f2706d228fa0ecc0951c2a037c109414b812a030c70a805b001e01a47fc80e301be3ccc78f814b104e080c0ec8ea1027207fc7948f351e460b3c2928f2b1e5e0604137841d1221080e04a8a1b1ff107667748da51ff2025470a82031e460764378827c840702547fc80df1e3e0b5479785311e6e060c0718f330916149479a8e150862173c0a580c300b60dcc1fd840717ea26bc10143fb983a0c2c101c203106d0dce04a8ff901c63ccc16a8f2f0a4a3cd42988f370c223a8a16ac14b104e02547fc80e31e66385420e84891c6a0ffa13ec14b104e02547fc80e31e6602ac70a8d7b03b21844a43852d1e5e286c98c414b812a3fe470a8d7b1d663c8c0ec86f102963cd428d925525ae3acc739414b812a38547fc8eb31e460764378877901be3c7c0718f330186029c052800f1af610c409c814b24ca3c847969267039a0b741d440959e723b8479380951e71084e0a08f1e812b0254308827c812b385404a8065102102564a58e15001e01a46bd8213044608a413e8f231e423ca4995827724ce073416a82d325061214164809507523cb421683731e5e19bc0ff879286e73cb47958f3b0952128c24e84051e6e1d1423e8e851b110b8692a82108427252c034827b0182084c13ece15044608a479193551e41084e034894b016a3ccc70a84a71e6212ac797931d10621e042568f3708663b9c13d901b1e46189c1098ab900da3c6c794930b06e5084e70a800f1af60014020803f1e5a3c8493381cd07520ae416e8622841301a42548e8304ee0764a3a41ff825a38ea0ecce2101be3c7c0718f3302833ca415c82d3059a3c6c0a08f2a829700fc77f8f1f044a037c793411f9f2212c41d88652812b07fc78d894b03b23c9c7738f3300d2052c44f8f2f084602540488209023e0ffc03286191e45082641691f5023a0ae46ca41ff819a3c7c0ec8f271dce3ccc034919d1be24a8a0a5ce1503b241c208fc06901863b9c799894b03b23c9c78a8f3b113e0304797849b022e0e8c7984117884643ea07fc18325f902d60718f148023385405a801114c102d66c080691ff209ec987401180ca409a007c0691af600b40138035022e3cbc0ff8f1d01fa03fc0078485092e125424784891e763cdc7988f330afa118432586c50e6e156c25d828504f64014791400f83fe3c743de8f1b0296039c013802d00d2003c79b811f04123cec6f584ad0182004479982c526923c7c7938e15025a22ea008c2091e7602d4791800f1e6e009c01680111e3e44948024011823e003c79b8011022e3cbc3de8f1b0b963852104c11f001e3cdc01381ff1e3a082479393491e6602d4791814b022e3cbc30d8daf105e3c1a104c0b51c39))) (q (ReplayFast.packedGroup 6 0x91418e52a980a656b2951d2a31a9e191c67652a38c8218ec67450718ca61964140934c914712f426689e28d4f41c415986a70d5a228a950c7191fbd17a62f481cd0c154a7e3768fd90e92257c34886930e7a0d549874d919b2243444af49dd91ba2772807c07b201d4a663ac85d0a4af495c5a1528b894642ea944d4dd07d93d2e03880771e9515e62bc84a52d694a1e37a853d29aa1b0c7894087890e119c25992df010d4a0e8dc85129e2720cc789527f860630e21e2c4f700920f1293dc4ed09d600e28c5c043231549de24684b8a4e717540cb85cc9deb1d2c77a526f8e1e1c4c63b52698e3e51ca73bc07d1ced49960399374a4b7504437c51e386420c5a8dfd1bb237e47ea865d0cb23c5495e2a28b149bdf1c3c6f7525583da506291fc1e72bb14816272853aa3fb1c3c79051ed88ba47b28f9c5830d7e1952740d2471d0147be35f8652a3db166c2c247418e7e44943a051e980ea098494b4f998e923e6244fc65d051e079c44f462f8d7a1b0431751e7a3ce342432f8b48a3cf197432d8b26a3c307aca22863b2a85471e253948c838318e42ec81c0a33b11643b251958ce65332400c32910024002860d0c11121462633894d0a2eb0f54a02516f9376312a8b4c6d9176d453e92380390be63c3289cc6d90c7e1bea899c32b220144be3198ccea05b0ca414f91bb205a4eac44d81270306402c40f928d06d61f0c88cc0d30355443e942900a96331c7c40d88b306da2c64a5e510786520a7c15987ed0fee1fbc3fc889b10364b3a881c5a10ba144061b692db25a1437e11a96d6a1a708d4b4d50cd8c8a192463f50cbad565352791cf230f853a3e05892471d1d4326039856f0922028a791d28d27193a3e37a927b1d1d3bd63a08dd51e463bd258cc1a716314306425942ca16f52aca1650b18aa242c484950b5864e0ba2800c329060d3ea67d4890720013c7678e9028a0f7069c2e250158b323cea7e1cfc320f6049c80a426b84de09ac86a49d993b252f2859c6dd02ed31c619588ae961b2c3463850b184c6166494c50af8ce64f02855c33311053fe60be8ff89e53196c7944f2381c23c8a5eec17d17b928fe0208a3e93171b4c4c550a9864a554a853c6452d9d42960cb941c8c6718cc92c50a1843e4b1a813c43d204d11462328450a13b1d64b8a4ea589123a926fcc7491bf117b637885eca13717ac86f42418bde09020e9c1d32ad9426606295aea12f1bc4a92412b8256404282dc55320b5423637694929e8b01c47a2508789ba5a920adc19902b51abe36586ae839310440e4507f81d24de247ec32311f916ae27285aa8e131d3c3845079895a4a82838c6cb26c50fa638f83e8a0bf5644afe4e6f8cba39ba82ec65d220518ce31995f286930d24ad9503d8e92568281bc5b129e940ce1539536a04f12747594f8b9f163c2a80dc439276d40167c885190c5658ca801c051247d3fe606381aa9fe3092c9744fe386465b8a1e8c051007245b40fc83d129653f2602783a708ee0faa7d0c19b22a13e7e21e91df04c64eda730c4151cc11e5e0c787270f2d3d8e087810d0ebd3cee3aa94d89e730a0c10a4f37874a49fa79ad0a10dfd0eae2aa83ab24ad0afe37082be9e6708449aa96749c1b18dc32e8e0c9c97256c00c46e58dca44bca5094dd050a392a798c7e904b93cbe711950125d9077e10581de9e5b157c28749d38eb20c944e984aa9e57136c7cf857302065772794c58d29f93c9e20386f109ba14da792c6c720053c8e25081409e431b2431c85d90cb647bc0e04f1f8eaa173278ed2db2d513c6e3aa94e09e3315147f84f158b52169c90a873b0cfa06ec1c84f07aa424e8a77bc59d29993bce1f383ed009e11fa46bc11b07724e0444888d7111d3ba6378853c9dcf4c4c0924ee18b56117411d80c09dbb1b243658ccc9daf1b3c37390bb0d893ade2f2938b003127a64f486988fb301d43ec4eb38b8e44ca758c5cd2b061742756c0df03793aa629e80ef2c613a8e7208b149d4309140ef4e9f80a6142c90281109d1b123484342e185d20bac14182e09d0b41bc804812d1d353a0e86a830321c139fe1418216875713743ff850d00a60fac01a83ab074a14dc29e81a1024a0e347864e758d8e4b52739c7d1045d1b565128655064e1b5271fc5ad09ca41123c6c04707861e340424e3b8cba07b443587ef118217fa71ac5d70d3a50e432a4e15841e1afc4504df1a82240a26f5d2150eae01a21b0c7db0cb10396256828703461cec6f8807b06c238546f592151c6a35c40724e35895a0a1c39d81a31be20d8419281791c2a38d403d9601242a1b4c07892b702aa0d94166916d008938de1e08d949c6b3f4c1b04e1d821e142caad4e1586c20c940bc94df1fa5234e3ac91cc86c30a1c39d81a306c20c8c6f8815511a605e470a94df10b5385614381a30e7637c41b0815511a612b41918179062a054403d87551ae21c8c0ff86b32cb61964912848308c1172e24485ca9bf705fc0d54df182ea5944a5d4deb8e76068c14384ad23ca454403d965127cd04d609a8fba9b5f04d48a94bdd82662f726d2c6c105520a9cad44d95853a43326c8d0d11d0e19f26c4c6370db2496a6c1c053244a0fb26c0cb91171235ee1e08b8a9a631d64a384cff8bca2e9eb63860a957319cc71f4a6f86520ccc6424a618936118251fc42b14371e749578efe8f9f) (q (ReplayFast.packedGroup 6 0x282a462c01b0dde23141ac84ca925f006ca04859d09ca1bb448884ca8057271401548cd8ce6167446689b325c21aec3778a0b20ca55fa34fd37b0d3e54ca19bc44d066d0f8e2d693e486ff3ca47f043498a920f8a015c34927fa00ac61f8ccd0036269cb108ccf1716221c588402b869200ac76e89a312de356466a8589125e0dfc58a492f803601944978acb2c42197456f8b929ab31b8c63f8b171722232c623c3271bf125be00d806512de31146208aed2c42162432e8c4715bf21ec4dac86d1c45268e2ac801b09921b8c89b940d0e12569c7c683571bf1221ea2285f7a84e388a1a4c02b13460d244da8cca8693268c0158349003617dc84687491362364426682950d3117de00d8543281a5c3a1a4c02b134626d466a802b13463b746ac834919d22c6c5ca837f83da19742c4837e8693136c03283491b1219745658ab915be221c2fb93089bab18cc6704d898b1226d4032887b1126503c5c7933119c25acc5fa49b5a81a26921a4c01b0e920c9439186b1241e26d43398a0b1bf21cf4329834906961294060911b242135666228c4915da1974b5d8b64934b006c3a483250e461ac42649137037239442d492151bd61cec2e449a3934630fc6668cd116222e2c4d3829d03da362489749a3985233544d18c2900ca16244d2957924ae337c32e9254934b35642c489a50cba2c6c5659599146d26962c48065134a2e5492a8b1a934b16244d28b8e9ab331fc58b8b91135e330e19388ca8c6b17ac31a4c298ce64d724e4c58f1ec9268e6228c4118921624576865d13465b044e449a3988a00ac576865d1882162426489a313933ad45b249a38a8637521bfc065283108fe13f81dd047e58ea015c37900550566a00837f141500ae76e802b197632f461e81590cf21bac2f5968723be18d20acc065198a330426d8cc302b22fc44d187490edb19cc7cc876d0d21056636c85d9053e0562188c5eb2d0e52bc8ef831108c120fe00d93b5211a364414a8f98862300dca82402b805619cc9ae8cd480571a1c32d858b06223b74032883f19a21c6c40489c9199e3aecb4392592d36163c2268327046a00ac356830493930194969483f8d0e0f04339865b0b161d2476e80650d2212bc429844d107d214e00d86730e921a447cc93b51f96194c9ef86b91bf11a1e33986868edb006c377948927be1cf2343d35d19bd0c466228c49187e0f0432d8c41187e19cc1888c2887c73ca48984311a6ba5b0211fc6bb2d6a15e434341598eda223c9c04089a30a45f42b7905880cb1c3c388806510a633740aa801b0e1e214c0328d590e2233744e480891fee179426f8ef50b0e117cab1823f00361c3c388885319ba01944e48d5901123fdc26f858708be179477a82451f1e23f2044c01b0bca116432c8245011249ec1f194048113006c22c85e50cb20914450808902b20c441f183cf2c1d3fde429870f0e223374272870f10a601943888cdd02aa1c3c4298d590bca1c4466e8fe50b0d356638788530e2233744e480651ab2137c7fb8159079a0f841094ff78e1e214c032871119ba055438788530e2233746ac84df0b0e54ac2a1870f10a6356467587170e2a2c745cb8eb50aaa33c27c7c7630346137c2c386d329b6090c189865128d20d8a6acc8530e1e1c4466e84e50e1e214c3888cdd1ab21164b17806482b3006c4508157208a1164b44920b099a228c3d582430cad022600d88a102b2411422c831506c2195c8f284cd011211fa77bc651063935661f388530e1e334c6758cc707823564032962519c93bd61f2947b0a253b16779920a9cab12b49a849c58e9242ba4dfccd12c0e33a24d9c59d0d7e1ae42c0864b119926a6191907c8427006c1f588a102b2084a4d2ceb5162925b636287db80361f6a429c8532b220192466c59d2219214e00d87110ce626ac94f806486ff17c4a8540b9846a0dfa032c71316ca1c4c0328c42816f566453840658e26019462487111882214c3a5871714e256648588c3e80cb006c38887131882214c2ce896f0dc63bdc2ac8ef480c70c8c576402b8e22472a014c3cd0a19009e3aa946a803702e403285590056006c96f91148037006c03280b90e1a1844ad8896c8037233400d802900ca009c76281110172156403180b71fee06e472a496d805600a403282f1294924ae1cf83c28dfb1d5c34c43478cb646da033c759064a4a6a032d2df137e02e496f806700ca00a4013801b05f204440dc92d680cf02e401486d300ca4b7c17c93a725aa4b3496d4065919a00ac96f86f525fa25b403280291256019c3a686d3239a00a2033c02b25be271485380191365019601589a50a921bd497e896d00ca019c83689c512561b5c053c1052041019e2a4802b00520c9c1a389c50dae22bc2c792f513521bf449540658dea00a4033806500c615948c7853d1f1e1b0c05348cda5be233297ec02900ca018c152833b05dd4b7e96f80b8a5eb019c03193fe9d9743847658223227d4b7e267855725bd3ee609681271ab902de0328ff71f71029e1a382ee805300a400d8065014e02dc14b81f100894bc619194c8a5d3159c0a2439986520e648da52e583c238928dbc711236d4b7e03384489e57162479552db919a018c2a88484a5b3142cb2d52d780c6198446652d580ca3af2967c755099e1a5a963c5d92b454ae6a5f86bf20894ace361927b255f) (ReplayFast.packedGroup 6 0x40a4448884b107a1b6c19b80a729c628da19bcd8117120fd432d858d171a0cdc23647778de21ee22e2cc4515da1914aa38b648b2f1b6c00e8c4b19d6334c0dc87570c8a165c2a185d509922e5c66381eb0cb638da2cbc645172e07ac92d423f803a2ff45fb915117a102de00e823f14ca02dc58c8c850eee31f42cb85430ffe040c5478b8f272604bc2e24597853e46ec78e8c3d2756224409387ef0b2d1dde5328c85053e007411f80b716321b6c3aa89d909ba424c2a887e116ee040c3bb8eb093b31d5414f8b550a86137484987e102063ac42c79219038627640978a4e96ab1d544fd8f1d0b1e2d52642c01d047e299405b8b19188630ac36d8755190a150c26e90930fc22d940818eb105361dde159858f0eee1fb2642c755115e163c9188b55834e3e9258cc01d190a33946259093172e040c88340b794ca2d5405b8b19230b337c8538b8e963302dc00e835d047e29945aa86db17c22c6463c8b77014e29fa58cc29f16322e2c5468b1103da538c8bed28f025e1fc261ec29f237627ec8df8f1d2756224444d84991006207cb4f877325d609848be4b1985ee37a442d8c3d0a861524b1a8b19149e1fbca514c3d853e46ec4fd91bf1e3a4eac44884990306200c4258773205a03b4a1694d297c31b6c6668b91014e2a4205bc01d047e29945aa8c3f188630ac5b28be10e3202da5f0cbe10a9229c25f0c6db00ca48c44579533034e163c2c68f1b18792d5600e8c4b19a61b6c5cb8a97014f15240534a65803a2fd45fe8bd114ca2f843aa8b5509ba424c2a881030a1a3ac42c789d894cb1b5c5328b5494df163c78d4a6597e629bc0538a64a2fb034c958516fab4a58ca034c759037201a28a8d0a716a929be5f9854914c9274e0dc940313a64272342c6830d0a030211fc23f17c208fc5378c2a93771a0ca4884a30ec908fe8b7832913762ff200ec23f003a1d24ae941598e9219cc0ac8df8a29f0a54913503183ce4af2545c74911b526c63d489e891b71b4c8e648d78cba2c6a39cc5d90db21b1c46b46878c7e339a20fc6730d2108fe4d8841f003a1a1c6718b150e321b4c5c7823f288d107e4d890310e72007420f8cdf09ba453c46d8a8a883f107c03291510e3621a43fb889123762c6ca518b94a2a301948cf8ce88e731ce4818ccdf0cba2c5239cc01d083e0194818854319be1ffc26e81030e3621a43fb8891229e4e0439c8596a29f019458d95d1172940c600e8cdf0da6019426e8b152ba22e547d9823f92961bb43a48673135e1c8c7cc873d1ab240c20acc23f02b142fe080879300711d1637586810e893b060f281e71721364662485a91119333e1dc851497270ee4a734ae797a22bb4a718b648b5316a45ca4adf833e15024d8c6210039251695e8b928b5307b458d459d833655aa015c74d0b52167485f867c803b00ac1a0801c8b3b0a543a6859c86830d0499a8945134f0a543a1494586824cd43a690a90e8742346c8459d997a19f43a144cb8376175200ec01d0a863b042ce8ccd19a22e2cb5d859d199a1974588401d8b3a332c00e86cf2c4a00aa00ecedd0b3a3334668802b136222442658adf00ca2b9c00e44cb805616746668cd11362224c4d38edd128a269c65d8571236e132c66449b1a376503c5f9961f199d16761bc859d1361006e00d92b2a26f006c9414e77803639da807c01b201d44c600d92869147006c4514f1380363c4a897c01b229d400e00d90028e83006c3a04e8180363a02747c01b1d1d3d8e00d8f629dc3006c7704fa180363e824e9c01b13a53c5600d8f1493d3006c4f443d180360f421b0c01b06c1387600d8e1c8673006c19c4da580363692313c01b0c4d449600d94768ebf006c3af4deb803637aa3d5c01b0f55364600d8d90a237006c948511580364e1a05ac01b0169050600d8140a21b006cb4e4ff580363fd24f1c01b13c543e600d9440a1a3006c87c50b180365272857c01b296532de00d8cb6a0fb006cab9506d80364342832c01b246519f600d867ca0b3006c89248fd803623f22d5c01b0b5526de00d89b69ee3006c7b8503780365bba19ec01b0679408600d96689fef006c9234fe1803658027e5c01b2ac53e3e00d95689f1b006ca2d4f65803651923d2c01b0f493bee00d927c9deb006c8a84eb58036469a706c01b1df5375600d8f8c9ae3006c6b847a980361ea26c4c01b23c9356600d93de997f006c9a44cbd80364852060c01b018112fe00d84be8073006c01c4b13803646e24d8cce319be00ac56f89b115ce32fcaf3865b26722a2c39c4adf80361bb47ec908d0e920c8ca4286b70d6655dcb0480c1099a022c928847f074e0fb46fc8a0b062a4aa2549c65f162d2a2e03294cb1ba91ce65fa961f19c116762ce802b0dc61d242d1855926661c222cec02b15be0c8c9f489450996586c2ce8a9515164d1c549459d93662b7c2ce8b9519b6041426d8738928b006c191885b0d6e1ac435996091fb244dc6fc8a0b01820c5490947399dba019466289bf128916762a48cbd0b122e341d4810525c607b458944cb80361d242ce8739206e132a65ec54900ca56645c986d91c1a2b2a56fcce915be2a44acc8b9095bf16244978cd689cf17c427349b38b12163465e49a3853a0e2c58b48bb8ce6116445d94bf03ba1ae413f8df88ae319742b8496f8ce61d24970873d0d761ae4377858320ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340e3aa9326990f1b6c14d81050a9250ba642d4251336049c9184c7d8b163322550c54b0a8a2a8261fc58918252fd63f795488a0b1b44303850497c32cb42c48b368cff3e34a2f40e5898203921abc3570cfe57b25e8cd030b1a34725b2c1050a924b8a2cfc59f0ba52d56643865f1601279e5b6832b16fd12c69b384b081cb2d5407289e722ea252c6d286f50da21794a0286c507ba5b7497d90bb094e19525aace2501c92c66108967b2a79141628286c495cf1b0457343cf879e1822573d5bb0c1529be37b801894cb09dcb2c49f9899a12f406049e78dee006407249bba052226c40f889110060cac6f8966525d5264e82c85cc8edb040c1a84707834e29ba260c74912961db21a8ca6525e107661e4902081cb07643178707099e039426081b1036e0d44b1244c1ac2e18ba1a8c94b0f56394a198c351029f1bbc6fc40e5829e076407286630e0e0cc4316862f0707133c7db43318c5e133c3aa86d70c8a18fc6578c6d06564664adb81a70a8617520a7c1d90c5e009c38340e583b218bc072833b0642510c506875712960cc41408383029e264a1c1c75709421a34269900f072d0cc63ab869103b218bc072833b288628344a584c109a6090c0a6900f1bd5053e0ec80e5067628349b382a52886066499040e586621c1c0ec862f099e252c0a78e51064a06e4072885b1b12036c17243318e0e076431784cf1296053c19893e51e2a00ac1c193b28663198c31784cf0eae18b4728921b0b1e0cc2316c6450c591c1e0ec86450e0d264e34c86751979228e65e90a88a8313742a048498b1a346a316c63f1aa1053e3ab86910eae07644a5862f0982053c31647078c7e350a0a7c62f09a6130426380bb029e1c1c35f86b31091053e0d78325029e27f404796508477139411d48498d7217c49a684610cad1c1e329865508c200dc12346878c7e1c1a317c6450c921a1a0eec1dd0cad07660ec86f30c52510c0a6862e8f1f1d5c0ff462f8eae252c4dd86710c5b32f434946298de65a6c75789e689d3137427446258aa63c9a2f6c35906ae0cd2274c5530a21130e1e4910c866f0f6c22543358982134c06043318a8638e2197c34d069e0302172c71d0d3107660ec82dd8ce2101c19742c59ab21a42105c6bf1ec6143a0fbc4c30181076610584dd0da60cdc37982c50cc619e44fc8e390b1e0764314854105ba13a20ecc20b058a198c19b867913f21bdc17e95b7064e1374379894b212e0b9c17281d903ee149463e42c592962d5410585ed0dee252c17e82c5041a0cc4a7b8ff705ba102c19a851d10910cd626e95071ff6043c93485132552013c0bc9027201e037c34a43318dee0bf410583370de60cc42c78849115e148485a433184160b1426e86d30de60cc419786d30c4a29f2198c62b0a6d0b16379862f190a0bac0908c3e84170b142c783370416198c33c8e3913f10cbe2f5833485d31afc294862c8417264c105820d0bda0b142c78d71066e433437986f71296159417e8bf522be18cc4fc86d7115e31c41938331065e1e3c17482a517c22d945e88ae716311e3e4a58121024614c401c9149092e0184231808d11463ddc8ab80710196106c3c74993858a0cdc379894b298218bc4c98b558c6627e632489f8858b19c4162468f8b123172162cd710dee159475d8d71066e433437b82fd16aa40a48ad889b103e53ac162868f224e08ac76a4d8189923bccb444d718ce247245fa4cc78d7e18942a04c858de653043178c4b8a4a0baa5fac6450c922a446608ccd17ea2e42424c5ed09ba252c17e884918963ba43128c7d8da65a8c8864c4b841617b426e894b0242309eb518038909353043178848866f0cdc6134c3f89ba252cb1996a30ebd309e324864519bd0cde338833689ab1d544a58c26866f1d544a58c3f041a0cdc2d28d710d210cde61f820d0eaa150c379894b1e761a4426a84c30182048c19b87b8987f1bcc4f34c3d8a9215145274c2789922fee79d89e9047d2fd62c6959897c3309c3218c3e97a329c43218a7687d7421c2a883eb0fc1264e2c7853113252d965b2864316dd2d566a3864319c9235e26f88d696332ac40538c6489970f2401c44bf897e132c0604ae7820a48b4971942f112217ec3568fa294cb3b7c4c64a2b8e26480a50cc121226127ee95f8a1925d527961a892f093b3082c51549c1821a00e246bc6d31e0d16a6387925c868b0d14060410b824e042a2cbd52721250bde05b8ce305ee007408ac2f902290bde05b8ce3016e2e5400e8cf1190631245fd829f19d20ccc17b8a950b5245f217bc0b7003a33c46748bfb18920ccc1ae88d70b2e0bdc2e2c5512279165e05b8cd1172a00746788c8318920d745fd829f066633a44de89c10b2e163466284c905ee44ec58d85a91b2246ccae687f102fa0a347464597972a0194acd8a9488db15443f043378b32481211fc7550992175208ac3250372019c25589e50346066c7288f1b2ca227f486240b7816e50ec08a823f066e11b4b608cdf214e55e2236c115047e0cdc8c28ae718890cde00e8ceb2cbe2e5c0f59308847f2fd408ac0b7064a405c05b943d047e165c2e281b90eae04542a1909d0baa16842d284d51bd632f46c48692822b2f84199829f03721b1c4fd90292b6e4ebc2c78891112612640c68e511e36200c2578337151a32ec5c581150cb625e48db94d2866f) (ReplayFast.packedGroup 6 0x389454c8f251e0e0c0476f9695173e16345d54a998e322a4c32f8b9f2b322a6248fd43b123d0e1e1c392d4923f2b5407292d11122212c981891f167d4c0e5928b2f0b1a2c5c1dd8545277e2902343c68722df17ac8b750978932425a09dc13b10e54bfe3ac88da9af7133c72e483590d638ec3028d7b106a2e626bdd6051af53ce6b5d8f25159e16345664687a8761a1a710cae527322bda343ce251c423ce43168687205222443f786450c7e2d1c5e2954918413ce637b8757239a0be46fb4f2b9e723af2710c6f705f2019c710899c9a572164425886b24ea34ac79587bd1a764ac671d8b3c9c8f371c6e8821b1af1247e26792b091f7133c72348f5923e23d419588faa5fb3e6c26f910c85c3048417040878196021a97ac5e50cb2471c50750f98d7e43e42894ab78a962ada7e0c1051f81145e2e985170ba9077e15381de8a5b14b4b6f52e3864a420a96fc6d128d14b6e368903698a709144db4a7398a604145394fc1a7f23f0437c52d78ce6283a925d549249644e296ac7590b92175493981bb83761eaa969c327278d4ad60ce80c0a1a31bc486852b383ca2782958c55721492a9e5538cd30a922a5a951c54507e94a7e9d687aca52319c40134f8b831a3e2a695cd2b2522349a94dc6710bd61c7c7ad88a528de3972831ca0f20c6091c05f948ca523388c59a48138be219cc4099400a50f3e44a4a8656a507095cafb957a8e8b5b0cb1d8744944f0134513527d8a9229d293dc1e72375494622c88a10b0a1afc39994bea137494484d5277811612024dfccf7137d354e364938498eb31d46a9428385063c528a4c4a70e7939fe38887131861085e10b8e7f229148ce429922724661ae4505526987b6382a931c6550cae17c4230525b94f60ca4535500d8bae403290ac7ab0ca931ee63d9214917b1f6c45e803890271d24a858461102602f42b652578d3a46ea92ac5d90c39494675796c2a48f400490c91b4a4671d243398f990d225b8c01b8a6082b31d2433986ed138a0562913c7490ce605660ac873ca437163462a509781da425a770c65b0cba2c8a738c4591ce23b8290cc235027a385290acd0b0cbe2d2a909c70f0e22350267dc92719f5484632d865d15fd482e2c792058cc64ae24c0d6cd1302067c18c51e5862e0d8c18b819b06393e4e7c8939f0ca5241e7c989071c85472e7c891b919eb00dc67a4c2dadc63d6a5e9cbd306660cb46164bd397a60cac5f150f382aa13ac22f85869a4b02fc95a46158c2e18548794d098be222f645e85aa99eb17c48d34b1f99be5c046a24a9399ea196c32e8b1e8ae315c45498cc099ef33dc6848d2499eb2cbc32f8cf49a130eec1df8d0899ef0ef41df8cf6a3771b2499751b9881a52547c880bf03b9469eb428652a33f1c443898c60a31f5bfc78945ab88ae196222dc549156d08ee11d845b0b55462eab8922c9f5314b41754f098ade3c227c9cfa9026604b47c951858bd6262a72cd6351666151c5224907920e39628b7c67122de5a6a22dc45b018145f68be8e9a8727498c9aa8392826343ac0989008a29b461430b861922994616872861521e1450e8ac914308d63dea8bed0e5083a43a28afc6550cae01fc3ed43ed80a60fb2127d09f1ec2093c86a4df19be23b648ac841d2295456eb5682ea918b1f4411945a38b46231240bc8170df5455e528858b14a92fee262875517f5442e6ea89fc8ebf442c3af910ca2a300745cb4a83950615246494c018e2621ea352cc010d494526142873e8bfb1bec448889310d617f2280c6a90a0113d627a8d1aa28f346c2c48d2e92a73e6c4a9513b8b1a2c8a898c0d100d9449e0f5949ea20f155c8ae50f9821e04347fa495f842a5514141895ea19b07ac0f38ac893cf279c5e144fb8cbe16341dd84faa16b03540854e1f818a387a663c6b9198d0ba637882e8816f1bdc05b462f8c5e4a8a854c0cb2315035e06b92769fe303147f847318d361cc22cac48b0b2939960e68e648b9703342e550a58eb2486a7a5c0e1214933ae00e8cea879f179c1e74e1d80e63d2a104c4e10411141e2838e1c8bfb1b242fe43b3806a0eca1d5c6e7075522063228880a12f0624a694ee189ca3b82799c2771e650ce603e83388e631c543984381826e0e0201fc183007d16560c185949ccb0084732507d8aae43e2836c713283132ee32e95d698fb559c83e49b3a0be26cc63e8cba954f15142a58aa680af023402b4355ac06302a1a9c35506a63ad2512ca250b6641b27dbc55d0fc13e96729959f1a212eb65d0858d17593e8e0aa89809eef054c131413b8fee5522089c11302753d8e55e8a69065a2a1279dcd590e793c9e1ec860e8e6b066c39a4f1d82a200e25f5c5b52721055e0ab8beb0b0a1b0c7b64beb82ae161a544ca8917d53c563a496b10cfa257a783d50919ea162c6894c3f987e303276fcc570b1a313a743c3551d0d00ae39d802a94cf299c2a48c0a9cbf133c3aa8e5f13d225aa424c8491a013b56693854915792b0669585491581075e0eb8ab09da71bc4203855309ba3aa4afd4eb1975216345ce4c0398061634605459f8366167a3cbc4990f2d19ee33d94c09d1b135452b4e538de2514271cd557003138de26e95d09be35a347698423228d274e17c855113a5364636b872a89f713ec34f4bff8fda1fe490346a59812162c5ff44fb8d4a13ea6b8c6330031)) (q (ReplayFast.packedGroup 6 0x497a433c1cf048e46ac43345b18ce61d249da88531f32107c071849b115616c450586b91e7637e22d8c7a50b6225ba455c853083e126c7cc80e30ce62984931803704ea1e94743824690271aac4098e3482af0c8c22c88ab1d4e055c35a86bf23b63f82442c6cb110949ee0f693f4a4e706e478d503b8d9a422a488c9111f45299e20386f11d5104562a18533022a150c299927314ce0f8c22d80e525a222443f786f71d2a5a54180903aa4e7150c29982b900565ae40eb45338b324a62295c52b0a6647aa297c52f0a5247aa064c0c923d148ee24384652475273e9428827092a273c47b5269851e4a0a92bc0ab27d9458e02d80611d9d1f2606291630f91015e0878056a4a34db415b5233adee2912747d0e5092a43b21eec0e506bd0f2e1ee83cb1d1e3e3287cc3d921f218222f3d3672d5a0c5a170c6d10d7e179c37a8ff705c200e2747c121200e3a3c10850078dea401a8f2ccd10b1a3312431c3d928550f463688f2709ba416c2a9886323d60f421eac3d507b23ac28dcd0f7225d14167fb8504a2f31794a5f44b1839a12c2789c6090c160154789516593f2120a8a4c7ab0d212bf6387871315f944ee0f581e7159544a60f581e715a144960f381eb1461401e1549006a20f043c954851287b7043c1ed8512a197162469e43d787ae0234a3050af821e49a2204c5eb0812115c1e683b697330efc5cc50219ff626da76fc121225d2fae3778df90bda107a1f0c02920420f84087851495d319740f691ba95bb17c48654a1fa2762cb202bc3e100ad07de07181f6930304348974685aaea324a25ec6850ca90d6637783571bf2107c1ac89f886c71d2433993731bf21cf40d189f886a7163464941d983b242ba15dc6f70bea0aec263835322de18ba1a9c02b05761bdc1a98323143e4f8417d8ed922521bdc01582fb0bea07cc11290c286a717d401582bb098e12f42668353016e190c015835d0dee17d417a81f3227e430c0f38a6c86a70d8c19183532a5d0d8e33987491f322fac8a44353935e1adc1a942bb8c8a00ac37b85f522ca1d54a0682f503e62b7419196250d6e1acc72781e9185226048f28d932b4a372c1b18de905762b121b1c3231a4a0d8c7b6912495bb1bdc01582f50bea2b7405b916f1a1246e46f84add805645946148ae9281a1d5494891070a8626e493986fb034e06dc448889b0f56207c34b828906de3b7c56e8ac8a20f459401586f705ea441a8b2c5f503e61bdc01582f513ba430a8a7c3232a6a43dc76a5149a2ce26ba87bc3cd08ae11ea864c5f30ca9107e3a4841ea05f023481750c1818e4f427f0c47f0ca619640458e769d8b1164762474588ae00e2340c6810e8a147431a40679fc20c8c45586bf00cd3f861918fe1289622aa7f0c15524a13956a7d8ba888b7116c690402b8c8a0c94a18802a9a572c4c4b648718c4e45222d3d07720050d963ab920e852b13cc32a823b848a00e208aca570a922ea2033c459297e3a9c0aa81571ca900ae2fa802b03e60c9480f806713ba36e2033c6f705f100aea0181b921820c942fa84c9047e3c6c2a1802b0dfe019c448402b8476169c015887080cf06e411f85430eb2483c78d84c9064a1bdc39181e90d6e04547b6858f280606e419286f705f2019c2558fe1052a0c9c1b294af1a5541de01b9076a07749f462a401b82aa40ec4fe801a9dab3b5447e42adad9a049415689aca18317d485c50bfadf22bc285cc1f3086d403632e927a8c37459430d90f69f831b2432e81ed23853ebe1448d029d3b491ca5f88090cc63a7279cd1fb24163b4256eca3915b93b7e4358e3b1c462e0a76ac24518f92ba636b86db15d23eba764c01d121f19cc487438789920e1c11f4ae9adf22ba25d6c673175a1d0a75ad4bf208a198cb3141bb877e4a8a0d9c1b303753a863a4937298f70aac63d4e9d916e47ea6bdd0c128c53406236900d1e19333e2f5910c902708d4b2e469b9026282a2fec6c70bfa1a7434d93dc987b034c08548c99a02197c59f459f987a58da1b2c759119242e42cf85d30d6e0d942cd8eb484771d2c8bc4031806208ea63dc5f31d412feea068bfa91f71d5447d41df8bde077a2cfc7590b3d2eb63ab914e8b5717c42d5402989c200a2594c209217d0c4633883108a0f04342834a99831243223cbc2730f2d2a4e06a8e9c814341540504a6594ca0bba41fc17901e25b2221bc83f086d0d2e3a688531f3219cc14982950d22446c1a5873f25c21af43588cbf0b623b249194a3983d6278248fc6d32ac921c665e85c8906b150c667406780d2019c19d82f88e63163432d9514886f389448f8835086e31ecb5d4437906a10dc5e146878e62495c73a4437906a1a1c5d28ad91c4a247c43881b914be10dc4b58b96886f0ef42a58437095e1544852487181ca2a4c43896f9165121c663d8a932bbe0394b7c80e5166a0f04302887110a228e42a48a46952703945d88ad9174a0f044b1887110a228e42a48a5e947316341e0967706fd20d6a1d891f0d0e039441a95472df63ce4712865b1526566451c4835953220d407292d111223ac43879202906b2a64072875925a22244435865d03ce20d4711870f240635ec5d64a9981ca1b5c5668acf06fe1524518491f9c4a247c6a38e250d0e247c68592ff17920394693858d1a4e2af476a8fc0923f1a1c712891f2876039496888910fde) (q (ReplayFast.packedGroup 6 0x169459f859d15a61c648f0929b1681169650f96e917c116861448f5a8b3b0c8c57a45738dbe0ccc39588b310065a7c90c888a8a670adc147881f0faa55ec97682330266060438144fd97c2451c3428e5506aa5444a7c44c59fee4c4a1f0ceb71ffd044e0898d4882af1b044d783131415044e5e584c518e60c8c0898cb51452055c19384fd1a7a15cc6aa832d184a0a9418b85330b1616246868d29048a15441f0453382ae13f469e87110a6515cea1a815689fb0c9c2628c73022632d44e692f10d863094b0c832d1aa9055e2b98d3d09fa13146398323022632d48418157169a479c6a781ed0b3a1c3c4668d548b3b1b349bb871b034e1fdc735898c8ae71c4427e85338d9a131463983230eaa531ca429253169a353c694865d2c4e565c84544fd898a31cc191875509fa34f42c492531a5113f60ab84fd1a19055e262815718e513f62628c730b163fac69e44c584a235543a48bcb098a353cb1392bf0fe61fa44378b4d0cba0bfc0898cb5197608d43398a0b0bae1ae42ff8df90e7a13040d191671f3113165a682511aaa2f2c14e8113196a553c3f6867325ae4a9411a93c7236a0c9caf68c2484a32f2c0898cb50656094414484c5257e466c4469217027a352427e8d031a19131612882890e4a3524b138d4f1dde0062128c113196a0cac1b5881f0d9a044c65a832b0e260dac4fd881b0fde200c96293c712f2040c09e84c50e3609445a644c5846a078426296271a9e0f7c70a90cb1a5113166868d490b1a131227ecbcb0d9a14cc8db84fc8a6709345a645018d961a9a27ec2631a7912fe87c8e38856b21442804113979635243ac8325169a28a425f92e31a9e044c3f987e9056a2e1c9078081011639bc79882350b3a4852089d2e31a9e044ca518c24897f2d340898c25097e353ca8b8d0d169a197c27e8d290b1a1b342998c0118e514ce6a48b4d1a1a197c3668feb236e34f227ecd490226274a25fd2e31a91044e5e587571a9213f422a8c73258a1fd43d884bf1a7a06e427e8abf0dea166429985430aae33b4a33806b022512fe27e845518e64b143f68857287634a455f8a290b1242dc26d85430a8e42742d28ced0b1e168425f8573068604f476f44fdaa9a50ec69444c5a12634a215ac759037250fc1928759298e353cb138103056a34249298d290e4633b41f683bf03e636f215acbcb064a1d64a638d4f2c4e494c694845502ae309469e829b09b6162415a87f510a213f45b18543077e42942628cec9e632f2c034828903721d64192817901022d3492994c71a52353c32e962704ba1f9c90b954d056d3b7e5e5806903720c940b9810302ea02041448759169a0794a6382b71a9e1fcc32e8f309d131c3ca8f4981a126421c4c04e5189ba3b7c7444deb820a4a8487a41a9a6ce06a2506c03d1901280e2be950a91470e842348a032be20212080c6bf0d8204023b7c6d9258e4e0233ac07527dd19ae1398499262e1c9c3354455941a19d43288fe103e62ae43ab8243046a0a943b7944306762484180814d11b6228c9cb84a508aa126c14484371ca2484c1018bc116863f046a248a39bd606d60da80c08ceb1d5c152876f28860cec0a68fe50cea228c3d54fe586421d5c32986b30e453f8667f8a0c9f1f3e3cb3781eb15ad3e3eb378b489d9712641338183052249e2677c28f03ca543a5f6c7ef10962fb215fc333057d2fb615986ad2a051bf633990b08d1733fc507466181ca551a2bfc46d154d112637d92d1089112c66788c8306563122224c6d919dd001e03f86e7076a001c23080bf015a02f425391490d2a1d5c14b40078dce001c34a864b0c1619c425884490dce001c34c874f0dfa5a2a224c07f0dce001c34a864b0c16182402a83b525b502565f68b76800f0ed403f86d1089215fc712800728be178c02a910d24ce19c4b1940078da23f4c7129355089215fc00389af0ab60ed4368964102aa5a848d583850bca5014b75865500aa487ca0381650d164b7c1798661012a3b2a76bcafb0cbe31425efc0e92055299617986e905f91a2e2f2807f0da2397a297c6b90d8229945ef44498bca182c297871f08923f9a297c52f0d16531a72fd037024914be1da85e5280a195402a8f8f2355112671286e70d22192c3048055094a1b9c4d786d1070a07c476b852f2d06112400c40078dce1d54348864b135e129c304948d000e23ec7f240078eaa1a4425392f90d3201fc00380df13d2403c3b1400780fe397c83a800700311b9ea0286e7087e10e424d948d1d4e3f84a674fe3a3561a4a7f0c6e709a61794a028e2509365234753807f0d763f840e796a124293f8621c86bb087e126ca46911521b6160a373d40509361b442f28e25291a27d426f8ea70ec603f44d786e700313cee561833314f503f636291eb01fa4452753c9af1d4e03cc00c4ea79d4e38942f2807f09a638d490a4ea7893650142d7948c906b43345c081e5160d1ee659781e5175517f62fe88351f6518d631a85eb2a5a45ba31ad16f0de65a1c753863508be1ee231acea70de617acb7f96870da61bdc26e90330d8a333c154810f2d46144c88a84370de61b4c338969b1d5e18d4b1d85252c553a9e2f596ff2d0e115c26e86d31ff6333a743c0e50d0d38d6b6a81f291933b84464496f8d4607d2433c867039e07cc00c8e391fc63e62433c6cf0e9e521443348ab905e) (ReplayFast.packedGroup 6 0x71c0648189031a410c07b900885c73a6c0c1833f21d2122c38180c3015a0b8c42288610966118c233846b21ce438c2c9948c85c700ec0d38703067e43a494a877d21323bfc742813321d63ed40778ea501af4b64871404fa1e2013c86c80df20de0184381833f21d2035c771884510820b8c42e86670b290b8e38192951b31035e8378071067e43a43818a92809f01c4030833f21d2122c38180c3015a02a46e5828904ce035c42188410f0a20dc0c592651d7a063487090431d361f24804803b21ce03dc042846308d6049487182e3217647ac88a403f80064394876803f21ce3a6c19f90e921da0f5c02790e287af48ec421883908a1013e87383a301b241bc0c180db21b2018419f90e909161c0c061804f21aa071c8f4404f809e036c75e96dd03e9027632790f0807f0cfc874848b0e06030c25c80d920de018419f90e909161c0c4228841252a0f5c476803e800743b4001859d21ce02747b083d781b60f5a04ed0ed0006027474d43d787ae436204ec59d21ce0f5c86c80df01390f5e133826107ae43c204ec59d21ce027419f90e909161c0c06186850ef21e0442e88471ea91a16837803b0e061ec22cec33f21d2122c3818685108a1df42ce90d901b6037c7b0906f1d3600ec3d8d0991dfe2032342c703067e43a406184b308ce3d8406d8dd721b1000e19f90e921da122c3428f6101b21ec474d906f067e43a438180c3000604e4406ce850f9b1494875400380b62114420877d007e000c03647b18e060cfc87480c309711a1619f90e921da122c38180c300e21ec4804805d031a1a123d8c0ad015602943d8906f0f9a16923e4ce9b0076016c86c8071067e43a42458703018602ac23380870966092c4208ebd21aa49940c5920120860c5487047b1a1da060c038833f21d2122c38180c30f621a1641b80a31082159c259846308ce1a123d8c05b1d3510be21790ee8e070cfc87490ef08663a6a342d1df21cd175e872841b21dd169686c859da1423a6a2b9c42d21dd14ce74d90e509fb108c87744f5886a43ba260c24b07af193c86a4365a5b251521b0c5211d090d5628e90ec86a7060c0bf90ed0a42402219fce9b01c609f685090d8841f41bc74d8e85026649c47da42039b161c8a0a9c33f02a638fc107415382a60d942ce86850406169419488cb1ca9080e191820f02a60ae419f827d04060aecaab914684fb1b3c3a39484841f0cfc0a982b9041e0c8c033827d228e0aec86b820284fb0cfc107832304a3435c75b420f867e054c13e835308b2083c12895891a8d083e107835384fa054c1b2859d0d0a53e42d2914706521b7c14780b9acfe02e4aa8427d86ca054c15c859d0bea0d4c34294f90b4a1b7c14f827d2d3e400403a8237246e395427e81ed0522573c94795cd093215a402e80a284fb0d9434281530b3a200c40d827c86a7054c19f83650b3a1164b43820f04a232b46a59247136a2012128c459066615cc33192b90cae163c11a888325ce5a7a107c153067e0d942ce8c3318d609f4a588f3882a7054c19f835500ce22ec0a9833f0b3a0d540338bd7183e083c19588cb16b5083e0a9836517cd054e2608353101a0944374833f21ae1b3c033845902a6233c2f9864d1859054e0a98459041e0d8435f83d701e64112128c33f00ce13d40728d4d18d23adc6a2863b0c52094227ac33f1d6e1c0c19f806709ea0cfc2ce806706ca175c6348cab0a662f040f6888d2432466a2ebc33f0b3a019c96896f9111e2db42eb91bd065652f49058d9089eb0d942ce8ca718ca35145de918709ea26ea381c59d1a9a351cb7c8bc28a670d94634832b19550d4e26094f90a660d4a347d5011c450d4e26094f90d1e080c1b28685067e118c2ce83531ca914ce1b286850a661672347c3650d0a167407282030a671b3c3a794851caa177c2d244c1898214cc1bc82030d1e0cfa299c33f0a661a3c72a45d786ca2dfa299c33f08c60d942ce81e506a61a140338c33257e1fdc44d8a830dfd0d4e0f28719051e0d4c37d91390d42553c3f987d30fd208b4119825704ba234401d87c886a70a3c0f287191122226c3f287ef0a66097219fc59d06a60cfc75881e50f62300c072870286a716741a981e51d610d4e758859d06ca0d4c1478cf90e321ec460186e91092175c4fd88cb188e341a424c323054a0554978831d064e08d493447b18b3a0d941a9828f19f21c64aa4963d23661fcc2eb83270fd20c8c0aa95eb06351c0e1b2835319f2167437b96f90f622124448889b1c4a1fbc40f81e1056e4afc08183510bad0d961b289790b3a5ae4424802b01ca5be4758436586ca1c0a4bcc703064a4fec19f83658eae473c82783650eae1164452965513f239c2450c0e52df11c0e38181f312b64ff475b8cf88e071c0c9fe82028e071c0c71291468b3b22845a1859d15a65becb5c8b3e919f139483848a1a7fa16723d8ccf9067e1bec96886ff0db2341c5e88543119e0b62381c7190e050c1614492c306091c0eb5d8e548d4f1fbc0f582b68b3b16745f08a1f0d1f019c45d459d8b3a2d0c5f08a1f00ce2bd45828b4506561a3c2c786a715c648141ee46a7a08a1afc74e468f8b3a2d0c36b8be1143e019c57a8b05065648d445988030bfe491c57145ff81ca49d20a9c15309da22821a9c3531915175e90d8c4c8b3b1b3c3a7859d0e4516963478c548b3b)))) (q (q (ReplayFast.packedGroup 6 0x142480d8119081e43bc09291d3093606b42d78763033247620d6c94b21ca000c06087ab04be43c48a684972e31049674d804f0006406c872850b21d6014c873800b026e43147b04119809e000c02995b524ae135c88d84a10925013e027811921ca1f8423981248233013c3f0804f21d6002c23c84731ec20464873416da71a410a08cc1371d35013e027846309de142c08c816b24a504668718e9b023241ba0a3d24f201104de21081318746123c3eb9098824b5a1c8eb41198ae60334020800b00da1de43bd9285104624ac1e190e5002a149408c9008809f1c7c6e58031a7c259aa005c003006241bc74d800b21d604c409b81931f6a4da4092804f037a395c921943105b1013e018906f009e43a40058e9b21d604dc7da816b1b964772092cdcb000600c4837804f21d23a6c00581310326133c0de8e57203d002e018906f009e43a474d8dcb024a002c2929009214204a486c88e11f69002e87890ef1296002c7b08e9b018a016c038804f21d200c4837914d2cd64fcc870879721da3d2c14987a8824b3a6c02790e90d1a09f204ec68d2cd50176125825321aa38d484f400b9d36013c874805d08ea439c231803120de057c82181691f6a03ac6e58129026e40248758cd9024a14841ba92cd21da438486c84910ade0994067800a80bb59ac513899c809f013c018906f000605a47da8e9b025240240c9805d013a06f2092c1890a4243b204ecdcb259a59aa02ec04f006241bc0b48fb51d3604dc875816d1b964e82027cdcb009e438c04e9009024a02f474d813102523ed4285805d074a10ec1f691f9081a178c07a92d880bb3d84018906f024a065c876809d20123a6c0948fb5032a4384b35805d019601c46e590ef028e05aca034125813a04940988e9a828f43c48a68796824b59ac04e9009006241bc6e58e9b02523ed409281ad1d590496b35803120de0e3c6e591cc813b00c4837819303b249c47da828b1ec200c4837819303b249c47da80432cd60494016809d019612bc8728061028e083c8734147806241bc0c996cd2086049407380330006051c870876121aa09d41568246828f064c092802d04f20df470681471a4a1bb43a5887083b359ac018906f27e63d8402790e303b23ed40219007006241bc0c98ee7054e0984145c52521d604dc74d4261a1de439420d970b21ce44544ce423d9d3600ec25783a7074a439c872820fa2fa5c2a0ecc04f21c6014c803966b1ec200c483790ef129603941078037074e0e9487390e50392596c233841b0e1607641e68cc4841f014c9f984c4839303bc96c40c9819657d4042404f809e030e2148e9a809f3d8423583b9095e00c483785a5009e02c49f980c3243d013e018906f013a11ac065804e8187438403d807d00fe4cd482190d508fa0c0c4b940ad8a4a439204ec48d091643c482c90ec806300c474d404b88d61e32018c1a702723a1487585250062069c09c90eb06c204cc7da8e85018602b40cf80af21da060c07780cd25b251548718e8f21ca03bc6e5851b0a4e02747b0804b12d902b606181a7027243ac1b0803102663ed474280ef1b96083c37a851b2d0202b47b0807900963fd42d3899c815b410c74790e521da060c066803b01de01cc02d800325b2035c87193d5114620a494a80ad21cd030e0d3813921d60d8474790ed030604cc7da8e85019a058c7b090e501de00ec06190e725b2035c8718f7f08d21d4a061c071033203bc02d800325b2035c87193d510524a54056c785252e3c1412f911b21d100c60d3813921d60d84876818302663ed474280ef019a016c0018dcb0d861af40568f6100e2032416d82a5054e4b6487180d70a4a4394747823d0186410c03d815b03321644018911b048e400c874824f0391030e8768183019a030a11ec25f252e4a549ea40c3827a030a06bc0ef25b21494a2a40c9815a3d840d3813921d60d84876818302663ed474280ef019a4e3cb66852521ca3a3c1b280c381ae027682190e1007601c4876805b11464f5404e90e6815b069c09c90eb06c243b40c181331f6a3a1407780cd00b602b40cf81992086149474790e500e6438402580791b9605bc06481db00720e7406183f9252a4a5c132827321b2501c87840c9a1ca43543b08e79002a4a541fc80c3a2fa4df4a2a40ad809601e436083611d0a03bc10782db054e131429290e102c604441ce90e51d1e410c285850700e651541fc809da52a39e494b90d504e60272027d5f51e09005e0ae906e8007000c7b080db0b49000e00180a5015a02ac0648e9b0076005c87580030e060cfc8748eff02721dec3bf87850f8a3fe4821823d21c6030c2318467009d08f674d801721d600ec3818eff0ef61e1419f8f0521d1071e29890088187030c042403f8966211494a8ea4802f029405680030156005c872803f019341bc77d85a4807f3a6c19f803f21d1021e821804fac9e439a01fc5210b96402200bc51d00070cfc87490ed0e06000c872803f1ec20b8c83780df1d36436401d801721ce1f241458086802f3a6c06f90d9009e0cfc874848b0e06030c00b84b310861e142608894802f037c86c807100c20cfc874848b0e06030c05680a9014a372c231846b0c9e192c87190d5074e52341308017253a1f7c3c894831d7a06248048055208603dc72f401784960984030823d21fe06fc00b909f222a) (q (ReplayFast.packedGroup 6 0x43b20c2c0cd00023ed401e90e5001613f4036416d80023ed4005904301d605f474d803d019a05b43e187c10efa20ec0368145018651520b6ce9b019a410c0be800b035504d687581351d350576001911b093600047da87b726e2057486c87a504f23a0a0aec17d0016446209bc00b04f60a1c86c933b21c104d60008fb502fa04d487480d7019a1e741c090ed21c614c48e990e50ace10845ee40d782fa00047da80eb20123a6c066907f07021edc87181450187159c8e9409da0224022020c56f291500ee00581a1032e40246fd906e80635c1c986923a802f010477f400583364382000c0051ec200040b78dcb10b5001600290e31d36005c8378031208603c401d90e9010e10c496c90ea810f03140059099010e1dfc53190ec807700c48218165002e41bc74d800521c6014c0008dcb00763fa4875403b80f60314005800300760274872842121321dec3bf87850f8a06ac3ce818121da438424f8fa11ab2027e86a8ff121b1027621c870d1c723cda01dc03b018a372c231808523b61e2487687c50f3900c600b906f1d3600ec062800521c6002c7fc87c30f821df43c29099010a103c2318e9f09ea43aa00bce9b0076001487180530002002c0ae9043002e4024077936904c600c4874823d008e017423184671cce439c03f96491ca20442023d0e91d3610c43e6917c8063031402d800b0b82171c8e990ed21d6439c09b8a990ade439412f88d5093a375200bc00b030a005c2e090ed271a1e9c41d96530ace15bc8e990e6802f03b40c2800b269643a474d803b018a002c3c18779231a021484c90e708c610c41d38e6721d5001600280c51d350016000800521d6005c804800b1d363b9487485c720de37ec17187c2802f00148758001001614848768e9b1dca43a42e3906f030606ac3e1877d01ae4262002c005201200c474d90430a86011c000800b085601747728e1f2132118c87490e70efe126c3e28ff920de17049b486f52176098c8ef8536800b0004023800b002e20b43c48005010a4394231846921ce477c2b380312086013e0c282d4806300046e59066802f002c8fa87c5271a37ec00b9042800b0e7c209804700163e147ce83f91efe43a4876809f092e439c2e090f120de3e2434684c121b1000600582ad081e000400290e3009e00c423184751ec2011c74d805da132031497940318002372c02e906f02d600c202ed0ef0002013c04e8f61000a438c156840f0016030c872839f1d3642644548779104e43ec878868d00ba4362061cf61081e002c21e91df21d63a6c2b39099147e1de487687b32902410c0be9653038d02760008dcb02de4f842d2404f800a438c74d804121ce0ab4207800b009e3d8484c80c508d24bca027c04f21d6439c00082ad087a439424790ef1d360014871800b02d241bc066866f013a4532027c04f000a150c156844701863d8474d90e302d241bc51f853121d9030e0028e9b21c6439c0058e1e809f402487380c3009e43aa061c001055a103c005843d1d3605b4872404fa012439c74d800521c60104156840f0016387c7b0816902c641bc821935f1dfd001600082ad081e013c0058053087e10e474d90e5000a402406190e702db04c47bf8f61105a47d40b1816c81873a6c87290eb018643bc1d3849b07de1b9c33681ac800b013c13e4001800a43b40ec90e321d2013c001826104fa4024000848d090e43c487386770c4d09f602980ef02210006130828b21ca00040c2827c85170014876819721d2002c00184a921de3a6c4a580d10182097c145400186c243ac87482ad081e002c00082a70ef244c474d42a7904e4a141fc80152555098674d90e920de001487681d921c60ab4207800b010e3d840b1904302fa3eec3e1928d054e0982043c0d5001600ec84c877b0efe1e143e28085231a3fe42318086854f3a6c00290ed21d2002c0b1904302fa3eec3e285311f0e4392002c04f000a402407781d92cb6438a002d0e906c243ac156840f0016063474d833f250a0a9c955906f000a286a19fc40f067d0a9e00582a6867f0344245932c83b30d8487581d921da0cfc8378a3f1d350cfe19f90e886cb1da49c641d9855a0d841dc836520de110c80490e900163a6c0ec9706854f4a14153436587720d841568365088640221b2c17f21d2002c7dd87c10f0a3c147b081631e46410a004d0ef07e63a6c00592950efa42640368f61001259ac4ce889d229a09ec0504361a1d20d8474d800b06ca438cb83877f0f8a41bc06a8ee51ec2058c821817d03550d968378365039240221b2c2ad087643942e58e9a86c343a4156840f067e438c21d90e91d360344872800b02d205747b09043007642643bc877b0f661e14042918d08c6439c96c81c901ce40240c289cf028a5934876433f9d36002c0b4833e855b38bc156433f9dca3d82171c77d260a43ba156c2ad009e159216dc29b17fe5092156d0eb009e1c2c16c41d982ba1de486e90428187002c23c84731ec204dc873404f8016013c87480c321d607642178a8e854f4e3413e428ba49e09f60ae904284c34e3480441d981861c2c0278e7d07b243bc005959d15622acc31b8ab48187154c02790e90a16438c061800b151d0466b83846507423e9c3bd404f8016000c027811903b24edca2a8a8e841f3dfc87241d9823239f2092d0991d35046602780030a16) (ReplayFast.packedGroup 6 0x409c28e846321da0494042409f91ee1ebc41893d48013011c07e80091ec1011e04f90ed008e3d842268dcb1d36032c06180cf019a43a486c87b520dd027e0008fb521d6011c7b080c908ee438c27b804908ea43a42128463013e410c075800b22a61e8c41283c70bea07cc00080471ec2032423b90e31f6a027c82180eb08c611d4874800b21d6454c024842509ee1e8c41283c7213e17ec87740c9894a00047da809f208603ac0238f6121d6002c00180c921c6023c0118e9b22a60e04230879b0122159c9e440c9808e03f47b0409f813e43a487580471ec2032487684a50afa523c87180011f6a13dc02480d72012057c85a906e81af0324876857d094a01fc00180f702b6502c152832f2625032604f90e9008e3d84875800b02be41bc0c180d503561f1c42380d721c6032477140d781aa002c0c181ab0f8e211c2128ee281873a6c06880ca813f000c0238f61013e43b4226815f20de3a6c06680ca813f11d45018023011d011e87580011f6a0204021804720de031c095804b21da027c821857d23a6438c27b80c302164022061c57d02d9027e023906f025643b40008fb5009643ac075817d01ae068404f879f1b5e04d487187c123a620ec974409f8f860572023d0eb00fe00047da800b1d36031402390e50842426408b90430702027c02580c321c5045e74d800b21d6011c872842121321dfc42a877b10461de4413844d022e43b40008fb50afa012c8e990e309ee0e7ca4c83fd0a9e0f1424b86370edd011e226811721da000c74d90eb008e410c025819700fe17042ad867d144a3d2a023c3ad018a00047da838103b2011c871412b889a045e74d80c50195042606790d9144e2662065d0eb21ce00047da8e9b007a002c0658e9721d1039e74d90eb21d200047da800b1d31032e2c790eb00023ed474d803d0016000c24d80cb01ce135c207806d0ef2209c942812b2012042480d90e51d1e43bc0d683ff02f6067c8a6882b21c2193c1354109a1d600047da800b21c613dc7ce90e523be259454f40e780023ed401e800b08c611d42398f6121c610ac02e40cb89923a6c00080e723a6259406540e7a1d600047da803d0016438c21584f70a99032e26789f507ce181c4ce40159d36012c0008fb50086002c02e90991152118c32f87790ef6202c41392850f661dac06590d9002a410c75f84ef03a64d0c34680011f6a03ac0018a0f235609d417f8653223605ec0a14015a1b201544a580011f6a002c073868d21e2283c79b90e5022e0e7400a8ded1cb5039e86c805503c200047da800b046a07d48d581cf1d8609d430382ff21c232fc87680e70212095c3f39217293e2f7c98b9009028243c2073c0011f6a039c0748f712012194c0a0c1990169032e02a824b25f64352064c419008e4392043c51d013a43b2025d0e9019600047da804300160504875808721c6109427b8f0500961e1c00a9144810f050487590e900023ed4021808721ce119c243842f0191021e0a090eb21d200047da80430016021c876848b0315021e0df804721d208f483780871d3508f60df8047074a3a6c0ecc07f00023ed4021800b2132017423191df1406159c04f9042837f05040008fb5008643a4872848921d6002c0c5cc811d35050687480011f6a010c0058e9b1dca438c0a0805d08ce00248734141a1d2002c74d8ee521c6032c8be80470a3a439c876918d024b1e1c946809d80023ed40058525013903f6001847726a500261d3807f0016000c0388125081e10ec21f90e51d36458c87490ef01a2426424480090ef2211441383f907fe00548a680fd094e402429090ed010e41bc0a09344824b00047da800b0316011c28e852521da40240c68f0b23ea1dfc092418b831643a424d8473000a3acc837418b9d36032c2eb90e5091200047da8043074e002c7c3806d0f424a043bc877b0f02209c3c2884707f2005407e90090a4243b4043906f0316410c0c48ebf291602140a184ef0ace118c17f959307ce471c831418b874e43942eb80cb001600047da804300da1e0442384890ef2209c1fc801501fa40240cc852121da0184038807f000606fc25380c10283050412f818b21c106fe8728489001600047da8043019601b43bc882707fe453487740fd80163e1c8fa8489271a23dc82190ed2646280a023c047037e3a6a023d0ed03b2103c1d384a323f23e4400080031b9608f48ef928b0ace17ac07e804721d2135ca6e909307cd011e0008fb5001612bc24580471f16402211ec4a308c611cc23b90e91ec2032c2458239008e402211cc07100023ed4005800301d2063488f8f0b04be1e9c80787851dfa41ba0ecce9b037e103c0008fb5007a002c82181d908c611cc23b90e9008e3d84065900906ca02120eccf910bd6477c3b189f4837f103c001851d21d610c487491d308e615f4131967c813f00047da80eb0ef21dec3d98785013e05120c2c0011f6a410c74d80c5007a016c07580730016000c8718ee5070243a48758f9f21ca51541cf88a9213243bc3bc877b104e1ecc3ad8785022e06fc04f90f10286192c34482ff0472229412390d4813f000c0c4818721da43842528f651c1a027a0b6c53502b504de8059008800b3a6c0b690e5019a06143bc877f104e1f14005800303b2438c8778e6121e21a341a9813721b2446c99d800483b3002c1d38a031c5a))) (q (ReplayFast.packedGroup 6 0x59ac1118ecf1db6002c1e5868d1b4a312c225400b8dea07447d491ea801300148038e252cd6002419c91aa8013002409180052cd63b647298e252796000402f90070dea1b44207911d00ea09a46d28ee707a209e49f9916d066a02848408fcd22b23dec8d48133152601748b091430a560f2a004c00527961bd46d282ea800b389420781cd000a18442038fa50572458c004807b00fa01e403f894b1ef63b6488e91552296414c06295c9091e20b494a91f52576407416f913f030e39e2004c6d1000a178c71281cd1f4a59b433f40059c4a251c98f80b1039a0f2c3048e25128e4c7c05881cd26aa0b840268051017602acb3d8eef0d263d6c3ab81bd02f1000e016803314310006001800121d9000e01d90e3002a005c21c803101cd0006004906f000200ec8718015002e10e4874800521ce119c7b0800b1d3603440af904321de252c2438003032e12a4060853104be051a000c00b1d36005c20780011f6a00f400a803b21c610e487480d100da1e044238005096a439a01dc03121d6005c20780011f6a3a6c01e800920de0014873800b1b9613dc08c90e900761dec84c8f610f6a59aa01dc0011f6a00c487584f700163a6c00290e70742005c01e840f001241bc411876b078611a47b0815f0106454a018c017081e3a6c00a800521ce002c21e843b21d2438c06897070f02211c72440179d3600c48718573007643b401890e300023ed474d8015001241bc0058dcb007e02748fa877f2e0e5a5c84c90e9019e005c7b0403f8062438c0008fb5001643ac28a84f7151900ee01890e31d3600540008fb50016147429490eb0a2213dc2158a8c80633a6c00a800920de001487380011f6a43bc01890e9093a475c01d900926fa3d84062803f086a43ac28e902721da118c248818d013a08e43d390431076010201fc0011f6a03a4877894b1d360014005800321321de494292ab2e12063487090ed1b121d9201dc01523ae43bc4a5800920de064c6b980b52cd500c687780011f6a3a6c01e800521ce002c24380d10866505200ad0e51d3613f40008fb5002a001487390e5001241bc0058dcb02623dfc7b088310f025a5c06780178f6a436200ad17d21d200540688e9a802b001487390e51efe20c43c080011f6a002cb4b8e9a801300540258f61002e438c001800908c64d4a004c015001243a406a800521ce12440c1800b096e57fc0d54017802a43a400290e7001600c474d401580023ed400580152012402c94687c3002e024c6fd40178012005480480011f6a03a400290e70922060c03b800b007e447a00ac0151d3643bc21a8423015a43aa00ac015208601ec00b81991d360014873800900023ed4005800300b600f4066806d0ef2209c07f825f01821274107401780023ed400590091d3600f4066806d221e1de200ac009000a439c0008fb50ade2f7474d4009800a439c0008fb521da00248758015091e439400b8e9b007a3bfc3bc92850a6204da00bc01721d5005600490eb002a005e27a8e9a802b005c878801521c2060400490eb21da0014873807700023ed40018e9b007a033477f80490efe09ac3e2803b1ced005e00a90e103020024875800521ce01dc0008fb504e6005c7b08043018e011c74d804980b60122023c0011f6a005c7b080c7002a43841398181001243ac876800521ce01dc74d805b08424a5c872907f038d005e00b90e3001243ac0428e9b0862011a042c01521c209cc0c0800921d60014873807700023ed474d805b007a0334024d26d1dfd011e9be90e8802f0054870827303020024875800521ce01dc74d805b085603349368016802b002487590ed000a439c0008fb50006068c023849f1dea435400a90e3009213dc1d08e9b00b610ac06680170ef21dec3be882110460f0c2348f6100f23624878867508a605f40bf8567208640240ad80f7065e502a041c0eb2085005674d800921d613d406680011f6a00f487681a30006011c24f8ef5001243ac77f877b0f0a4df47b08083049e00548774047801243ac0008fb5001643a45068e9a801343b4004851d0a65002600490ec807f033474d40098a3a439400290e700023ed42908f7f01864022002c047000a021c1aa4005807e3d84042906f00023ed4025800921c60124023800b000a118c74d945500b9021e042906f030600fc7b080011f6a031c023800b0a4a389c804403f812211d4874808520de00fc876848b01aa118c043935a807f00fc872851d008d00fe048847521d2002487184110912021483780d508c600fa048c09121d20214837800921c6011c0008fb5013e147429090e52012122420893d5018747dc805409f810a41bc04890e901aa002c87681830356021c3df4091810a41bc02380031b96001421e8f9f276e059c42d40858012438c023800b1b9602147b080c3093611d48138eb321ca018474d90ef013e097c06590f11fba45347308497061619bc04880c881971a2407c40c99d364a540849296813f011c061849b010a3d8423a8eb3081e409c872800921c601fc0008fb50016000c3139065268a43b47479043201203ac04f40c3a1d20024871800b010e1de4b838e9a810f00248718047104e4a14752808721c9021674d80c500023ed400490e3009201fc005804b09360214a2a805d08c6061487781910359021602580011f6a00248718049008e) (q (ReplayFast.packedGroup 6 0x18fc5eb92b315e901265eb916f0092319a05cc153002a0784ad890191886150c53a8b6d020a3f7c1dc945f14ea01ac633864114ea00545b681051c860146028939d22d901363f7912680932db457a85f7224d011e023804909560c944bf83950e9a01340d09422809b082c36985b71cfa1374afd8a67215e130a024c047095606bc92c86d30b6e4e5473e84dd2bf6299c857820b0985011e02481b9035e49642db9395008d01264bf80478da639f426e95fb0f2a299c029810d02460e343af40419c12105c701403f85fa456a01eca4515ae04145994027804e010401e834b004d00f62d88027819200f40248a530172293c0268a57077e009c52e80470ab2405452a83f5109e21bc4b18a30807b032452f8a510196034401f803d14b503463a78e25280a21fc45540cb81720342064c0c914a202e406540c98192295a068ca5d0032009c52c40c98da6230c04384c914b2009c52e855f2b4e4dbc0d38a5b0192216a065c46314ae021c3aa8a59004e0eac52e404d8a86013480c8a5c81930e1c5268f2f146102e6ad88a5d009b009c024ca59010e295a01fca59004e29749b7855914ad00f652c802714ba56c45278a530b1a47f2013c6f7004e297c05c86f7004e297c518865d0bea010401e803f00121a1a01fd157119a295a013ca5d004e293401580e525a222444358a31007e388c52d403f946217d401580e525a2224422a8a4b145617ac379803f14a2455c2c68a5311ae10da01fc03f0da6234c52b403f94a6054c2c48759009a2952013ca5d06ce009c01ec637007a296a013ca3114ba1b5c1b3865d0e1e39d40138a5b007e29442c68048807f28c452e86d706ce009c52d85eb25a2223c8de8891100619743878e75057600fc33180c90caa4674525823514aa52f42b49088804f297436b8a310cba29343878e752a820ee40658a51057600fc0648a4b004e295a065ca5d08c61634af4915714ae294c7228a4e8193198c07292d11136207c448870f118628c490180c914a213cc01d8a550b12294c4c08a56819328c490182a51186118c2c6915714a60c8c0aa90f306a2137c883831d018f043411d40c388aa00aa05ccab9005502d65568d170a8e336a056d6c50c15028610e8e1a813f3d747b3821b1c550276152964a81271b74aa84087810e17949c58c291c820062043c6d12c4a021a048d6d1272d021e7208c29003217947128eef0c1223ec8d592f4804f009c39286f71d6e021a013c0910eaa0cac37b82ff0d26009c144836b103a224c81492d101ca0bdc2a5864314b102463aa832b0dae1bdc17f86630ce256dc1ee835f2332150c0d385d11372163c17b90950c79021e3aa832b06ce1b5c39282ff1c4a021433195b707ba55448cc854306ba0a240d393610ba23a9c88440859fc6283a041d23f169607945e4406d9f1e36e2004d125001101760148c26809b473c75a40498c6a294a023c647149e158c26a40418082011c0248a5c808f011c3a4869924121334461874305e5012e1028000808f0104024804714b9012615d8a590ce645e420f885323a65012023d5e11186269a020c8c306b100fe52e803f149a010401596b914b1010607290230b1e49cc52b403f94ba0104524803f0eaa295a020c32d237e0d7c2a18e8c807f005c1ee8a4b064e00fc9788a54807f16240ff8a52807b5a6c01e81cf007e56e4a2f403f83e600f637b82fd29ba29643229125218500ee839806680631b6440b861c802f0cac1ee4015965a002c64981530062346c32e81e7002a347c743802a802b2ea40188d1b0cba005c690870f0016324c0a98921002a302a018cba9006256c401e800b192600c466586410076347201ec0310016324c01d800b192600c44908c0b2a921fcc3e981e5102a56c41178ccb00d62a7a01dc9210da24dbc2f194dd0dca0e1453e4031802e34840058c931a3e00c407292d111221fbc5d4969508aa3152018c2d71a3e302c68e80312271005e0058c9306822ae43398c5518160a7c00b85e517525a543f692a50da9005e0058c931572302c4ed86331a3a2ea409d951a801700fc0058c0b002e315419481530e2600f468d86c90076547201fc03b0016302c00b8c5506521c4c0a98d1f0d8e547201ec28f06f2002c605801718aa0ca469086df017100ee00b800b1816197432f8d1b19e600f468f8e250e9e0de4a0291091a4211cc36f8699051200ea01ec65d1a36005c0058c0b0db60a3c01dcc0b18aa0ca4b3f836b046a206496b8a0f237a3484331916a802f002c60594e51a3e1b6c00b865d0cbe346c67985e52716332c32486fb006322443f7837a802f0a3ca728d1f0d8e002c60589db02a63a246908ba9249618cc68e40158d9a0dca005c017002a19740058d1b19961a2c32086711a39005600a8c55066234843878ba903ca1b3414782a502a654748e18327046a285a00bc017002a31541988d210e1e2ea40f286cd051e054c01888690e361f4440d87f704664bb415b8133153d00c63a7865d2a96346a00bc01518aa0cc469080170cba346c32f8cf30bca4e2c3928018802f347c072801518aa054c79283311a41005600a828f175207944fd83791a41005668f8ba901ca0bfc3148d1d0db21bec44887ef2d29002e32e865f1a3645d467940099482079452c40058012001400095b11ca6039408986190c2e4f2c37a8e250da2) (ReplayFast.packedGroup 6 0x252c2b282d90059076638d922f0fee0a7415b81e515f500163688407088e394c2f18d110006051c0028f8d05920b3416980af28d214fc92c92b683a3176431d900c839f0cd475041cda5ee0e6a050c33d0631027e04f80a11c32088c7a840a1845202820e3cd95033107162a38dea837f4b14a128ada837b36b48b641ad9c1a1d020d5d2c50091068626e8ea881db0efc6f5407d8e36354c3fb88c080f30414280404382a216aca4287db18fa1cd432a402da2ba01ec03e906b2246010c81a82d3059e444c8b881c5005a0bb47f7402da2ba010c81a82cb05a600b4017860d22da1374786850d0c0e1f72021c07d224601ec835915d05724aec07687a71076010c7f78079059a4fac8b84079805e22243064043857201ec83592bb0f5a07ec3d3878501da01fc8d280791f0201f4891915d008642a420191ad2cf20b348898f0111a20e8c1d08611232e475c8c1419f8bb22ba20ccc0491c82062e53d8027031629dc0cc86370c8629e416e811883335be451941918d42063607286fa8317021c02441878bb2449c0f5863b28510616347957a82ff07ac15b8737056a1fd208cc11902fe042a08cc18502324ff453f4185946e009c2fa801d152e2a5432295468233061454a83670bea007454b80270232539453841858c8a17d400e8a97004e551c51b417f810e2a3a0bec32b1026180a06ac5451e69007e13f80d48007007c001417ba76a2eb20b6c65d24f5057626e840882af17ac56e41478bde2762008c6830021050e4a98152828301f4629413b8a8a13ea09bc6d325f904d62078e5882630cac4094125a54a032208cca370bbe29fa08bd2e5257d042e085811702323b74675806519d21b5c09287f711364b449168543163e13542b8871a8217042ca728c44824b2a440928b90825703949684125962e0464666810503ca0ada08bc119199a042c622858d0b12045c660411982163114369962519bd045e01d8cd682172e4408b811917ee042c4908c7e8217042c675411982321fb495f81e5162d046615c87f919d62fdc15f916f19cd045e6758ce905fe0bdc07296471d822c5a085c32b134503a614d8def0432481a042c0851c49035e60e8d4b065a32a206acdf924920d8a068ce7d002902e605c8bbf01a22f04569837917861b740748e25105e03545bf838525f60a3c50786632aa20c9c50b89e681ab03a471280d117821d3c2f288a5017224841008b5b01ae2e3c5df820501aa009a074c0e901a22f043a795d302a503a605c8bbf01ae2e3c5de86390bb22b4c32e80d117820de45e1870f13ba46ea06bc0d12b622f0205cc0d11782035c33885eb0e9e397405c869281af03445e080d705e245ba06bc0d1289a2f0206ac64100d63aaa068c0d115a6035432e80f71779035606a8bbf01ae03a40a980d11282042671290f910ce4b5a074c0e901a203de67f92d681d303545df8bbd0c6e277434340d181d21d5c06896b71779034606a80d081d32b4c37b80f7178603545df894101d20394792815301fa035e06b8bbc81fb43e400c40e996fe1bdc07480f78cba197c07b8bbc81d32f0c5ad832d0e1e1bdc5df86d9127624fc07480ff177a18dc9c092751122226c2c78803103e03f4a6540ff922a006207ecb5b257a0aec1cc8bb31c9a0122074c32d0e1e1b1c0a9801501fe365a06ac6c715a624ec49f80e9177a197406a8b5b00561b6c5bf80fd17861c3c196863502a600547de80ff8e5a3a2492e93770a923b2a07ec0e9177a0354378802b0576426c75d8fd902ae417c18840d581d22ef456989dd01aa1974b59925916fe0c9c869926881ab03a44ee80e515a62ef432e86f717864b4444887e52d36035411a95d516fd03a64a0863328be1bdc07480f79d6e2e72074c6f70032389402a8ad30cbe17945e183d503e20734a278bbf0c7e3c92068cbbf01a24af42fa89dc81cf054c79240d793ba4af206acbc101ca5acc5e18bbd01a23c9431a815281a3197456940c9a5ae08d496989ae81735baca374049809203240688c6901aa319405c93f1002902e606480d118d20354632945f0bc601248bb80b909de3e94732944e81ab02e45eb8b6d0c8a28e2068d5b10091032605c8b6d0092319cad880c88173012405c95b118d102e607280d102a62db4024897b15ea5be463280b91e4a2fac63540d196da012406a8c6901ae039c63280d101ca25ec9c092d118ce18cc63540e78092035463480e516da4fc47938c6703c21b6492840d7809225ec06b90f918c9035e02480d518d22db4b7d804901aa31a407281030aa601241fd8965189a317432d87110bf9035637485608173012432f9175189901260248c6901aa02e463386d901ce00545b68b6514e902e606b804981aa01240748c6701725372074cc430c82039c53a804901aa310c03580b91d25039e0f08e250091035602492e52bca31a462180d501ce319c0248af501d20a3c7258c3281d3192436c86f9112e1f4c119806b14e9039eaf280d7809225ec6b840d581aa31a42a1901881ab310c2a58a7481a31a9c4484049988631945b6804918d2190cb7c8af4809303446328921009103465b68c651886034453a864703d601ac06a87d1045e07f450940d598ca2db453a81eb01a21fbca6b82b1020a0a648c2801481a3310c6328b6d1866319c31c8a7500d62bd4065c1eb051e38ec46240c998d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fbc3f2806903c203a448288ef293e39ec15b88f10eda23ca07cc7e513be38940f0890101d301c403a8982814320f43f2807100ea196c06d80a11201030e2c585748137150c006917706e2271c2a289ee811b01a4039807700ea2884b2e897d007627dc458952d13bd022e037863280d30234034808b001a01cc03a80e90056030c0958ab9013503a6045800d020203a2046c08d00d200340f080f90056059c510817b086d059e07c800d01164b448b7863f061503e60458069001a04ac08081eb12a25acc07c4101801a022c09580e5011a01a451096b3020102360b3808d0116003489c830b22ee1dda0b3c08b001a1bdc03791391ae20c2a080c6fb0db20c2a07cd381061502360458069001a01cc03a808d025604044a88a15010e03e40f58dcf01862622046c0690eae5adc046411b801a03a689c916f06150236006806900560234045810b12c21b6c32480e882030f8c03440f9801a022c095806907c62882074c6fb0019026e4a88dcf13110236006808b22720b74185408b80d22244b5c808d1006026c369808b29b6025a045c8030fca01c403a808b0cba02860f3825a8137200c04d80a101d225d473d893481d300340158803157203943ab883d239a1ad435980db01d239ec4c48eb512e103a600689511d6a24c206dc07700e2196c23840a1801a0c04015409b8142025a046c89110b2026ca1d808c812f250c73d897c811b2164401807300ee023406d8e7b012d036e42c880312ea39ec046409b801a030c3ab807300ee27dc45888db13bd026671288f310b21fbc3f2807300ee01c403a81e104b60ac438c865f0d5a25c42ba910908b225da04bc8b112ed02360398077126a22c449b408b801a030c4798e7b11dd01a64ca8087132e24a4034895511f201c403a81f680d324a44ca8087132e003407280691342551c47c406992522654043899700e601d4198896901d223e2006c07300ee0034045808d0fc6215c9528069023627fc4c288b10646025a034c00d00e601d4045892f145e01a44cf808d0fc64a94844898506461c3c3f48087007627548f38885012f405c4f5408d801a24640458069133e01c404394591439022e508800d80d2036ca72808b001a2422045c8f912d201cc03a808a801b00340398075247a0122045d4a712510036006891d131201cc03a94a712a100368ca824b02ce026439d808b1e8a55bc3a386cf001a025c037807300ea16b4a47904701f2195493190390be61c8c0468475117a05bc82581011f2a1f3c290904c811755bc37186cf00e601c475786510c9e3ae40d1963b1dea15e40458f431e9a14a48d88ec71e9102660b386e30d9e026432794cd1d7222b4b1d409982ce08ec3a387250d9e026c04c807100ea066c2be819d0af6056c2e79121255a3cf407887230c96003c0b08f6f1e9e4a7c805419b8dc61b3c0388075252653347e8819b06b616fc7b482c728f1059e3a386cf03ea059c125807300ee01d4824827f0ce60772125c6e31bf108ee3a386cf02cf059c39141f58dc61b3c03b807100ea3dac70e81f525263ae42bd864d20e107d6038807700ea3dac70e920d006607d2117c1a313c5036e03480db00de05962b187511372133c06ec9e91e3d036e2ac80db125224b44778071010e250c9b7830b0bb218e444f40db8ab2435c191822f02ca041406e88f3010e036a0b2c32300e601d40b28901294e25d20b2c3e90ea2576c236816b02de05942ea91d31c3908be0388075117e231c73d88070fd239bc04388de81b701c403a810520ba03744be406981b601a42ac922a83ef39bca8b87e680d3246406d92e3143a01a4192875903ce01cc03a8723129a07cc6da8dcf1b3a0c544c24069929a08bc4c280db00d20a240dc83250eb201bc039807700e201d448c81e504aa10143f186ad0532215c18c91e3139a053413a89ff03ee588c2bb422f9cf6201490b96951231046e73d894c81bb418473d40db81b628444f9922b0a86155405c801511b2041476640dba7fa046c050c155064a01bc039807700e201d43ab94db28a61adc6cf8da31afa1294050864f01b603742e4411bad7228744a6807100ea261473d88070fd239bc48c40e983da373a06ac23b0cb6083c06a80d1162a0ef408d80e78c6a2d0206ac2bb041e2c8c15d801501a2579c0a9820f0cb62c5432180d481af5aec05c40d1845e08ec06880e705ba035a073c65b041e4ce41e08b350c6e039a06bc0d1049608ec1178d4b02a6196c0158c1d01ae02e438786c710221c6c3ba80e881a33b4c068424b8476196c015820f049639f476983b902362c22125c22f005632b4015824b0dae08ec32d82dd192e1764015908516f5092e11d865b00560f0408d82dd195108ee15d820f164508be015822e81a30aec1078b2316823b8408d83b907820342107c23b041e0aea123cfcb063908ee125823b048e08e431a8d4a849753cc123823b047217d45d29541077a0ee473e9150848f1914aa380b8847b090c4fc423b82a6197411d86450d0d08ee0f680b883f711ec241808d03f508e605c8239114200aa11cc20f045f0aec2d8420f914202e20d9d43d0eae3a8434b81b30722174c9358d8884170d0c1a241ab835602e2100c3a52a5107ee03f8744807f048415480330dea00fc51641f183e2501484689c5291a13620fad33d2d9107c69e58358805b) (ReplayFast.packedGroup 6 0x1722045c075006e2a1c4758057134a13240438a6b05f207cc6dc8d311e7606cc9ed90bc80eb021c9194073a57e066202bc037150e021c55d8a9b00ae044c32d8757004e07ac03b88730fee4afc0c5832108aa34c453582f91b720e4c02540578cb6021c0139291023207ac1de86471b2a062c22a8d3103e60be46dc403780ae00dcb168a9b155a1c4401386cd00e65a6cb438671046a477c522865f0e361fac03a8cbb157501d6a2f91d3117101ce01b8a9b022601cc03a40778c764e0a03ac03700ea021c55a4075948a009c3668a9b00ae2ab48db886d2c5a1c4455d92331e4205b481d8a9507720f0408184e9154901ce32f8a44806f01d42f2938b003201cc0cc8037004d01d60398199004e01d456180378ce600dc19395ed24b501d6006807303320cac55d8027053a015c55688e7148a48cc32e8ffd257e466c3f889fb20da15a409f87ed046a08dc06991bd2d3649e43978665022501ce1b3832300ea01cc71a9233156a393c42d4075aaae0942039d69b02260c8c02b80750caa282c0398ac3064e0cb418d831714d6053425d40758d66589455a40738cc619cc56186dd2aa23ebc55a406f824a1fb202bc057158624bc55a405780ae062c475806f00e30c8c0aa90f30bca02b45d3824680df291455d805703161c3c013836711d607b403782b1056e527c14c810314d605544c689cd2b8226a406c91ed065d01be01d8a9b0cb61fdc0188aa5156a01a6369962480af009c1958037853a0e2c52240318d964f32014cc492446320a007d63f172d0036037800d001e2244014818d0db20c2c3198031006e003400788910052063436c830b0d42039437f812b013638944eb81e101d210044a84031806e0034007889100d200a40c6869d025603940388031113e288201bc00d001e2244014818d0db20c2c095891d2c362422018c00d001e2244014818d0db2022c1854029801e224408d400f8fca00a4018800f01d203e40b38e24806300a401881e11c4a01dc0398859116200dc014883d1006003436380f901b61634486809713ee197c191815510d2355c4ab403783c200a441e800d0d8e00c471280f901b616344868a210cbe428a018c1e1120224d40f68e2513bd003e00787ef001a23bca4f82b1032223c2014c6d3001e200c0068029006e58940188096806f003c504800d00634e0431a830a8053003437b806f021203fa007c029001e0284369962511de003437b806f041e015c4a14029829e003e40187e500e201d473d800f11e639bc04c8096801f028442c87ef0fca01cc03b807100ea003c014803103c20adc15881030d5a382c01b80e904b605ec4e54057864612fa01bc07300ee23fc0618904806300a4007800d0142224c42c87ef0fca1b1c03880751c4a488401881011cde23fc1a3890480630c8c0378e0b02aa43cc087810d1f964abc01c4029801e01a400680a10da6224c3f283670d8e01bc0388075077200a47128323006239bc47f865b267246dc18589050bd605548798e4d12124aa47e581371eda24bc7d14031ac4a2822014c7ef0fca07840e9949f2a5a256407488f0801f0284007800d0dee01bc19184bf03e5003e050805700de1fbc050819b0da6003c01b803509c200a422b85f1079a0edc2918d2a801f01bc050800d100639ec42c886b00e601dc038808d0d561ab414d8031048a2c4c06383df226e07741dc83d301ca084c078800f055e18047ac8f4113ee193c18a85771ebe19ac7ab40f180de00c4122913700e601dc0fa84771f2e0abc82040c780de031c018c29b0d5601bc07d81f703be3d1407880391c4a00c40ee41f780de01cc03b80752092196407887da83bf01bc23b860f03ba00c44e041dd83be003207dc29b0d56003403783df01f6077423b91370062077e15d896083bb01dc03a90ad055e3efa07dc07100ea3d4c157800e80630034072806f006631ec2f981df052a07f418586630061023600680a1111e46f444b887510b2200c3f7806f0566040c1ef80fb0d7e138c5898295048a31ec33181fd03ba03940ef830b0db24954505808c83bb01a400682bb12c247ec5058a2081f702843f78069001a0acc08183df00de0d9c37b851303ba091401c80fb08ee0bf4039807702a2414207dc06f0fde003415981030a1e066c369807300ee01c407d8f751e8e193c32883151efa1b147b9851f1ef21c9ca9682bb123e288207dc06f048a00e43f78069001a0acc081819b0da60d9c37b81f51652387432880fb05f507d603782451e39077605087ef00d20acc081851300de066c369836700e201d40ee8f691e8a0c8c0a880431daa0b444b641dd80de01cc03b807508ee412432c81510fb5066e36182990566040c10487931f950406039807713a2030c4fb40a1814204020bdc7190ae9053e401806900e601d4492908920020c244a88923064e053a080c0f91c4a07840bd810102cf07843f2806900e201d40b3417b8fca01a403880751202059e147825481f31f94034807101f2059ca2c890082cf03e43f2806900e25164080c8ff11de01dc0398859116224144018e7b007623ca07cc859100601a4039807700ea277c4e888b113ee38fc01d8a21211225f2050c89b103e20f43f2800d0d8e01dc0388075014203e42c681011c4a243432f825908de21a414484af0e1e3a84510410180ee01cc42c88b11006)) (q (ReplayFast.packedGroup 6 0x2e546248c830292007409b414981d6320c5ca8c4903e204de25888ca81d708dc17b4029972a2c6c2b389c3046e042c32e81ed00520bfc01d832302aa08e47f590f303ea07e407584df220e1e3c4db40eb8d9a019443d884d0e361fdc08589bd19a226fc1f38d53278a40fc2ee85db01d6041c0a49281026d08e6014803b23ca1b4cb128ce280532c6c11b810b03da197400e8cf118924afc3f7881b20da08e40a9943b005108e658d8237021607b432e8c4920da4afc3f7881b003a33c40148755064a494c0dc91e50b323c6a11bc0f70031084e07b801c816f042c05b962501a90826193964a83f31a8c0fc41f78cfa193c93b41f585564aba0d9c6ed0ce64ed40d941df864a20fcb2841dd974e0f820e9c74f10fe03cc9fe81d283ab054c81d41d38bca074c3a7885f0dd24874b7888e315ce075407b86d12d020bbc9f194852d1d075636882d31e6617a46638f1283a71d3c0e988a6800f0d74003910883a71d3c43f874f0d3238bc38081dd03a6501423996dc83a7075457386d11c4a501441781d32601077671793fd05e5075601192611c620f3c61d41d3a79614120e2c663216506ce3a486930e7e0b1439e419b8c2a186a0c8c3231da902b600a8087192a2c045bd818b193202b464b8e2310e61fdcb4a94e5185d062e64a8b010cba02b48188c96815b02b49488b01031a32640568087192a31e43218b7b2a8e586c64d40ad931e18cc4c7969b2d0e17ac0c68c9903160914580820f192a1b441da80ad21a106362f596872d3619c4367874f26de17e4509912b1cba5694164843d2009062e61796870ce2326c5bd81531932429c64a945f29ba5b9c0f0869508e62d54836417f8b6a2b7cb5840c38006224407286c710d23c9438880c281cf2ec42c480c28007039c0018087031a1b6407292d1031605fc6a8416ba12625ac0b590168317039c00180e50dfe150c96892912d0e4f6455386d309ba424c84383b3199d05fe0c686d901ca4b44abe96f9169d039e614800381ce2ae407286ff25a2000c55b8ce4800705fc07286ff0a86063436c92d10006352a073c0e7031a1b6407292d11a96039437f854301ce062c37b80050031062e07292d1028f351c1078b44800713743698625080e1e540a380f10006048c0c580b31f3616da0c5c335066e132c220417f81ca1bfc968845a81cf039437f8543031a1b640f880e7002a151400e817f1a86083c5a0417f8cf2496475d84072bc60ba416f8ee882b307fc0ac40e783e206340bf86d90d4202e40738b3f1a864964193838a81cf083c073417f83e2329c11c8b0482f72bb41df8ac70bea5a9c0e2819882cf42fc5b440a38e320dbc1b5825d03024302006c00d014505960068a92829f0034a41413f801a3e0a09bc00d0ecd04ae0068798824b00349a0411b801a1e42084c00d252d040600692ca81f700349534063a276039407d96f902021b4c42d863500c503ee08080e5159618d407d41018bea00740728101172e2e2c2cf8349171213240848d7b171a116401d8cf51d8904262fa801d172e04ac448886b01ca167c5c580651596197430284f91f65040607296f9021204ac0808890821317d400e8cd3154e041487e40638bea007422488910fde4afc031410196220414a6b40fbadf219744a240f1841a19ea06dc3bd1731032639280c786f20362042d22b0e1101be2a380ec8097036403780c7003a0de49da8d390c66036c04280c90662012a064c3790706054c9da86330226467c06440db818e0074764841f10a6474c8ef8553088d012e4af804a8193074459d40c7819240f406388528097044c17a804b182d03264d586fd19b501be037895b003a0216487834a80df036c0788085171a00740378c40810b03ec0648bb50e920212064c0fb0e92032462f80858ce60212064c38301f603240f08e251a5d032607d92bf0fda4a940648d2e80df38940f0806f257d03ee07d8c890cb639fc618899102020424a9886331cea1b6465040fb820203ec5b596f915e503ee080871301f60a7408480d50dde0d5c9da8df90d360c9c2f68235060a3a82084c1010e2603ec1d486fb11221fbc89492be820303941c180d081f72e6c32d85f501f60ea437d8e751122081c43586350f7903ee5cd865b12722ecc73a863322d103c60788ec881f32cac1078d1281e3243c0438cd481b716c4ac7801d0e921bdc8c4833112be0aec17a8c13009634da063c5e5280a4e2ca4640c3818e350437480c319ba531469a40d981b2031e5dd80db1a761bdc502808701fa054c0638d1881b72cf410796f90186337431b92911a7d030e06d80c31a82192437f889101e234ec9588bba81e3030c2078018818703c469d80f9018654fc68c40f981f201ac557404d840a190402681eb1ce503e659e80f11a7634fc32081e71c4621cc3ea8e17183208cc1478921194903c60438d3481d304145f640db955e152c06ccd411c8234d2061cbbb03d613bc50280d901861c640a98165155e58e4b0a8cdc81b32eec6a096fb018f566455740c3ab6233741df864702fe041455740a18e3a1c841cb939a8137064c65b40999c2208ac6f1409783aa19c4b3d408d9a86081460d408b893e4ad203ac6df1f89015e32d906c806f2ad401b8a87004e021c55d8057099201d4045845503324afc3f9886f0fd2291432e8e2302265a6c33882352bf2) (q (ReplayFast.packedGroup 6 0x16c6bc8095022a359204ac05b1af2252c02080090e3a1a64349843d012a51b414281a906690256020800908720b9202dc0090e3a1a4c02d8de70452088c6db8a3b1b91016e004871d00b61a4a036c73b050e08ba02dc22b013501668118082808301b402d8059003a048c210843100821324702406d80b20074091806d0231016e02d805880db10d4085405b8da61b3c16c405980b235d404a801d00da1b44369805911d200246b38d63044e35e202cc0090da21b4c02c805b012a378c04c8e00812b1474016405b803a10b401680590a3a384202cc0590083007436886d307ce010202cc01d008200b436786d300b2381c08c85b90ac9016636886d3003a107402c84c900b63bcc05b80951b8102de3689076812b00241128de080b700246f086d10da60e9ca7f82251b81016636786d3003a108c2b28e10805b1ac435a805b0a6e0164016801d00b6031405b8094818b031401680590da21b4c04cc3a529fe0262062c05b005a007402c80091bc610d46f3405b805a046436887210d9e1b4c1fb805b07ce11e4264931502f1026611582251b8d016e016805900b60074216841700121c7404c86931c12026e10f82251ba228ec6e340998012379a02dc0091bba08ac701402d8252016408c8009013204d4004871d0d2610fc21e84d3081e38cc096802d1bba377c6ed839f092a063c1fc8829252a20ec02d80cd018a36a404d816902be374c6c38da106064cfa02dc18f00b6002473c811d1ba60b4cad2402d80b6033c09c84950456380c6fe93d5031e099401641398456382204cc6b10d6a14dc35886b50a76002402c8099026b37941158e12825b0b3c9bf936a8133046402c809900121c7408c869309a6016439086d3025a36c46f393e90f96087c6e8412d80b2002438e81190d26134c4a5822b1b521f2c08a8dc8813310e400480992e1a08ac6ee4099801228fc04c412980b200246ec822b1bed016635886b500b214ec02c81191c6610f4091c0090e3a1a4c3388d790da21b3c31740599aee00246b381190e3a1b3c36980591aea14946b78061092a048c2b2840f09a610fc3498d791ada252c9ea936b106235ac132818f0256034c6b081930f55048e36886d3099e132400e83e700db01b46bc40598012359c36786d300b2357407795bd22da356c6b182531d2a04d4267801c824300246e6821f1bb50476004818f027e04241328dc882330024172410b8e421c7400e80b70216014c02c8202818b002406780c51afd045600482230442359a085c6d10da610e43c5404180da010205bc4350856380a04ace01085a3842036c06d1bfe35ba036c415084635b2031c6d10d6e1c843678de91bea3db404a402d906204aa004c009016e1adc03686b1022a0b9c1c4810b0246018c359871d0d9e1b4ca2786310816149429885d1005a32f208ac00906ee35a405b800906760df41bb810b024201b403186b30d6204542928630822b36ac36786d31be62fe409c95bd006e04540ef410b80da02dc00480630d621adc17583772dbd01b605b81fd057200241b382890d9e01b41bb838905a6042c6fe8db11b36060408c8037023a000c94688970f861f4c0a58230823304b46bc410b816e01b4169800907121b4436780e5006e07cc7c78da71b1e04b46b1406d816e37dc07286d10d9e07cc03640b7a2de018a04ac91701aa2c32032c1d7041e53a2031c06300131b3c36881f31c9e288c17e800900ca037c0718dab025a04e46c98df313ba148483a40658d665bac14b40638d9e1b440f9829300c61ac435b87210da6019404a8113006e3e3c6b18db31b72016c98583771b4e0bbc6dd813302720484091826f1b0a370c0e495bd0a4214949f48dbd22ca37146df8cf7137e059430c83351c1d025603180650da203940f980631c8d019636786d103e60be46b48db904360002031d35504ee1b44369821504220084019811100c6358c6b4800905a64c2c6af8fb91ac1018e03280e500c5019636886cf1f1e00dc7278db91b0a04cc094838905a63632031c2770da237dc6e382d32616241c004402986564dda00ec0291c820072015c9fb247205da00ec01d031a00a200ecce10056042c0318acb003a01940e840638052074c014801d00ca042c31d819f1d4500ae0e98028803b018c00e81f10055018e04a8b1d00c62e5a015c0950056084c5fe402b812a1c641098029172e061c0154095816e025456540b7812a02dc08c40778e3201dc0f59116823300a40e9810b0e322bb414e913b222e01da04ac02929ca018c01481d3021604641b3809503090466014874f0d9e47345bb40638052074c0858e2310e61fdc0f39695056e02dc03193fd1855018e31d8062816f5394014406381963cbc09981188057074c0854029846e042c00e802900c600ac17b80d5016e1ad436986b705760f9c0a481f9047608e4588423b80560f04b7a423980ca2fcc5c58cc90b1654e20fcc3231221052601582bb00ca2fc45878b89136654e209bc32306320c5c8a7814d0479018e014823700c604dc58a40638216018c08c413780062244072810b041e38ec031802681d707f4104402999c603ac1918029202e3342014cce3010e042c5ca8b1b03da19740148cdb00ca16244f6903a81d72c6c624813701d605240f8801882932e540148cdb021619740f6906d0b12334497f8ce2826f) (ReplayFast.packedGroup 6 0x2eac56a813b1e362e7a015c0a1003a2a845c0801f8366004c44787f911221fbc00f86d7007600ac6068c85015900ee009889b103e223c3fc88910fde29a47b18a85293e561410c961c805706cc00988910fde029c07491ff17b2163461f803b1809007e0d98c23157a321c6934013a052203a006cc2301062782005c01303a6007c0058c9f0016007c5408041003a01ac0068be500262df4179804d0bf2328200fd3fd00250036009892100163274009807b0026002c020801d15022df4056854700c60252005c00b0026017c0058013031a2edc56880090026002c3a780c901b20614195948516d5002e009800b0056022c006800b003e004c02387510abe02642cb404780b6004a006c00b0056004c00681d30116011c689400d801600ac00f800d1821011e0098751008e016400f400b8016004c0c6807700261d4403081ed0cba011c042806d0ac6007403789491a2901b6023801f00c219740f680130ea201dc042870f0d9a01b405b87f70e360314037801d2c22133cb09895d0d4a47244c99388818b388c68a40b780260adc08292451811021600488730fee4afc15b948514e501de009875100c207b432e801f0abe01b403b807b8dd259c203bc0130abe4dbc0428c150d761764796850d02060ee4ae282b680db0264a51400b80c2011c00f870f0cba07b4036800b00261d3c0ff85df009101b6277810503a9018659b8e41002501668ff85590131011e00980c7147a011c2ef8198808f5394009400d865a27c400a8aa923fe04143f687ef05b646f440d91fb1da20dac1b6827103061264069800c805700ac59c81d300250106ad880128057004c0f2828f005603644fd94e500f500ae00986e9066237e4661807a8027004c00fc1b301b1004e00f8725002600ac05a8c130082317c02393991a6d011e020969b0ce217acb214041801200ac39280b52c4a34ba015c009003e004c06a962500562bcc8538ad08057007c050801300c200ac5ac8b7d0c8a0a3c0f3804700b100ae0308013003e0aec2fa80a101aa01043aa86d72df207b4a778643005600749488ca080c3002400f80a100260354b12875517aa30c45b594e32946150c04c4013803e000c44d881f111e46f444b88751122200c07282b90dae028405b806d1606240c579913325d6005ca5e818304ce034c24c806102361f6441d8013039605143b9406d803e000c05b8725016a01dc036888f237a2244072870f0142083c3308b6b16fa480c89994bd0e0e081a05bc00900da007c392962502a602d407c80b7041e2ed4acc8aaa816f0024b128b3680db01b405b8009003e0c8c42d820f166d02de03680a1003e02dc581866116f902de00f806d0dae02dc579888115a102de00f806d0006226c40f866124462daa036c72501fe007c001806d00ef22443f78b3918be5a545da406d80121c94191831f01fa216c69740618656597418486ab05460a840a287bb2502219407d81250cd2018430f4057a5a2226c40f888f237a224440185e1232244cca5e92eb002e062413680d309321f62023d2d11122200ca0f806d2d3d007e6998b3b009631845dc80b71a7207b4023801f00ae33f2025c0092c49011e004801f2a7658945dc8c61053a007cb06953b016e34e45008b3b03da031400e804b0aba0ac43f687ef237a1fe4952881b019a305c03b92230226328c3ac81b9213a4294881804709a2082a066c6df066642ac445872b212e0b02062cbb9016e34e459d81ed18c2007c67e865b077a191c6ca40b781ee02d62f281dc814300247e9401f80123f4c59d8bb90142318400f85df1945028600496251a65007e00480d92a5e02d406c8bb90096318407b80a11a722cec545871903da328c95f87f30fde21bc40d8949003e044a05acbb90096103c68b8037016a02dc59d8087061a34e205bc1530143002406c8bb92a5e255c8cf8c61064a2cec14e8ca3014207c469c865d289102865dc8c61053a2cec60b83290715026e004948481330cb43f687ef237a206c29c8ed0812f0efc00e409583a6327a045c1d3182501ee0e98c5e80db198c86f406383d603b202fc1d31769016e0e98d2e80b34b4444d881f25de5874b70404199f6249c32e8b20803f5b0c37593d9003e4962017c0d30cd221f4432812b029e017c15e402d8366291c2a48b34801300bc020802d00121c7434c869309e23bbc269806c805f016401781211ad50166020802d00121c7435a86990d26134c02c904f0b5e1eaa02cc00900823bbc38e86930d321adc02c8721063200bc016805b23aa41e41cb809480b70104004871d0d32134c01786d11e2a4eec0224059805a016403d80410d661c7402d855b099e07a483e405b805a01642be86b100b61ad4031853d02b6067403d804100123f640e740638082155c02c802d0366156a02cc05900f6010401680090e3a1a6434984d30502022a02cc6b30cb100be031805900820464269805b0d661ac438e86b502fe5afc10b802f05060cd2031c0590082046426784d3005a127c2c780090e421c74349828500da278c0cb83970142018a04ac6d10d9e245c0688b0c80b3002438e8693012e00b408c849f0082133c269806d050a198c2c780090da21adc390871d0d9e415418b8059129603944d8808b1f1e07346d38d9d1b6e36d46dd836924fd01666e386d10d9e3e3c0d9805880b7)))) (q (q (ReplayFast.packedGroup 6 0x40c027888f113646f440f802d227a019c83a81a706da005c00f40678b1e14842de92351f86291a016c543005a423c2e6404f8eaa133c03393810a86239402740d180ca17d444888b3000600ac06a84cf25221d540d9957102d6019c2a185cd2702163c5608a892469019e001918a802f06cc00b402f8fde38ec0f694a301ca18dc95f8bda802f003c90880650bea1b1c00b802b11f6002c6319328802f01942fa80e52df22bf45758731031618d439c8b08801f019c363800f0c6a009c068801715922de40178b8281a31b1c5d28ad9179a00be9c095411126034a00bc065002e00bc7db896b2abe0ee40d3858f2672070c5b88b5f01ca44ca017c5f5003a00ac321854b077a000c99c91c51122223c5b88803237a04c200bc065159a2d9c5d0832b0309003e0338065001e2de45b38ba50656005c00e864301a1005e19584cf0c8a01d2007c065001e005c0568f190782007499c92911705005e38780650d8e005c40d881d103e21a4449803100062da40178b56801f2dd45d887130782163499c869f179a0b74007401780ca035c07280171e4a163456740d78e1e17d4015929101ae2da45a98b710b1a532a06bd2eb05123bba00bc06501ca000c7928891111e163443591bd02ce24cc19594bd25d6005c899807509320a441468183099e040400e8865038219a2033c65b0cba2b3432e80650576000c44791bd01ca1d542648ac715922b6489989c92979019602580650e32035a032c0d90cb6012c06a80031136207c07285f5041e0c8c18f806700162c8c5828331028e0194193834f069a0dac1af89f929d90196191831f0006224442582a5135a0c5c09b8151029a090c1228065002a27e4ad581fa80cf012c0338ee081b3012c06a80031122039410786c71e4a21a4388800b13ca2d12069c3b9077a46dc00e8e4500150346968889b103e55ec5664075a20249d40d3960a800f38949e5800700e301c405a404f81ba26e2017c32d0db60a7c02780d10ffa11141608f3f01a601d4445880104e2202440188b7103649349758499005d034e36d80d10ffa111444986fb027a036400596f301a6111206cc56901a70884a5a40d1865a201445a80d1060e49342b4800a809f0cb4027800b01a6201445a83070ad24932069c04f00160a7c36d87170d8e224c3fe86fb088a184c30b88790ad601d2027c29f065a1b6c2b380d111261ff481486fb088a0b0430b919900ea04bc02740d1865a201445a83072d3e49346c8813d046a163c33191f2819f06cc0618f072df6081a05bc6bf016d03361dd801c819335140668bc70192012c6a240c998de03241b38c7511962d22066c095196103266148d44818f398c2b78eea818b4bc40054043925e002a004c009008502de004852e814f002491340998012463a04ac00911a5022e0048e80810b0024315407b8012596203bc009269901be004914080db00244194069801251a2031c00901e90186004885a80bf0024aac405d8012536a02dc009259901660048722809b00243624047865e4832020c02b0dee08da015c01301aa007432180a10dee00ac15d83e7009a4b44448884b00820efc78c81bb00b2002a020c01d0026190c015804700121bdc00e80130c860134968888f0ff222443f7802b05760f9c05082fb0366010406a832d00b6036c89a962506b9016e19686d7293e50940f7899b0ee230f47e3404d8056004c15d83e70366035400e86430afe1bfc448804d17625be459a404d8fde3ca46038a9d23fe2e92023c1b316ae303caa38ae08083004c06a8047009a0aec8438f770081013600e8013014202b41df854501aa011c497804d0c861bdc15d83e706fe324402cc92f05f63fac1ae8bd32269013636b86db17dd011e00e80130c860284005802b036602b42a281bb10a22264a3191a317dd00ae00980d50056043c08682bb0083002423683eb27723dc42f89625234d00ae009909301a9007e5f18b7929462bfa009c0a10026329c0508013003e007431086f700d20d74586855105f62a142a5913c8027007c009862118361b6c050802b259248b444888030fde007c00986ed009a010402387ff03424e3c29892e0808f1bb429086731c5101060238040809b00243a48158808f4ed400484dd1ff61bb4023891f09ce25b42f9810d136e2ca409e90010091011e00484dd1ff6011c37686c1009a15047c98f9129e21204329865920e2058c0b48313034a07da026c00909ba3fec71f86ed0b6616d402694851f961ccc279404d80121b048389121009a53c4aae8fc923a61c7c0b881ad1d41013608181aa808f002437684dd27b205748c28fcb0d01010600486ed09ba1ffc28681a102ae14ec08683a504025bfc36296ab00ba076cb61402b8026188400f4013803a01040098bc9169600ac2a58abc80570794984401380820cb402380b905364b2400992311fe64eac447889b024e1fe401540478012010419680a10dee007c00e962505f60d740238cef004e152c2e2404795aa2bdc520829b0a9655548168c708083308c60d8009003a2b94b128b5d17b226ec2a58a68807755ec5a5402b9fe60a6c36d82c3103e48c48df832d115e4ebcb0e849904ce060c0698fd70211007e0d980a1003a2a8400f8bc901420074550801f16ba028400e8aa1003e06cc009888f237a2244425802b24623b440d3858f0172) (q (ReplayFast.packedGroup 6 0x2a4085819726a102a607e83230182037c07080a9064604dc48993e6826f244c18d40c18182189c0ca8a07001503f60d781b481eb03d407e8108826b03b4005410b81ee042a066c58d022a033428140d98bb203640cf413180ca079402f412f80d63a2a096cf171e1239b203ec6c900f901be2c5806e80071bd400140438e1e1c44021801082570404085401d882e0072094c4290039049e219801c824b108c00e406b80d60072091c64100390486323801c823b109c00e411b882a007208cc42d003904562a3801c8227159c8e0400b8b06002a085c585001504262c3800a8203116400540ff88ba002a07ec45f001503ee2cd800a81f3166400540f782aa002a07ac4eb001503c6276800a81db139400540eb8dc248a2074c1d31c71039e0d98eb681cb1d5496040dd8366349a06dc0db0002197400740db83663adc046865f001d036638c952281af00ac8f0808c819302e402489dd20d9000600080c8806f000401b40d58002076201ec0010079034e0008ed681a3000408940cf80023e3a061c00124dd02ee00091e6816b000448b40ab80025982053c0012d250276000894e8133000461c409180022c9a046c001174501d60008c8e80df0004682406d80022e12034c00116e5019e0008b6080cb00045d7405f80022cca02dc0011685015e0008b0a809b00045a840478002246a022c001197101060008d0e8077000463b402d800234b2015c00118a1007e0008afa8033000462c40138002261a008c001179d003e0008ad6801b5904005400789be002a001c2a5009900060038003036600440078001179218b400640018026001c0008011001e006400f8c6d178a0a74199838b00430284657401f8032004c0038001001e44e49cc889117ea2dba00cc00700060004008800f16ba2f645628c210c7e591a009c007000606cc0008011001e2d2c7108b46800f5ae4003800383661bdc00193cb0bca006405a8da500d1000e050800311221fbc0d9800f0042007c009802c8043003c05080031136207c44b87d311221fbc07280010dee2dbc57b8c352a9e55ec147822d053203aa009c0031136207c44887ef01ca003c9118ad51216004a00dcd0b189e2c945cf85df191900060d980010dee4f2c03840018036004437b800100ba07cc17a802126ce3af2010c00100ba1bdc00d82f503e6004401086c30d7a01bc75e402186463cac18b400180ba006c3ae832300c2004400786f705ea0234000401b86460184191831f054a115400886f700564d9c0108155139a25bc193803b0b1e006c9f982fd1d79008600880210056090c191831f08aa1bdc02080472a5a054c02293670139011e020802b048a0a9404c403b8006226c40f800f0bfe00ea020c01108aa1bdc01f8021005617c435f8243048a0c8c18f82a500720f6c0a98041135a01161a78335018640bc4644041802200ac1229367054a115437b8ec32c9500ae001889b103e224442c800f08aa0a940108323063a0c5c09e815102aa0c9c00580410cc6195432b915f0d7e11341ed88b1165e55ec056402194de00ac15284550dee004419180210be6179cb258a6f00560a940088323004217cc2f384550dee07cc18f8047008a00fc3ed4047808e00842f985f10d7e0c8c537802b08aa1bdc030831f054a004400e8657250e0c740aa855b28ba408417e8a611be1011e01086b90d7e29bc01582a508aa0c8c331805f064e0102010c32314de00ac22a86f7054a004402380210bce015c33182090081015e537802b054a004419180470042179c22a86f703e61954b25804580423b0c4fe93f30089011e537802b054a011c32a82450131011e1918a6f0056115418f82a50cc60104193806d03210106001889b103e003c1ee803b807632ca009d2bf03c6015a008c01105ae003c16e8012802300441528628805f5a6c33887552dc64b02008c02f0bd60b5c4c586f3009a010402780110bd65bfc379804d015602ec120820d01e212f4023852c809f19c43aa84c92582145c02d921e8083000c44887ef001e005405c89dd056e0414558402f8bd601a44c5802f05ae2324067402f8bd601a4379804d05ae17ac85c96870eaa0244b5a402d96965a545e4401f801e2c1cb4a8b80800f179437b80f700824e2c003400f8142003a00bc5810015003e00780650092003c068802f0171003e00784c9005a005c02790a7003e019c564404f801e007ca0685a3002e00b406887ef288a2b6200bc00f003e503426480651a120394068886b0cba013c00b406781ca019a00bc0d1005a1c4c007801f281a168c0728e3b240613240328d09002e007442585f51d8a002c07381bb0316019e1958074805b003c00f940d0b4613240328d09002e0394068886b0bea00b432e8e3b16ea3c9403381671d8a16240054067a81a132468480e5009f54d47fb8d00805b50342648d0902f62bc431a953523963fdc2a88f0d204a44ba007c017003a007c07280d110d60194016800f1c7600bc0bd8aef02ce070431a8af8805f1fbca22402d925e00b200bc01f00ca005c497890f005b1bbc0534017802e155c5fd4017a522007c001889b103e0344032800f005e005cb0b81a7036206dc1b7836d051223d43d592ce802f034400b8afe803f03443f780650bea1bdc01580d5099e4a443aa82bb05f606cc1ae800f2ae205ac0178a6d037e) (ReplayFast.packedGroup 6 0x1ba4000404d8e9e0002025c0a10159011e0508c8c808b0284542404381422fa2020c0a1160d00fe0508a34807b0284584403b814232ca01cc0a1186900de0508c3680670004ad88fed006e00cc7ea4037807e006471e803700aa08a47d64037800a1e2a019c1191c7900c605082f2805f150c3828000805b02841798024805700aca5691108057087410d8f10803b007405c4029881a001491240259c5e000200fd0d70001007672080008033074c000401780a64a2200ad5b10001004e8678e910232431a008c11902363be2007d193003a3c42006c00d001e004400a8119002639a200ad17b0ade415a008c127023a031a007c00f024e0474778400f9e1e04648bf400d825a02240948046801701ac1194001800a0002003c007002d0006017800102a6002c007800d00960062006c00f004a0032007c0010171003600080b90366013c005800102a6404c01780d4800302540004009820211fa000c0450002002400581b3001e0044809802f02a61c3c434881b244601a2004c0010012054c017800d20d900260008153007200bc005801900f200da000c00100be06cc000802d00ca021c02280090032029c4654001808a404c01780010016005404684c9003e162401e80f91e360584095401f836600440348043006600a200ac1b30029000604380010eaa011401c81b3005e015c3f987ed0fee1fbc43791bd254a206c020803b0e1e00c4004802b0992017400f4041810e0004389803100820cacb5492eb034e0a2402680911e36599c072404d83da05f2020c08700021d540d98041009a132402e405780ae00949624057808a021c0008039036600bc01d8009003e07b402b82b110e60fc202bc7eb103e021c387800103da51fc03e8105020e163414780a28077002401d404580da002c04c80ad0072016c0438755000201142c680750992015c0f692bf0fe621bc02ece5d02da0342022c05b036601143879013005e1c6c3fb80870002002c04c944500d9016e005809903660114387806d202600bc0a9871b0fee016ca22800080b7404c005802f0366011438781530e361fdc04c811700d900e602d80570366016c022870f00da02b41dc9013005e017400580992d2a1fdc018871b00ea1624263803880b706cc005805b003200b4032829d06560e2c02f405b8366002c06183b9202600bc02d806900220cac007805d00ce1634a8e4067811a019c073800080cf023426384830102002c0d9800f002201a4195957b2bee5162014c32b00521cb40d3960b0171017604b82370001016e00583b9005e016ca02800103e6025c1e0805d006e0bf40828fab00160184948816f01a2188c06b405d805e054c064405b83c2183c067404f8016030a01ec06102a500be01e865f005e06cc05d80db009a179400596b9174e182c00f80572d36283c0f081c501a100f601780bb0bca06cc020809101b6002cb5c860b01a601d40f0805c805f00bc07380010cba016a017c06f05fe06cc01e80e70002197402f804d1a123604080802f022a00da017c4db0002025c17f87190e2a00bc06885d90dba019c357402f8de25a6c0178241009e01da037c0e700021974005801e80cf0a7406d403d8142039c000865d00ae036c02d81b3009a002c00f8557047e00f483d405da33609344fd404b826241b201cc10108f50016af280390009011e83491af0ade468201fce3d1fda04947ed40398072579411b4039922a5794002c1b3019e07cca1d95e5000a0bd4004835d016a42f2009cf030ade3c3a002c01303a6004c00283d9046d001600280131cfa0c940744005800a043c002801307ca53c2002c013046e137400988630aa6001482d83d9007e525a009c0130aaa4902009c03902060004004810d021e004c684912f2122252c0238b930139004e01c810f021a002405d804b1cfa0f241dc8013225d012e05082fd006e033c0f9812e802700044a580130156365404e40398072576c26e8513077257ec84980090002197405c804903da3654314862e8073576c849805a802b00442c680db002a012c01985a90cc6036c0218061014201b42d091d08067004436e86df01a218a40334015802a025403640158656012c034400d83c23894067400b83660034038800981160004025800900de002c38880151c6e02e200ac0150096000404580390171002601980d1009600240a9800b0e2200040e8808a8067012c004801502a6002c388808b0002197416e8097019e04848f8400980ba012c04d81b3001a13747fd807f0d12002487b91b90066408203fcffb09e640840a090c880df054c037814300fd022e025805a80ff0c8c07b8007220e0c8c07b80f503ea2704aca4009864654d487b89b7028200240fa40398cba002c388858903da40ec012c105006d00560258014801703dc005400d92ce0092005c1b3001601fc05280af016202cc012810b012a278a005c32300b206cc0068095015207d407a800b0d8603c418c831d007209fc885400b8646030407a81f5001604242dd85c3020205d40b989fd011e23f401c962901de022c242803681831afc3608ef7021102a607d8134801b0c8c02c81b30152003407f810b021212b48f740a98646090c18e831b0d823f3a006c0f5064607d4054817313fa23f47e58039063a003407880ef0346042401b865100c6147c12484848153))) (q (ReplayFast.packedGroup 5 0x4fdc3f987f50e3221bc42884ff0d5207ac30140118006007457c812129cd003e00e80031aa200245a381e5051e27ec00b8c6c800f01340034005800a2a8a006c0051661002e0028d2280130004002804d0006007400481eb0096026c01b92bf0fe621bc00a80970242258c01e4009800600040104003800a003400e8003005a013c0d9801916962af406e803b0106041414782b70fe61f4c6a3805b0246002a001c019005a000c00e800d002200241958013020a003a009c04d0045003e001801d001a0044004832b064e013c00786dd0e4a00bc009881b11661ca42c7801f056e1fd4428942d018a2bdc97681a700923c6c02d80cd0035007e001801d001a0044004832b03ca5a9c191806111b9004e00e87ef10960adca1681e5018a5a9a004c00f0dba024c395828f116622d452087ef10ee041415982b70d56089c896400380320134006801d00ba004400f8043008a041415b87f510a2013c0f9800f005e50b402c8013061e001433b942d089e4ecc0018067013e0024023858d286d004e002804d0c22004c7d895c71631004e308867701da004a00fc00f001a007414d8205127a007c1998019002e00e200fc00f0536081449e80eb0ff61fbcaa48019008100460028011001a005c00c8c5680230014025800f0dba003400e817700321ee2006c04d000a0034025801f001e007436e81eb02ee1c3c04d80050c76012c57880110331007e026800d003a026c0d98005166a221c62d400d803a007c0d98105001a291c026865d23c2008e04d8198801b005c00786dd003a007c08281eb033200340bb87f32a1a00fa00fc01d002a18ec2ec80970e6d005e191801e8023032c797813301b1003e016804d0c22198c3498017001e4d9c00880b70ca9005e00a805f0cc6184400b804d0d261a4407191050e4e01940cd4017809a047c348401380f60092008c2d30049003e1668024801b01cc01340078136539c0f68105038d000e00180150066005c00a8007001e0142003c02500620054006800300661464008800728be06f2008c2c90109003602a8003809a0094034805300660054008802500660054026806d0a3a000c28c840d017e01ec05e94950a4a01a4018800d0d820bbc04d8056801b00940018005081a02fc03d806900c645b4003c02b0025000e7c8803500460ec41d283af006204440148003000e02f4089800c80db003c02880118a1600646c1400f8022003a028ceed230204948b94017a44a014400b401b8142006a000c18d000101a60508a6480cf028496e406581424f8a02fc0f300010176050883480b753140004057814215b202ad36f0001014e90e8000809f) (q (ReplayFast.packedGroup 1 0x1c00280090006001c005801d024201ac065800c800f06cc001800f012e00440908a43003a19740034011801e025c00e8115020a005c008829d258a) (ReplayFast.packedGroup 0 0x5400c80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37603 : (runProg 6 (evenMask 217) (s37603,get4 s37603 0) p37603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h64 h68 h76 h78 h84 h86 h90 h107 h110 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R Z7200 u116 116),(R u1 Z3 1)⟩,⟨(R u20 Z919 20),Z4644,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1791 u43 43),Z5456,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2584,Z6614,Z2584,Z2584⟩⟩,⟨⟨Z247,Z3825,(R (R Z7451 u28 28) u116 116),Z247⟩,⟨(R u71 Z1171 71),(R Z4830 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5593,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u117 Z2862 117),(R Z6790 u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z436,(R Z4215 u86 86),Z7613,Z436⟩,⟨Z1459,(R Z5237 u86 86),Z1459,Z1459⟩,⟨Z2161,(R Z5732 u48 48),Z2161,Z2161⟩,⟨Z3107,(R Z6868 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z713 7),Z4403,(R Z7810 u116 116),(R u7 Z713 7)⟩,⟨Z1642,(R Z5346 u90 90),Z1642,Z1642⟩,⟨(R (R Z2342 u110 110) u125 125),Z6102,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3359,(R Z7032 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3620,Z7265,(R u65 Z22 65)⟩,⟨(R u20 Z977 20),Z4691,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1827,Z5494,Z1827,Z1827⟩,⟨Z2651,(R Z6723 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z3873,Z7494,(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),(R Z4862 u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2013 71),Z5627,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),(R Z6811 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4254 u90 90),(R Z7676 u116 116),(R u107 Z535 107)⟩,⟨(R u126 Z1530 126),(R Z5260 u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2222 107),(R Z5773 u48 48),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3206 126),Z6887,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4467,(R Z7835 u116 116),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5368 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2432 107),Z6250,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3417,Z7074,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,Z7314,(R u1 Z39 1)⟩,⟨(R u117 Z1062 117),(R (R Z4778 u76 76) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1865 u116 116),Z5524,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u20 Z2676 20),(R Z6745 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3986 u76 76) u90 90),(R Z7527 u28 28),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R Z4897 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u120 Z2062 120),Z5657,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2962 121),(R Z6832 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z618,(R (R Z4288 u48 48) u90 90),(R Z7741 u28 28),Z618⟩,⟨Z1583,(R (R Z5293 u48 48) u86 86),Z1583,Z1583⟩,⟨(R u107 Z2241 107),Z5837,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3260 u125 125),Z6918,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u1 Z814 1),Z4507,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R (R Z5401 u48 48) u90 90),Z1729,Z1729⟩,⟨Z2489,Z6382,Z2489,Z2489⟩,⟨Z3470,(R Z7126 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3753,Z7384,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4799 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1919,Z5564,Z1919,Z1919⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6770 u68 68),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4030 u76 76),(R Z7588 u28 28),(R u71 Z369 71)⟩,⟨Z1385,(R Z5212 u86 86),Z1385,Z1385⟩,⟨(R u121 Z2117 121),(R Z5688 u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),(R Z6851 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4347,(R (R Z7766 u28 28) u116 116),(R u78 Z681 78)⟩,⟨Z1603,(R Z5325 u90 90),Z1603,Z1603⟩,⟨Z2282,(R Z5970 u68 68),Z2282,Z2282⟩,⟨Z3320,(R Z6961 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z864,Z4568,Z864,Z864⟩,⟨Z1756,Z5431,Z1756,Z1756⟩,⟨(R u57 Z2522 57),Z6514,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3525,(R Z7156 u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R Z7217 u28 28),(R u1 Z7 1)⟩,⟨Z943,(R Z4651 u48 48),Z943,Z943⟩,⟨(R u107 Z1805 107),Z5465,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6646 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z286,Z3837,Z7468,Z286⟩,⟨Z1182,(R Z4837 u76 76),Z1182,Z1182⟩,⟨(R u7 Z1984 7),Z5600,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2912 120),(R Z6795 u68 68),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4227 u48 48) u86 86),Z7618,(R Z461 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5242 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2171,Z5741,Z2171,Z2171⟩,⟨Z3120,(R (R Z6872 u68 68) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z720 7),Z4419,Z7818,(R u7 Z720 7)⟩,⟨Z1649,(R Z5352 u90 90),Z1649,Z1649⟩,⟨(R u62 Z2354 62),(R Z6130 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,Z7045,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7278,(R u65 Z26 65)⟩,⟨(R u20 Z986 20),Z4704,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1831,Z5508,Z1831,Z1831⟩,⟨Z2658,(R Z6727 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z3877,Z7500,(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z4876 u48 48) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),(R Z5633 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R Z6815 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z548,(R Z4263 u90 90),(R (R Z7695 u28 28) u116 116),Z548⟩,⟨Z1554,(R Z5267 u86 86),Z1554,Z1554⟩,⟨(R u107 Z2226 107),Z5781,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3232 u64 64),(R Z6891 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z779 u14 14),Z4482,(R Z7840 u116 116),(R Z779 u14 14)⟩,⟨(R u65 Z1694 65),(R (R Z5375 u48 48) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2437,Z6306,Z2437,Z2437⟩,⟨Z3425,(R Z7080 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7337,(R u1 Z44 1)⟩,⟨Z1077,(R (R Z4784 u76 76) u90 90),Z1077,Z1077⟩,⟨(R (R Z1869 u68 68) u116 116),Z5530,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u20 Z2686 20),(R Z6751 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3996 u76 76),Z7547,(R u7 Z337 7)⟩,⟨Z1369,(R (R Z5195 u86 86) u90 90),Z1369,Z1369⟩,⟨(R u120 Z2070 120),Z5664,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6837 u68 68) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4295 u90 90),(R Z7750 u28 28),(R Z624 u14 14)⟩,⟨Z1588,(R Z5301 u86 86),Z1588,Z1588⟩,⟨Z2258,(R Z5845 u48 48),Z2258,Z2258⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6925,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4512,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1740,(R Z5407 u90 90),Z1740,Z1740⟩,⟨Z2499,Z6406,Z2499,Z2499⟩,⟨Z3500,(R Z7132 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3763,(R Z7390 u116 116),(R u20 Z158 20)⟩,⟨(R u7 Z1141 7),(R Z4807 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R Z5570 u48 48),Z1931,Z1931⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6774 u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4042 u76 76),(R Z7592 u28 28),(R u1 Z389 1)⟩,⟨Z1390,(R Z5221 u86 86),Z1390,Z1390⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5696,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),(R Z6856 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4371,Z7783,(R u78 Z689 78)⟩,⟨Z1614,(R Z5330 u90 90),Z1614,Z1614⟩,⟨Z2299,(R (R Z5990 u28 28) u68 68),Z2299,Z2299⟩,⟨Z3324,(R Z6972 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u20 Z878 20),Z4582,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1760,Z5437,Z1760,Z1760⟩,⟨(R u121 Z2542 121),(R Z6534 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,(R Z7161 u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,(R Z7225 u116 116),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R Z4667 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1819,(R Z5481 u48 48),Z1819,Z1819⟩,⟨Z2613,(R Z6694 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3859,Z7475,(R u7 Z304 7)⟩,⟨Z1196,(R Z4843 u76 76),Z1196,Z1196⟩,⟨(R u7 Z1992 7),Z5607,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6801 u68 68),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4234 u86 86),(R Z7625 u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨Z1481,(R Z5248 u86 86),Z1481,Z1481⟩,⟨Z2186,(R Z5761 u48 48),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6876 u68 68) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4440,Z7823,(R u71 Z733 71)⟩,⟨Z1653,(R Z5357 u90 90),Z1653,Z1653⟩,⟨Z2415,Z6186,Z2415,Z2415⟩,⟨Z3384,Z7050,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7282,(R u65 Z30 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R (R Z4768 u76 76) u86 86) u90 90),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1836,Z5513,Z1836,Z1836⟩,⟨(R Z2663 u116 116),(R Z6734 u68 68),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3881,(R Z7512 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4883 u48 48) u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2031,Z5641,Z2031,Z2031⟩,⟨(R u121 Z2949 121),(R Z6820 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z555,(R Z4271 u90 90),(R Z7716 u116 116),Z555⟩,⟨Z1563,(R Z5272 u86 86),Z1563,Z1563⟩,⟨(R u107 Z2233 107),(R Z5818 u48 48),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3244,Z6895,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z788 78),(R Z4488 u48 48),(R Z7849 u116 116),(R u78 Z788 78)⟩,⟨(R u65 Z1701 65),(R Z5381 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2443,(R Z6342 u116 116),Z2443,Z2443⟩,⟨Z3437,Z7094,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R Z7356 u28 28),(R u65 Z69 65)⟩,⟨Z1083,(R (R Z4788 u76 76) u90 90),Z1083,Z1083⟩,⟨(R Z1894 u53 53),Z5540,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2764 117),(R Z6758 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4010 u76 76),(R Z7562 u116 116),(R u7 Z341 7)⟩,⟨Z1374,(R (R Z5200 u86 86) u90 90),Z1374,Z1374⟩,⟨Z2074,Z5670,Z2074,Z2074⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6842 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4311 u90 90),(R Z7755 u28 28),(R u78 Z631 78)⟩,⟨Z1592,(R Z5312 u86 86),Z1592,Z1592⟩,⟨(R u107 Z2269 107),Z5856,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3302 126),Z6946,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4531,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,Z5419,Z1746,Z1746⟩,⟨(R Z2503 u110 110),(R Z6442 u116 116),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3509,Z7142,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,Z7416,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4814 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1949,Z5576,Z1949,Z1949⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6781 u68 68),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4195 u86 86),(R Z7596 u28 28),(R u65 Z418 65)⟩,⟨Z1427,(R Z5225 u86 86),Z1427,Z1427⟩,⟨Z2140,Z5707,Z2140,Z2140⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6860 u68 68),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4379,(R Z7792 u116 116),(R (R u78 Z700 78) u110 110)⟩,⟨Z1633,(R Z5335 u90 90),Z1633,Z1633⟩,⟨Z2316,(R Z6006 u68 68),Z2316,Z2316⟩,⟨Z3333,Z6988,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4621 u48 48),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1764,Z5443,Z1764,Z1764⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6550 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,(R Z7170 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7252 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z971 20),Z4675,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1823,Z5487,Z1823,Z1823⟩,⟨Z2623,(R Z6717 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z3863,(R Z7481 u116 116),(R u7 Z309 7)⟩,⟨Z1235,(R Z4853 u76 76),Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z5615,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6807 u68 68),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4247 u86 86),(R Z7632 u116 116),(R Z515 u43 43)⟩,⟨(R Z1496 u125 125),(R Z5253 u86 86),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2217 107),Z5767,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 Z3191 62),(R (R Z6883 u68 68) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4448,(R Z7830 u116 116),(R u71 Z742 71)⟩,⟨Z1657,(R Z5363 u90 90),Z1657,Z1657⟩,⟨(R u107 Z2428 107),Z6218,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3390,Z7069,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7295,(R u65 Z34 65)⟩,⟨Z1028,(R (R Z4773 u76 76) u86 86),Z1028,Z1028⟩,⟨Z1845,Z5519,Z1845,Z1845⟩,⟨Z2669,(R Z6741 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z329 71),(R Z3895 u76 76),Z7518,(R u71 Z329 71)⟩,⟨Z1341,(R Z4889 u76 76),Z1341,Z1341⟩,⟨(R (R Z2055 u48 48) u56 56),Z5652,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2955 121),(R Z6825 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z564,(R Z4284 u90 90),(R Z7735 u28 28),Z564⟩,⟨Z1579,(R Z5286 u86 86),Z1579,Z1579⟩,⟨(R u107 Z2237 107),Z5826,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3256,(R Z6899 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z800 78),Z4495,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1712,(R Z5395 u90 90),Z1712,Z1712⟩,⟨Z2485,(R Z6362 u28 28),Z2485,Z2485⟩,⟨Z3446,Z7103,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7375 u116 116),Z88⟩,⟨(R Z1100 u30 30),(R (R Z4793 u76 76) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1905 117),Z5549,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6762 u68 68) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4023 u48 48) u76 76),(R Z7578 u28 28),(R u71 Z362 71)⟩,⟨Z1378,(R (R Z5207 u86 86) u90 90),Z1378,Z1378⟩,⟨Z2083,Z5682,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,Z4327,(R (R Z7761 u28 28) u116 116),Z644⟩,⟨Z1598,(R Z5319 u90 90),Z1598,Z1598⟩,⟨(R u107 Z2274 107),Z5923,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3306 126),Z6953,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4562 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,Z5425,Z1752,Z1752⟩,⟨(R u57 Z2509 57),(R Z6494 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7152,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,Z7428,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4821 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1963,Z5588,Z1963,Z1963⟩,⟨(R u120 Z2856 120),(R Z6786 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4203 u86 86),Z7605,(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5230 u86 86),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2154,(R Z5725 u48 48),Z2154,Z2154⟩,⟨(R Z3092 u64 64),(R Z6864 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4394 u48 48),(R Z7801 u116 116),(R (R u78 Z704 78) u110 110)⟩,⟨Z1638,(R Z5341 u90 90),Z1638,Z1638⟩,⟨Z2332,(R (R Z6022 u68 68) u116 116),Z2332,Z2332⟩,⟨Z3351,(R Z6998 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4630,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1787 u43 43),Z5449,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2573,Z6578,Z2573,Z2573⟩,⟨Z3572,(R Z7192 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z7202,(R u1 Z4 1)⟩,⟨(R u20 Z922 20),Z4646,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u107 Z1793 107),(R Z5457 u48 48),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2585,(R Z6622 u116 116),Z2585,Z2585⟩⟩,⟨⟨(R Z268 u14 14),Z3830,Z7455,(R Z268 u14 14)⟩,⟨(R u71 Z1172 71),(R (R Z4831 u48 48) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5596,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u117 Z2863 117),(R (R Z6791 u68 68) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z440,(R Z4221 u86 86),Z7614,Z440⟩,⟨Z1461,(R Z5239 u86 86),Z1461,Z1461⟩,⟨Z2162,(R Z5733 u48 48),Z2162,Z2162⟩,⟨Z3116,(R Z6869 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z714 7),Z4404,(R Z7813 u116 116),(R u7 Z714 7)⟩,⟨Z1643,(R Z5347 u90 90),Z1643,Z1643⟩,⟨(R (R Z2344 u110 110) u125 125),Z6110,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3372,Z7038,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7270 u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),Z4692,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1828,Z5498,Z1828,Z1828⟩,⟨Z2652,(R Z6724 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),Z3874,Z7495,(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R Z4863 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2016 71),Z5630,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),(R Z6812 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4255 u90 90),(R Z7683 u116 116),(R u107 Z538 107)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5261 u48 48) u86 86),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u107 Z2223 107),Z5774,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z6888,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4472,Z7837,(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z5371 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2433 107),Z6270,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3420,Z7075,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R Z7322 u28 28),(R u1 Z40 1)⟩,⟨(R u117 Z1064 117),(R (R Z4779 u76 76) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1866 u68 68),(R Z5525 u48 48),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2680,(R (R Z6746 u68 68) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z334,(R (R Z3988 u76 76) u90 90),(R (R Z7529 u28 28) u116 116),Z334⟩,⟨(R Z1365 u28 28),(R Z4903 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u120 Z2064 120),Z5658,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2963 121),(R Z6833 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4291 u90 90),(R (R Z7746 u28 28) u116 116),(R Z620 u14 14)⟩,⟨Z1584,(R (R Z5296 u48 48) u86 86),Z1584,Z1584⟩,⟨Z2242,(R Z5838 u48 48),Z2242,Z2242⟩,⟨(R Z3261 u125 125),Z6919,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),Z4508,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,(R (R Z5402 u48 48) u90 90),Z1734,Z1734⟩,⟨Z2490,Z6386,Z2490,Z2490⟩,⟨Z3471,(R Z7128 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,Z7385,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4800 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z5565,Z1924,Z1924⟩,⟨Z2825,(R Z6771 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),(R Z4031 u76 76),(R Z7589 u28 28),(R u71 Z370 71)⟩,⟨Z1386,(R (R Z5215 u48 48) u86 86),Z1386,Z1386⟩,⟨(R u121 Z2119 121),(R Z5691 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3045 121),(R Z6852 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4350,Z7776,(R u78 Z683 78)⟩,⟨Z1604,(R Z5326 u90 90),Z1604,Z1604⟩,⟨Z2285,(R Z5974 u68 68),Z2285,Z2285⟩,⟨Z3321,Z6964,Z3321,Z3321⟩⟩,⟨⟨(R u20 Z866 20),Z4570,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1757,Z5432,Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6518,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,Z7158,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3606,Z7220,(R u1 Z11 1)⟩,⟨Z958,(R Z4654 u48 48),Z958,Z958⟩,⟨(R u107 Z1808 107),(R Z5466 u48 48),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6658,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u78 Z288 78),Z3840,Z7470,(R u78 Z288 78)⟩,⟨(R u20 Z1183 20),(R Z4838 u76 76),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1986 7),(R Z5601 u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2913 120),(R (R Z6796 u28 28) u68 68),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4229 u86 86),Z7619,(R Z462 u14 14)⟩,⟨(R Z1472 u30 30),(R Z5245 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2177,Z5742,Z2177,Z2177⟩,⟨(R Z3121 u116 116),(R Z6873 u68 68),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4420,Z7819,(R u7 Z722 7)⟩,⟨Z1650,(R Z5353 u90 90),Z1650,Z1650⟩,⟨(R u62 Z2356 62),(R Z6162 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,Z7046,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7279,(R u65 Z27 65)⟩,⟨(R u20 Z989 20),Z4707,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1833,Z5509,Z1833,Z1833⟩,⟨Z2659,(R (R Z6729 u68 68) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z3878,Z7501,(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z4877 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),(R Z5636 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R (R Z6816 u68 68) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z550,(R Z4266 u90 90),(R Z7710 u116 116),Z550⟩,⟨Z1557,(R Z5269 u86 86),Z1557,Z1557⟩,⟨(R u107 Z2228 107),Z5782,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3233 u64 64),Z6892,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4484,Z7841,(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1695 65),(R Z5376 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2438 107),(R Z6310 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3427,(R Z7085 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z7338,(R u65 Z66 65)⟩,⟨Z1079,(R (R Z4785 u76 76) u90 90),Z1079,Z1079⟩,⟨(R (R Z1870 u68 68) u116 116),Z5531,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u117 Z2757 117),(R (R Z6754 u28 28) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z3998 u76 76),(R Z7550 u116 116),(R u7 Z338 7)⟩,⟨Z1370,(R (R Z5196 u86 86) u90 90),Z1370,Z1370⟩,⟨Z2071,(R Z5665 u48 48),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6839 u28 28) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z625,(R Z4296 u90 90),(R (R Z7752 u28 28) u116 116),Z625⟩,⟨Z1589,(R Z5302 u86 86),Z1589,Z1589⟩,⟨Z2262,(R Z5846 u48 48),Z2262,Z2262⟩,⟨(R u126 Z3293 126),Z6926,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z828 1),Z4523,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1741,(R Z5410 u90 90),Z1741,Z1741⟩,⟨Z2500,(R Z6410 u28 28),Z2500,Z2500⟩,⟨Z3501,(R Z7134 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3776,(R Z7393 u116 116),(R u20 Z161 20)⟩,⟨(R u7 Z1143 7),(R Z4811 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R Z5571 u48 48),Z1937,Z1937⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6775 u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4044 u76 76),(R Z7593 u28 28),(R u1 Z392 1)⟩,⟨Z1391,(R Z5222 u86 86),Z1391,Z1391⟩,⟨(R u121 Z2126 121),Z5697,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),(R Z6857 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4372,Z7784,(R u78 Z690 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5332 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2302,(R Z5994 u68 68),Z2302,Z2302⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z879 20),Z4583,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1761,Z5438,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6538 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,Z7162,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,Z7240,(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z4670 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1820,Z5482,Z1820,Z1820⟩,⟨Z2617,(R Z6702 u116 116),Z2617,Z2617⟩⟩,⟨⟨(R u7 Z305 7),Z3860,Z7476,(R u7 Z305 7)⟩,⟨(R u120 Z1217 120),(R Z4844 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1993 7),(R Z5610 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z6804 u68 68) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z493,(R Z4235 u86 86),(R Z7628 u116 116),Z493⟩,⟨Z1484,(R Z5250 u86 86),Z1484,Z1484⟩,⟨(R Z2187 u110 110),Z5762,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6879 u68 68) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4442 u48 48),(R Z7825 u116 116),(R u71 Z736 71)⟩,⟨Z1654,(R Z5358 u90 90),Z1654,Z1654⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z6194 u28 28),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,⟨Z3385,(R Z7051 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7285 u116 116),(R u65 Z31 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4770 u76 76) u86 86),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1837,(R Z5514 u48 48),Z1837,Z1837⟩,⟨(R Z2664 u116 116),(R Z6735 u68 68),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3882,Z7513,(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4884 u48 48) u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2052 u48 48),Z5642,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2951 121),(R Z6822 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z557,(R Z4273 u90 90),(R Z7721 u116 116),Z557⟩,⟨Z1566,(R Z5275 u86 86),Z1566,Z1566⟩,⟨(R u107 Z2234 107),(R Z5821 u48 48),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3245,Z6896,Z3245,Z3245⟩⟩,⟨⟨Z794,Z4490,(R Z7852 u116 116),Z794⟩,⟨(R u65 Z1703 65),(R (R Z5390 u48 48) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2444 107),Z6350,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3441,Z7096,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R (R Z7360 u28 28) u116 116),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z4789 u76 76) u90 90),Z1088,Z1088⟩,⟨(R Z1897 u53 53),Z5543,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6759 u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4018 u76 76),(R Z7566 u116 116),(R u7 Z342 7)⟩,⟨Z1375,(R (R (R Z5201 u48 48) u86 86) u90 90),Z1375,Z1375⟩,⟨(R u120 Z2075 120),Z5671,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6843 u28 28) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4316,(R Z7756 u28 28),(R u78 Z632 78)⟩,⟨Z1594,(R Z5313 u90 90),Z1594,Z1594⟩,⟨(R u107 Z2270 107),Z5862,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3303 126),Z6947,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4535,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,Z5420,Z1749,Z1749⟩,⟨(R Z2504 u110 110),Z6450,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3512,Z7145,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,Z7417,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4818 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1951,Z5579,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z6783 u28 28) u68 68),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4199 u86 86),Z7598,(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5227 u86 86),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2145,(R Z5710 u48 48),Z2145,Z2145⟩,⟨(R u121 Z3059 121),(R (R Z6861 u68 68) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4380,Z7798,(R (R u78 Z701 78) u110 110)⟩,⟨Z1634,(R Z5338 u90 90),Z1634,Z1634⟩,⟨Z2318,(R Z6010 u68 68),Z2318,Z2318⟩,⟨Z3337,(R Z6992 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4623 u48 48),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1765,Z5444,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6554 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,(R Z7172 u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7253 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z973 20),Z4676,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1824,(R Z5488 u48 48),Z1824,Z1824⟩,⟨Z2632,(R Z6718 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),Z3864,(R Z7486 u116 116),(R u7 Z310 7)⟩,⟨(R u57 Z1239 57),(R Z4857 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z5616,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2938 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4248 u86 86),Z7639,(R Z517 u43 43)⟩,⟨(R Z1497 u125 125),(R Z5256 u86 86),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2219 107),(R Z5768 u48 48),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6884,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4451,Z7831,(R u71 Z745 71)⟩,⟨Z1658,(R Z5365 u90 90),Z1658,Z1658⟩,⟨Z2429,(R Z6226 u116 116),Z2429,Z2429⟩,⟨Z3412,Z7071,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,Z7301,(R u1 Z36 1)⟩,⟨Z1044,(R (R Z4774 u76 76) u86 86),Z1044,Z1044⟩,⟨Z1846,Z5520,Z1846,Z1846⟩,⟨(R u20 Z2670 20),(R Z6742 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z330 71),Z3931,(R Z7520 u116 116),(R u71 Z330 71)⟩,⟨Z1358,(R Z4892 u76 76),Z1358,Z1358⟩,⟨Z2058,Z5653,Z2058,Z2058⟩,⟨(R u121 Z2956 121),(R (R Z6827 u68 68) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4285 u48 48) u90 90),(R Z7736 u28 28),(R Z570 u28 28)⟩,⟨Z1580,(R Z5290 u86 86),Z1580,Z1580⟩,⟨(R u107 Z2238 107),Z5827,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3257,Z6900,Z3257,Z3257⟩⟩,⟨⟨Z804,Z4496,Z804,Z804⟩,⟨Z1723,(R Z5396 u90 90),Z1723,Z1723⟩,⟨Z2486,Z6366,Z2486,Z2486⟩,⟨Z3447,Z7104,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,Z7377,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4794 u76 76) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1908,Z5550,Z1908,Z1908⟩,⟨(R u62 Z2789 62),(R Z6765 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4024 u48 48) u76 76),Z7581,(R u71 Z363 71)⟩,⟨Z1379,(R Z5208 u86 86),Z1379,Z1379⟩,⟨(R u57 Z2089 57),Z5685,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R (R Z6847 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z651,Z4330,(R Z7763 u28 28),Z651⟩,⟨Z1600,(R (R Z5320 u48 48) u90 90),Z1600,Z1600⟩,⟨(R u107 Z2276 107),(R Z5954 u68 68),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3317,Z6955,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),(R Z4564 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,Z5426,Z1753,Z1753⟩,⟨(R u57 Z2515 57),Z6498,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,Z7153,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3817,(R Z7444 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4824 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5590,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u120 Z2858 120),(R Z6787 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4204 u86 86),Z7606,(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5233 u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2157,Z5726,Z2157,Z2157⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6865 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z705,(R Z4396 u48 48),Z7803,Z705⟩,⟨Z1639,(R Z5342 u90 90),Z1639,Z1639⟩,⟨Z2334,Z6030,Z2334,Z2334⟩,⟨Z3352,(R (R Z6999 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z4631,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1788,Z5452,Z1788,Z1788⟩,⟨Z2576,Z6586,Z2576,Z2576⟩,⟨Z3574,Z7196,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7204,(R u1 Z5 1)⟩,⟨(R u20 Z926 20),Z4648,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1797,Z5458,Z1797,Z1797⟩,⟨Z2586,Z6634,Z2586,Z2586⟩⟩,⟨⟨(R Z269 u14 14),Z3833,Z7461,(R Z269 u14 14)⟩,⟨(R u71 Z1174 71),(R Z4832 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,Z5597,Z1977,Z1977⟩,⟨(R u117 Z2864 117),(R Z6793 u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z456,(R Z4223 u86 86),Z7615,Z456⟩,⟨(R Z1469 u30 30),(R (R Z5240 u48 48) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2164,(R Z5736 u48 48),Z2164,Z2164⟩,⟨(R Z3118 u116 116),(R Z6870 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4415,(R Z7815 u116 116),(R u7 Z716 7)⟩,⟨Z1644,(R Z5350 u90 90),Z1644,Z1644⟩,⟨(R (R Z2345 u110 110) u125 125),Z6114,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3373,Z7040,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,Z7272,(R u65 Z24 65)⟩,⟨(R u20 Z982 20),Z4702,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1829,Z5501,Z1829,Z1829⟩,⟨Z2655,(R Z6725 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),Z3875,Z7496,(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z4866 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2018 71),Z5631,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),(R Z6813 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4259 u90 90),(R Z7688 u28 28),(R Z540 u76 76)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5262 u86 86),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2224 107),Z5777,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3211,Z6889,Z3211,Z3211⟩⟩,⟨⟨Z754,Z4474,(R Z7838 u116 116),Z754⟩,⟨(R u65 Z1689 65),(R Z5372 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2434 107),Z6278,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3422,Z7076,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7326,(R u1 Z41 1)⟩,⟨(R u117 Z1067 117),(R (R Z4782 u76 76) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1867 u68 68) u116 116),Z5526,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u20 Z2681 20),(R Z6749 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3994 u76 76),Z7533,(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),(R (R Z5193 u86 86) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2067,Z5661,Z2067,Z2067⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6834 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4292 u90 90),(R Z7748 u28 28),(R Z621 u14 14)⟩,⟨Z1585,(R (R Z5297 u48 48) u86 86),Z1585,Z1585⟩,⟨Z2256,(R Z5841 u48 48),Z2256,Z2256⟩,⟨(R Z3263 u125 125),Z6920,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z823 1),Z4510,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1736,(R Z5403 u90 90),Z1736,Z1736⟩,⟨Z2497,Z6390,Z2497,Z2497⟩,⟨Z3472,(R Z7130 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R Z7386 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4801 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,(R Z5566 u48 48),Z1925,Z1925⟩,⟨Z2842,(R Z6772 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R Z386 u68 68),(R Z4032 u76 76),(R Z7590 u28 28),(R Z386 u68 68)⟩,⟨Z1388,(R Z5216 u86 86),Z1388,Z1388⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5692 u48 48),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6853 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4351,(R Z7780 u116 116),(R u78 Z684 78)⟩,⟨Z1605,(R Z5328 u90 90),Z1605,Z1605⟩,⟨(R Z2294 u76 76),(R Z5978 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3322,Z6965,Z3322,Z3322⟩⟩,⟨⟨(R u20 Z875 20),Z4571,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1758,Z5435,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6522,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3528,Z7159,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3608,Z7221,(R u1 Z12 1)⟩,⟨Z961,(R Z4655 u48 48),Z961,Z961⟩,⟨Z1814,Z5467,Z1814,Z1814⟩,⟨(R Z2611 u118 118),Z6670,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z291 78),Z3854,(R Z7472 u116 116),(R u78 Z291 78)⟩,⟨Z1184,(R Z4839 u76 76),Z1184,Z1184⟩,⟨(R u7 Z1987 7),Z5602,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2914 120),(R Z6797 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4231 u86 86),Z7620,(R u78 Z473 78)⟩,⟨Z1476,(R Z5246 u86 86),Z1476,Z1476⟩,⟨(R Z2183 u110 110),Z5745,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3123 u116 116),(R Z6874 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u7 Z723 7),Z4422,Z7820,(R u7 Z723 7)⟩,⟨Z1651,(R Z5355 u90 90),Z1651,Z1651⟩,⟨(R u62 Z2365 62),Z6174,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,Z7047,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7280,(R u65 Z28 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z4708,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1834,Z5510,Z1834,Z1834⟩,⟨(R Z2660 u116 116),(R Z6732 u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3879,Z7506,(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z4881 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2023 71),(R Z5637 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z6817 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,(R Z4267 u90 90),Z7713,Z551⟩,⟨Z1560,(R (R Z5270 u48 48) u86 86),Z1560,Z1560⟩,⟨(R u107 Z2230 107),Z5788,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3234 u64 64),Z6893,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R Z4486 u48 48),(R Z7844 u116 116),(R (R Z781 u14 14) u48 48)⟩,⟨(R u65 Z1698 65),(R Z5377 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2439 107),Z6326,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3428,Z7090,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,Z7339,(R u65 Z67 65)⟩,⟨Z1080,(R (R Z4786 u76 76) u90 90),Z1080,Z1080⟩,⟨Z1871,(R Z5535 u48 48),Z1871,Z1871⟩,⟨(R u117 Z2758 117),(R Z6756 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4002 u76 76),(R Z7555 u116 116),(R u7 Z339 7)⟩,⟨Z1372,(R (R Z5197 u86 86) u90 90),Z1372,Z1372⟩,⟨(R u120 Z2072 120),Z5666,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6840 u28 28) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4307 u90 90),(R Z7753 u28 28),(R u78 Z628 78)⟩,⟨Z1590,(R Z5305 u86 86),Z1590,Z1590⟩,⟨(R (R Z2264 u43 43) u48 48),(R Z5852 u48 48),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨(R u126 Z3294 126),Z6931,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4526 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R Z5411 u90 90),Z1743,Z1743⟩,⟨(R Z2501 u110 110),Z6414,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3503,(R (R Z7135 u28 28) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z163,Z3778,Z7405,Z163⟩,⟨(R u7 Z1145 7),(R Z4812 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1945,Z5572,Z1945,Z1945⟩,⟨(R Z2850 u56 56),(R (R Z6777 u68 68) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4046 u76 76),(R Z7594 u28 28),(R u1 Z398 1)⟩,⟨Z1392,(R Z5223 u86 86),Z1392,Z1392⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6858 u68 68),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4374,(R Z7785 u116 116),(R u78 Z692 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5333 u48 48) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2306,(R Z5998 u68 68),Z2306,Z2306⟩,⟨Z3327,Z6978,Z3327,Z3327⟩⟩,⟨⟨Z882,Z4584,Z882,Z882⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R Z6542 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z7165 u116 116),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3612,(R Z7248 u28 28),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R Z4671 u48 48),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1821,Z5483,Z1821,Z1821⟩,⟨Z2619,(R Z6713 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z306 7),Z3861,(R Z7477 u116 116),(R u7 Z306 7)⟩,⟨(R u120 Z1228 120),(R Z4847 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1995 7),Z5611,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6805 u68 68),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z496,(R Z4236 u86 86),(R Z7630 u116 116),Z496⟩,⟨Z1487,(R (R Z5251 u48 48) u86 86),Z1487,Z1487⟩,⟨(R Z2188 u110 110),Z5763,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 Z3181 62),(R Z6880 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4443 u48 48),Z7827,(R u71 Z739 71)⟩,⟨Z1655,(R Z5361 u90 90),Z1655,Z1655⟩,⟨(R (R Z2426 u43 43) u48 48),Z6202,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R Z7288 u116 116),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4771 u76 76) u86 86),Z1023,Z1023⟩,⟨Z1838,Z5515,Z1838,Z1838⟩,⟨Z2665,(R (R Z6738 u28 28) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3883,Z7515,(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R (R Z4887 u48 48) u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2053 u56 56),Z5645,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2952 121),(R Z6823 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z559,(R Z4275 u90 90),(R Z7733 u28 28),Z559⟩,⟨Z1574,(R Z5276 u86 86),Z1574,Z1574⟩,⟨(R u107 Z2235 107),(R Z5822 u48 48),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3246,Z6897,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z798 78),Z4492,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1704 65),(R Z5391 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2446 107),Z6354,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,Z7364,(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R (R Z4791 u76 76) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1900 117),(R Z5544 u48 48),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6760 u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4020 u76 76),(R Z7568 u28 28),(R u7 Z343 7)⟩,⟨Z1376,(R (R Z5202 u86 86) u90 90),Z1376,Z1376⟩,⟨(R u120 Z2076 120),(R Z5680 u48 48),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3018,(R (R Z6844 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z635 78),Z4319,(R (R Z7757 u28 28) u116 116),(R u78 Z635 78)⟩,⟨Z1595,(R Z5315 u90 90),Z1595,Z1595⟩,⟨(R u107 Z2271 107),Z5868,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6948,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4547,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5423,Z1750,Z1750⟩,⟨(R Z2506 u110 110),Z6470,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3515,Z7147,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,Z7419,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4819 u48 48) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1954,Z5580,Z1954,Z1954⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6784 u68 68),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4200 u86 86),Z7599,(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5228 u48 48) u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2149,Z5711,Z2149,Z2149⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6862 u68 68),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4383,Z7799,(R (R u78 Z702 78) u110 110)⟩,⟨Z1635,(R Z5339 u90 90),Z1635,Z1635⟩,⟨Z2320,(R Z6014 u68 68),Z2320,Z2320⟩,⟨Z3339,(R Z6995 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4624 u48 48),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1768,(R Z5447 u48 48),Z1768,Z1768⟩,⟨Z2560,(R Z6558 u28 28),Z2560,Z2560⟩,⟨Z3569,Z7182,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R (R Z7255 u28 28) u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z974 20),Z4687,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1825,(R Z5489 u48 48),Z1825,Z1825⟩,⟨Z2635,(R (R Z6721 u28 28) u68 68),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z314 7),Z3866,Z7490,(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R Z4858 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),(R Z5625 u48 48),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R Z6809 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4251 u86 86),(R (R Z7650 u28 28) u116 116),(R Z518 u43 43)⟩,⟨(R Z1498 u125 125),(R Z5257 u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2220 107),(R Z5769 u48 48),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3200 126),Z6885,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4452,Z7833,(R u71 Z746 71)⟩,⟨Z1659,(R (R Z5366 u48 48) u90 90),Z1659,Z1659⟩,⟨Z2430,Z6238,Z2430,Z2430⟩,⟨Z3413,(R Z7072 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7309,(R u1 Z37 1)⟩,⟨(R Z1046 u53 53),(R (R Z4776 u76 76) u86 86),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1849,Z5521,Z1849,Z1849⟩,⟨Z2674,(R Z6743 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z331 71),Z3955,(R Z7522 u28 28),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),(R Z4893 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u120 Z2059 120),Z5655,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2957 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,(R (R Z4286 u48 48) u90 90),(R Z7737 u28 28),Z599⟩,⟨Z1581,(R Z5291 u86 86),Z1581,Z1581⟩,⟨(R u107 Z2239 107),Z5830,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3258 u125 125),Z6905,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z809 u76 76),Z4505,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1724,(R (R Z5397 u48 48) u90 90),Z1724,Z1724⟩,⟨Z2487,Z6370,Z2487,Z2487⟩,⟨Z3449,(R Z7105 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R Z7381 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4797 u76 76) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1911 117),(R Z5559 u48 48),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2790 62),(R Z6766 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4026 u76 76),Z7582,(R u71 Z364 71)⟩,⟨Z1381,(R Z5209 u86 86),Z1381,Z1381⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5686,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3029 57),(R Z6849 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4340,(R (R Z7764 u28 28) u116 116),(R u78 Z679 78)⟩,⟨Z1601,(R Z5321 u90 90),Z1601,Z1601⟩,⟨Z2279,(R Z5958 u68 68),Z2279,Z2279⟩,⟨Z3318,(R Z6957 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z856 65),Z4566,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,Z5429,Z1754,Z1754⟩,⟨(R u57 Z2516 57),Z6502,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3522,Z7154,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,(R Z7447 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4825 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1973 u118 118),(R Z5591 u48 48),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2859 120),(R Z6788 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4206 u86 86),(R Z7610 u116 116),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5234 u86 86),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2159,Z5730,Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6866 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4399,(R Z7806 u116 116),(R u7 Z707 7)⟩,⟨Z1640,(R Z5344 u90 90),Z1640,Z1640⟩,⟨Z2336,Z6038,Z2336,Z2336⟩,⟨Z3353,(R Z7000 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z917,Z4632,Z917,Z917⟩,⟨(R Z1789 u43 43),Z5453,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2581,(R Z6594 u116 116),Z2581,Z2581⟩,⟨Z3575,Z7197,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R Z7213 u116 116),(R u1 Z6 1)⟩,⟨Z928,(R Z4650 u48 48),Z928,Z928⟩,⟨(R u107 Z1799 107),Z5463,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2596,Z6638,Z2596,Z2596⟩⟩,⟨⟨Z270,Z3835,(R Z7466 u116 116),Z270⟩,⟨(R u71 Z1175 71),(R Z4836 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z5598,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2865 117),(R Z6794 u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z460,(R (R Z4226 u48 48) u86 86),(R Z7616 u116 116),Z460⟩,⟨(R Z1470 u30 30),(R Z5241 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2166,(R Z5737 u48 48),Z2166,Z2166⟩,⟨(R Z3119 u116 116),(R Z6871 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z719 7),Z4416,(R Z7817 u116 116),(R u7 Z719 7)⟩,⟨Z1646,(R Z5351 u90 90),Z1646,Z1646⟩,⟨(R (R Z2346 u110 110) u125 125),Z6126,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3375,(R Z7043 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7276 u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z983 20),Z4703,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1830,Z5502,Z1830,Z1830⟩,⟨Z2657,(R Z6726 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z3876,(R Z7499 u116 116),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z4867 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),(R Z5632 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),(R Z6814 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z547,(R Z4262 u90 90),(R Z7693 u28 28),Z547⟩,⟨Z1553,(R Z5266 u86 86),Z1553,Z1553⟩,⟨(R u107 Z2225 107),Z5778,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3231,Z6890,Z3231,Z3231⟩⟩,⟨⟨Z758,Z4476,Z7839,Z758⟩,⟨(R u65 Z1692 65),(R Z5374 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,Z6294,Z2435,Z2435⟩,⟨Z3424,Z7079,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,Z7335,(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),(R (R Z4783 u76 76) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5527,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u20 Z2682 20),(R Z6750 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z336 7),(R Z3995 u76 76),Z7541,(R u7 Z336 7)⟩,⟨Z1368,(R (R Z5194 u86 86) u90 90),Z1368,Z1368⟩,⟨(R u120 Z2068 120),Z5662,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6835 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4294 u90 90),(R Z7749 u28 28),(R Z623 u14 14)⟩,⟨Z1586,(R Z5298 u86 86),Z1586,Z1586⟩,⟨Z2257,(R Z5842 u48 48),Z2257,Z2257⟩,⟨(R u126 Z3291 126),(R Z6922 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4511,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1738,(R Z5406 u90 90),Z1738,Z1738⟩,⟨Z2498,(R Z6394 u116 116),Z2498,Z2498⟩,⟨Z3475,(R Z7131 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,Z7387,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4806 u48 48) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,(R Z5567 u48 48),Z1928,Z1928⟩,⟨Z2843,(R Z6773 u68 68),Z2843,Z2843⟩⟩,⟨⟨Z387,(R Z4041 u76 76),(R Z7591 u28 28),Z387⟩,⟨Z1389,(R Z5220 u86 86),Z1389,Z1389⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5693,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6854 u68 68) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4352,Z7782,(R u78 Z686 78)⟩,⟨Z1606,(R Z5329 u90 90),Z1606,Z1606⟩,⟨Z2295,(R Z5986 u68 68),Z2295,Z2295⟩,⟨Z3323,(R Z6969 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u20 Z877 20),Z4572,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1759,(R Z5436 u48 48),Z1759,Z1759⟩,⟨(R u121 Z2541 121),(R Z6526 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,Z7160,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,Z7224,(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z4666 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1818,Z5472,Z1818,Z1818⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6682 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z296 u86 86),Z3858,Z7474,(R Z296 u86 86)⟩,⟨(R u20 Z1193 20),(R (R Z4842 u48 48) u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1990 7),Z5606,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2924 120),(R Z6799 u68 68),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4232 u86 86),(R Z7621 u116 116),(R u78 Z484 78)⟩,⟨Z1478,(R Z5247 u86 86),Z1478,Z1478⟩,⟨(R Z2185 u110 110),Z5752,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6875 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4432,Z7822,(R u7 Z725 7)⟩,⟨Z1652,(R (R Z5356 u48 48) u90 90),Z1652,Z1652⟩,⟨Z2401,Z6178,Z2401,Z2401⟩,⟨Z3382,Z7049,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7281 u116 116),(R u65 Z29 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z4731,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1835,Z5511,Z1835,Z1835⟩,⟨(R Z2661 u116 116),(R Z6733 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3880,Z7508,(R u71 Z324 71)⟩,⟨Z1296,(R Z4882 u76 76),Z1296,Z1296⟩,⟨Z2030,Z5638,Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z553,(R Z4268 u90 90),Z7714,Z553⟩,⟨Z1562,(R Z5271 u86 86),Z1562,Z1562⟩,⟨(R u107 Z2232 107),(R Z5817 u48 48),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3235 u64 64),Z6894,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z787 78),(R Z4487 u48 48),(R Z7846 u116 116),(R u78 Z787 78)⟩,⟨(R u65 Z1700 65),(R Z5380 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2440 107),Z6330,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3430,(R Z7093 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R Z7353 u28 28),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z4787 u76 76) u90 90),Z1082,Z1082⟩,⟨Z1893,Z5536,Z1893,Z1893⟩,⟨(R u117 Z2761 117),(R Z6757 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4006 u76 76),(R Z7559 u116 116),(R u7 Z340 7)⟩,⟨Z1373,(R (R Z5198 u86 86) u90 90),Z1373,Z1373⟩,⟨(R u120 Z2073 120),Z5667,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6841 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4308 u90 90),(R Z7754 u28 28),(R u78 Z629 78)⟩,⟨Z1591,(R Z5306 u86 86),Z1591,Z1591⟩,⟨(R Z2266 u43 43),Z5855,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6934,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4528 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5417 u90 90),Z1744,Z1744⟩,⟨(R Z2502 u110 110),Z6426,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3505,Z7139,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3780,(R Z7413 u28 28),Z194⟩,⟨(R u7 Z1146 7),(R Z4813 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1948,Z5575,Z1948,Z1948⟩,⟨(R Z2851 u53 53),(R Z6780 u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4191 u86 86) u90 90),(R (R Z7595 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1393,(R Z5224 u86 86),Z1393,Z1393⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨(R u121 Z3057 121),(R Z6859 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4376,(R Z7789 u116 116),(R u78 Z695 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5334 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2310,(R Z6002 u68 68),Z2310,Z2310⟩,⟨Z3328,Z6981,Z3328,Z3328⟩⟩,⟨⟨Z884,Z4587,Z884,Z884⟩,⟨Z1763,Z5442,Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R Z6546 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z7168 u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R Z7251 u28 28),(R u1 Z17 1)⟩,⟨Z969,Z4674,Z969,Z969⟩,⟨Z1822,Z5486,Z1822,Z1822⟩,⟨Z2620,(R Z6714 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z308 7),Z3862,Z7478,(R u7 Z308 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z4848 u76 76),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u7 Z1996 7),Z5612,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6806 u68 68),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z514,(R Z4245 u86 86),Z7631,Z514⟩,⟨(R Z1495 u125 125),(R Z5252 u86 86),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2216 107),Z5766,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 Z3182 62),(R (R Z6881 u68 68) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4447,(R Z7828 u116 116),(R u71 Z740 71)⟩,⟨Z1656,(R Z5362 u90 90),Z1656,Z1656⟩,⟨(R Z2427 u43 43),Z6210,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3388,Z7062,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R Z7290 u116 116),(R u65 Z33 65)⟩,⟨Z1025,(R (R Z4772 u76 76) u86 86),Z1025,Z1025⟩,⟨Z1844,Z5516,Z1844,Z1844⟩,⟨Z2668,(R Z6740 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z328 71),Z3886,Z7516,(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4888 u48 48) u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5646,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z2953 121),(R Z6824 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z561,(R Z4283 u90 90),(R Z7734 u28 28),Z561⟩,⟨Z1577,(R (R Z5285 u48 48) u86 86),Z1577,Z1577⟩,⟨(R u107 Z2236 107),Z5823,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3254,Z6898,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z799 78),Z4494,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1706,(R Z5392 u90 90),Z1706,Z1706⟩,⟨Z2451,Z6358,Z2451,Z2451⟩,⟨Z3445,Z7101,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3733,Z7372,(R Z87 u68 68)⟩,⟨(R Z1098 u30 30),(R (R (R Z4792 u48 48) u76 76) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1903 117),Z5545,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6761 u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4022 u48 48) u76 76),Z7572,(R u7 Z344 7)⟩,⟨Z1377,(R (R Z5206 u86 86) u90 90),Z1377,Z1377⟩,⟨Z2078,Z5681,Z2078,Z2078⟩,⟨(R u57 Z3019 57),(R (R Z6845 u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z641,Z4322,(R Z7759 u28 28),Z641⟩,⟨Z1597,(R Z5317 u90 90),Z1597,Z1597⟩,⟨(R u107 Z2273 107),Z5891,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6950,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4551,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1751,(R Z5424 u48 48),Z1751,Z1751⟩,⟨Z2507,Z6478,Z2507,Z2507⟩,⟨Z3517,(R Z7150 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,(R Z7421 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4820 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z5586,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6785 u68 68),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4202 u86 86),(R Z7603 u116 116),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5229 u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2151,Z5715,Z2151,Z2151⟩,⟨Z3071,(R Z6863 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4391,Z7800,(R (R u78 Z703 78) u110 110)⟩,⟨Z1637,(R Z5340 u90 90),Z1637,Z1637⟩,⟨Z2321,(R Z6018 u68 68),Z2321,Z2321⟩,⟨Z3341,(R Z6997 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4627,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1771,Z5448,Z1771,Z1771⟩,⟨Z2567,(R (R Z6562 u28 28) u116 116),Z2567,Z2567⟩,⟨Z3570,Z7189,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7259,(R u65 Z21 65)⟩,⟨(R u20 Z976 20),Z4688,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1826,(R Z5493 u48 48),Z1826,Z1826⟩,⟨Z2637,(R Z6722 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z315 7),Z3868,(R Z7491 u28 28),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R (R Z4861 u48 48) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2012 71),Z5626,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),(R Z6810 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4252 u86 86),Z7673,(R Z519 u43 43)⟩,⟨(R Z1499 u125 125),(R Z5258 u86 86),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2221 107),(R Z5772 u48 48),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3203 126),Z6886,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4463,Z7834,(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5367 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,Z6246,Z2431,Z2431⟩,⟨Z3415,Z7073,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7312,(R u1 Z38 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z4777 u48 48) u76 76) u86 86),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1855,Z5522,Z1855,Z1855⟩,⟨(R u20 Z2675 20),(R Z6744 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3983 u76 76) u86 86),(R Z7524 u28 28),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R Z4896 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2061,(R Z5656 u48 48),Z2061,Z2061⟩,⟨(R u121 Z2961 121),(R Z6831 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z615,(R (R Z4287 u48 48) u90 90),(R (R Z7739 u28 28) u116 116),Z615⟩,⟨Z1582,(R (R Z5292 u48 48) u86 86),Z1582,Z1582⟩,⟨(R u107 Z2240 107),Z5831,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3259 u125 125),(R Z6915 u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z811,Z4506,Z811,Z811⟩,⟨Z1726,(R (R Z5398 u48 48) u90 90),Z1726,Z1726⟩,⟨Z2488,Z6374,Z2488,Z2488⟩,⟨Z3469,Z7112,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,Z7383,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z4798 u76 76) u90 90),Z1129,Z1129⟩,⟨(R u117 Z1914 117),Z5560,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2792 62),(R (R Z6769 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4027 u76 76),(R Z7586 u116 116),(R u71 Z368 71)⟩,⟨Z1384,(R Z5210 u86 86),Z1384,Z1384⟩,⟨(R u121 Z2115 121),(R Z5687 u48 48),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),(R Z6850 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4342 u48 48),(R Z7765 u28 28),(R u78 Z680 78)⟩,⟨Z1602,(R Z5322 u90 90),Z1602,Z1602⟩,⟨Z2280,(R Z5962 u68 68),Z2280,Z2280⟩,⟨Z3319,Z6958,Z3319,Z3319⟩⟩,⟨⟨Z859,Z4567,Z859,Z859⟩,⟨Z1755,Z5430,Z1755,Z1755⟩,⟨(R u57 Z2521 57),Z6506,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z7155,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,(R Z7449 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4826 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5592,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u120 Z2860 120),(R Z6789 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4211 u86 86),Z7612,(R u65 Z431 65)⟩,⟨Z1447,(R Z5236 u86 86),Z1447,Z1447⟩,⟨Z2160,Z5731,Z2160,Z2160⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6867 u68 68) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4400,Z7809,(R u7 Z710 7)⟩,⟨Z1641,(R (R Z5345 u48 48) u90 90),Z1641,Z1641⟩,⟨Z2339,Z6058,Z2339,Z2339⟩,⟨Z3355,(R Z7025 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u20 Z918 20),Z4643,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1790 u43 43),Z5454,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2582,Z6602,Z2582,Z2582⟩,⟨Z3579,Z7198,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37603 ok37603)
