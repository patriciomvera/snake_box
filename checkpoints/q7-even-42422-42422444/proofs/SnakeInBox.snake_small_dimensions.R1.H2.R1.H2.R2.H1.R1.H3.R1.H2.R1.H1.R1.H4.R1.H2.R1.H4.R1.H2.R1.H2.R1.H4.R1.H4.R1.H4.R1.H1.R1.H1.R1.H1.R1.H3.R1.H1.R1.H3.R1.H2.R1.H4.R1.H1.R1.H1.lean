import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s33459 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495104523) (lf 891813892295540772) (lf 90117)) (node (lf 53328528793629) (lf 1080949679992406044) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829174300739) (lf 5771984948) (lf 58829174300739) (lf 58829174300739)) (node (lf 132507191877809) (lf 7231871349203642138632) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 79174032212100) (lf 139647037456436) (lf 999917876343980080) (lf 79174032212100)) (node (lf 26940786647049) (lf 1144000075715493916) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151123) (lf 1008922871206674486) (lf 5839151123) (lf 5839151123)) (node (lf 3482023) (lf 972862191302819852) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 123152148201483) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 116554004594728) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69825498701915) (lf 116555078336588) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 972865490374623252) (lf 3309873) (lf 3309873))) (node (node (lf 1261021641035644936) (lf 128649974415384) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200686117039) (lf 94563771973676) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400242012121219110) (lf 9371999951612480929882) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441003) (lf 7674737329858134196246) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204359) (lf 1080949679992307723) (lf 828759099599880230) (lf 1204359)) (node (lf 123708011454621) (lf 85765531271196) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920104460) (lf 119852807929908) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 118759604944904) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 136348770959414) (lf 936859785516154954) (lf 80999653353768227677749252)) (node (lf 3288703019) (lf 9372062967922403770396) (lf 3288703019) (lf 3288703019)) (node (lf 119311307415701) (lf 1144037459110920246) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244303) (lf 828755799320117260) (lf 3244303) (lf 3244303))) (node (node (lf 5570224147) (lf 1144042956669141003) (lf 5570224147) (lf 5570224147)) (node (lf 1080969475564863632) (lf 1144034160575987752) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1144037465621479630) (lf 1080992560946430028) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260743) (lf 972874286467776532) (lf 3260743) (lf 3260743))) (node (node (lf 1286173) (lf 105559961894936) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 1008900880974135340) (lf 106115624272032) (lf 106115624272032)) (node (lf 130307900137643) (lf 9150666053121420951658) (lf 130307900137643) (lf 130307900137643)) (node (lf 3473779) (lf 972865490777276442) (lf 3473779) (lf 3473779)))) (node (node (node (lf 2483134469) (lf 131950455947304) (lf 972885282792177702) (lf 2483134469)) (node (lf 11208532131) (lf 981870486713974812) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 1117015860944044084) (lf 14966989007) (lf 14966989007)) (node (lf 17047683319) (lf 8191246156226359771144) (lf 17047683319) (lf 17047683319))) (node (node (lf 647179) (lf 6845726731) (lf 7453376426261984362564) (lf 647179)) (node (lf 1062946280693907620) (lf 5771788328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16644776148) (lf 8043735284817523802176) (lf 16644776148) (lf 16644776148)) (node (lf 3522841) (lf 118759604977676) (lf 3522841) (lf 3522841))) (node (node (lf 46732801155093) (lf 1116978477548142616) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503480342) (lf 864785690750517292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025179297) (lf 8855446078252865290324) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342673) (lf 7674755343157132083220) (lf 3342673) (lf 3342673))) (node (node (lf 88521223348365) (lf 1144030862041055256) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 1053936877919060012) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574823) (lf 828743704423596040) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441023) (lf 828753601639006240) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 3624304651) (lf 7674737340853250474026) (lf 73735)) (node (lf 56627600613411) (lf 9371810766343270563868) (lf 56627600613411) (lf 56627600613411)) (node (lf 7583965201) (lf 1008911876090232886) (lf 7583965201) (lf 7583965201)) (node (lf 140204310388927) (lf 7231790286609372577804) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1433759) (lf 6845808651) (lf 999917877820375110) (lf 1433759)) (node (lf 11879702695) (lf 105558217064488) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 8855419045659984740416) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7305586274501646270484) (lf 3211559) (lf 3211559))) (node (node (lf 30238650343447) (lf 94563100622872) (lf 30238650343447) (lf 30238650343447)) (node (lf 532533) (lf 1008900880973873196) (lf 532533) (lf 532533)) (node (lf 1859747) (lf 131948912361558) (lf 1859747) (lf 1859747)) (node (lf 3490139) (lf 972870988067061782) (lf 3490139) (lf 3490139))) (node (node (lf 6375596059) (lf 136347495743512) (lf 6375596059) (lf 6375596059)) (node (lf 6912925767) (lf 6845546548) (lf 6912925767) (lf 6912925767)) (node (lf 1144046262788374702) (lf 7231817306008113594376) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3489857543) (lf 7305793446681575456800) (lf 3489857543) (lf 3489857543))))) (node (node (node (node (lf 286731) (lf 85770967089180) (lf 999900283352629284) (lf 286731)) (node (lf 53330676293661) (lf 774704901438930972) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 128649974612020) (lf 129207314768067) (lf 129207314768067)) (node (lf 16174948529) (lf 7231889363602151653384) (lf 16174948529) (lf 16174948529))) (node (node (lf 9664798852) (lf 5100716043) (lf 118760007991358) (lf 9664798852)) (node (lf 1400875) (lf 9150566931048665137180) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 123151745466422) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 6272613637970259607564) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 1117015861950873696) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 1080980466318344232) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825364451415) (lf 1008926169741606988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 7305649324896429572116) (lf 3408183) (lf 3408183))) (node (node (lf 50029859676187) (lf 105557411676184) (lf 50029859676187) (lf 50029859676187)) (node (lf 1144019871287591070) (lf 1053936877918847020) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 2031856) (lf 1080987063388258400) (lf 2031856) (lf 2031856)) (node (lf 3285391) (lf 972888580253368342) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3624206343) (lf 882806693175001126) (lf 1335435)) (node (lf 1008911880453079196) (lf 85767678754844) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436465227) (lf 131948912230452) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 7305766411889671651336) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 981890277923356683) (lf 999913478834339920) (lf 95118293082253)) (node (lf 3288702989) (lf 94563100622888) (lf 3288702989) (lf 3288702989)) (node (lf 972894631594852500) (lf 1117021358502264886) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178773) (lf 7674611223571009454092) (lf 3178773) (lf 3178773))) (node (node (lf 14161191059) (lf 1144046255204073483) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 1144037459110920232) (lf 1466515) (lf 1466515)) (node (lf 1144037465621381278) (lf 1144046255204073548) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3424585) (lf 936849887495585812) (lf 3424585) (lf 3424585))) (node (node (lf 1946378261) (lf 1144019866924613656) (lf 1946378261) (lf 1946378261)) (node (lf 4765294659) (lf 1144008871808516140) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458690218) (lf 5682227753418909384712) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3408249) (lf 7453250302382673575962) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 94561490010123) (lf 972891879862042662) (lf 4630814725)) (node (lf 12013854883) (lf 1080949679992520732) (lf 12013854883) (lf 12013854883)) (node (lf 16040714443) (lf 136347495743540) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 8191291192222633558024) (lf 25233924214) (lf 25233924214))) (node (node (lf 81605370723245044590002182) (lf 136347495530507) (lf 972891881875308612) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 128649974415400) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 9150539929242110165056) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7305793435686459179020) (lf 3277083) (lf 3277083))) (node (node (lf 83418980732527781374738436) (lf 105557411561496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2031801) (lf 981879282806980652) (lf 2031801) (lf 2031801)) (node (lf 123709890896033) (lf 1117009263874326612) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473749) (lf 999917874464931860) (lf 3473749) (lf 3473749))) (node (node (lf 720662262378037388) (lf 131948912230424) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 8855491092258906521644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 110620845065368920025317422) (lf 7453151213295266594824) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 85770966892555) (lf 828759099197227040) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1122439) (lf 116557292929076) (lf 936849889374634032) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 1144000075715411996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131956429430990) (lf 1116998268757737526) (lf 131956429430990) (lf 131956429430990)) (node (lf 140204243271870) (lf 972858892767887372) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1187857) (lf 136347495612427) (lf 999917878088810570) (lf 1187857)) (node (lf 12819226795) (lf 1008911876090232872) (lf 12819226795) (lf 12819226795)) (node (lf 999920078253801626) (lf 8634085138372831739968) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326247) (lf 6051225691885624573972) (lf 3326247) (lf 3326247))) (node (node (lf 84023517438318590189256710) (lf 94564845453336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434205) (lf 1144008871808253996) (lf 434205) (lf 434205)) (node (lf 1859749) (lf 1144042956669141078) (lf 1859749) (lf 1859749)) (node (lf 3375457) (lf 882806692101259286) (lf 3375457) (lf 3375457))) (node (node (lf 10805829787) (lf 1117024657037197336) (lf 10805829787) (lf 10805829787)) (node (lf 13356253318) (lf 139646432886836) (lf 13356253318) (lf 13356253318)) (node (lf 1144045712696787118) (lf 7231844327605877866504) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 9060319256) (lf 7674737335355692335136) (lf 9060319256) (lf 9060319256))))) (node (node (node (node (lf 548899) (lf 85767007469579) (lf 7674728330355460833316) (lf 548899)) (node (lf 87046200935750735069642768) (lf 774704903586414620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1053962173196812426) (lf 116554004594740) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974899) (lf 7305703361494888349704) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 123154362794038) (lf 118760410644548) (lf 352267)) (node (lf 11745468587) (lf 9150593952646429409308) (lf 11745468587) (lf 11745468587)) (node (lf 46734814781461) (lf 139646433148982) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293449) (lf 7674566187574735667212) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 128649974824971) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 123151745466408) (lf 132504104607917) (lf 132504104607917)) (node (lf 105785658228184424395685918) (lf 1144034160575987788) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277119) (lf 7231871355800711905300) (lf 3277119) (lf 3277119))) (node (node (lf 10671595675) (lf 119852807667736) (lf 10671595675) (lf 10671595675)) (node (lf 4362477601) (lf 954857684774584364) (lf 4362477601) (lf 4362477601)) (node (lf 1630363545429098570) (lf 9371999954911015813216) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408241) (lf 999917874599149590) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597603) (lf 9060401192) (lf 118759605190694) (lf 1597603)) (node (lf 1335331) (lf 1053928081825628188) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 119853613269044) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 7305793433487435923464) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 105559961894923) (lf 7305793463174249873470) (lf 774698310208405636)) (node (lf 95119232770189) (lf 1008900880973791272) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 954868679756578880) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 7231916387398939181068) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 85765396856856) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680279) (lf 139646433280040) (lf 34638307680279) (lf 34638307680279)) (node (lf 193520556818512) (lf 116555078352980) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244363) (lf 7674701299961603538964) (lf 3244363) (lf 3244363))) (node (node (lf 1946329101) (lf 136347495530520) (lf 1946329101) (lf 1946329101)) (node (lf 6644359235) (lf 8855419034664868462636) (lf 6644359235) (lf 6644359235)) (node (lf 1941739) (lf 7674476113383164837896) (lf 1941739) (lf 1941739)) (node (lf 3506553) (lf 882806692369694746) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221568645) (lf 981879282806915083) (lf 828759099868315690) (lf 13221568645)) (node (lf 29140078338083) (lf 7822284264148849655836) (lf 29140078338083) (lf 29140078338083)) (node (lf 1712209) (lf 1144042956669141044) (lf 1712209) (lf 1712209)) (node (lf 136905708208312) (lf 5682263784414951669772) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1433745) (lf 981901273039798283) (lf 1071975471724216388) (lf 1433745)) (node (lf 7449485359) (lf 5100716072) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224209946) (lf 105559962075200) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178785) (lf 8191246158425383026700) (lf 3178785) (lf 3178785))) (node (node (lf 954848892909928580) (lf 119852807553048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259547) (lf 1080958476085526572) (lf 12819259547) (lf 12819259547)) (node (lf 1013431976714698912) (lf 119853613269078) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408215) (lf 828750302432985110) (lf 3408215) (lf 3408215))) (node (node (lf 990879889489035404) (lf 1117012562409111576) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5704884293) (lf 9372026947921477763116) (lf 5704884293) (lf 5704884293)) (node (lf 140203907735787) (lf 8781316786604770230280) (lf 140203907735787) (lf 140203907735787)) (node (lf 9060401163) (lf 855785095008075808) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1122313) (lf 119852807651339) (lf 7674728336952530599984) (lf 1122313)) (node (lf 95668720124038) (lf 8634031075386093895708) (lf 95668720124038) (lf 95668720124038)) (node (lf 1080987069898670224) (lf 123151745384502) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162371) (lf 972859992279531532) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 1008926169741606923) (lf 8781650092559614853200) (lf 5435957261)) (node (lf 16040583343) (lf 1144019866924613672) (lf 16040583343) (lf 16040583343)) (node (lf 14832853205) (lf 1053947873035337792) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 7674539170375017906196) (lf 3195179) (lf 3195179))) (node (node (lf 10134634630) (lf 3624304664) (lf 10134634630) (lf 10134634630)) (node (lf 69823350956063) (lf 8043645201829859950636) (lf 69823350956063) (lf 69823350956063)) (node (lf 129757540286628) (lf 1008926170144309338) (lf 129757540286628) (lf 129757540286628)) (node (lf 3490145) (lf 999900282413105174) (lf 3490145) (lf 3490145))) (node (node (lf 10671579287) (lf 864776894657396764) (lf 10671579287) (lf 10671579287)) (node (lf 5436399625) (lf 981890277923356724) (lf 5436399625) (lf 5436399625)) (node (lf 202317723713584) (lf 8191075019440519381000) (lf 202317723713584) (lf 202317723713584)) (node (lf 9060401176) (lf 828753601907441700) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 1204357) (lf 981870486713761803) (lf 972891879727824932) (lf 1204357)) (node (lf 123705863954589) (lf 8633850931400998748188) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336231399437) (lf 1053958868151468084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 882806691161735176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 128649974431755) (lf 936857586492899398) (lf 1400971)) (node (lf 15771984035) (lf 1116978477548748828) (lf 15771984035) (lf 15771984035)) (node (lf 186922681532436) (lf 1144034160575987766) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293453) (lf 7305658327697637818380) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 136347495743499) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880044) (lf 136347495612456) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 140202833862863) (lf 1144037459110920268) (lf 140202833862863) (lf 140202833862863)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 14698127515) (lf 139646432886808) (lf 14698127515) (lf 14698127515)) (node (lf 106115691323553) (lf 8855392013067104190508) (lf 106115691323553) (lf 106115691323553)) (node (lf 13355938164155175485482) (lf 1144042956669141094) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506545) (lf 7231844337501482516506) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409359877) (lf 9328967720) (lf 8191210143922015158310) (lf 1409359877)) (node (lf 6644080675) (lf 864776894657511452) (lf 6644080675) (lf 6644080675)) (node (lf 7449731143) (lf 1144034160575987764) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 8191237149027105013768) (lf 7986798679) (lf 7986798679))) (node (node (lf 253969) (lf 1144019866924613643) (lf 972886383914434622) (lf 253969)) (node (lf 130304007577765) (lf 3624304680) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104419007622332438) (lf 1080969471202000960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293463) (lf 882806691430170636) (lf 3293463) (lf 3293463))) (node (node (lf 29138736029715) (lf 85767678558232) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437260579116744491030) (lf 1117024657037197352) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025212121) (lf 9150566961834990714964) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391821) (lf 972885281584218132) (lf 3391821) (lf 3391821))) (node (node (lf 121506840682651) (lf 116555078336536) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 8634085127377715462188) (lf 13624713411) (lf 13624713411)) (node (lf 1941677) (lf 5903624711100845686792) (lf 1941677) (lf 1941677)) (node (lf 3416479) (lf 7674737332057157451802) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 1053936877918584843) (lf 118759605223466) (lf 11074183301)) (node (lf 11611185315) (lf 864776897207730204) (lf 11611185315) (lf 11611185315)) (node (lf 7583965261) (lf 105558217064502) (lf 7583965261) (lf 7583965261)) (node (lf 69826438225983) (lf 6272559594774731063308) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695883) (lf 119852807929867) (lf 8781560015069509140550) (lf 1695883)) (node (lf 4228243495) (lf 123151745204264) (lf 4228243495) (lf 4228243495)) (node (lf 122610379350171) (lf 1144019866924793920) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195173) (lf 972891878117212172) (lf 3195173) (lf 3195173))) (node (node (lf 116558702747780) (lf 136347495235608) (lf 116558702747780) (lf 116558702747780)) (node (lf 12752142490) (lf 94563100704812) (lf 12752142490) (lf 12752142490)) (node (lf 7181492323) (lf 123152148201558) (lf 7181492323) (lf 7181492323)) (node (lf 3359067) (lf 972867689532129302) (lf 3359067) (lf 3359067))) (node (node (lf 4228128799) (lf 1117015860944044056) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 116553870131252) (lf 1630279) (lf 1630279)) (node (lf 140203907735727) (lf 7674521149379438624776) (lf 140203907735727) (lf 140203907735727)) (node (lf 85763786211339) (lf 118759605141536) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 2751602697) (lf 128649974415371) (lf 7674737344151785357360) (lf 2751602697)) (node (lf 95668720124038) (lf 981870486714236956) (lf 95668720124038) (lf 95668720124038)) (node (lf 6107603027) (lf 136347495530550) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 7231817308207136849932) (lf 3293443) (lf 3293443))) (node (node (lf 3288604689) (lf 1117012562409111563) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 123151745384488) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803997) (lf 9150639008433912496192) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 828750302298767380) (lf 3391789) (lf 3391789))) (node (node (lf 18143619768329) (lf 5771788312) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732696719070564040734) (lf 8855301941074556616748) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 65428391780423) (lf 1080983764853375066) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424615) (lf 7305793441184017317910) (lf 3424615) (lf 3424615))) (node (node (lf 14966579351) (lf 981870486713860124) (lf 14966579351) (lf 14966579351)) (node (lf 180325276237832) (lf 1080969471201902644) (lf 180325276237832) (lf 180325276237832)) (node (lf 16175194349) (lf 7674584199774221926408) (lf 16175194349) (lf 16175194349)) (node (lf 123151744958475) (lf 828759099465662500) (lf 123151744958475) (lf 123151744958475)))))) (node (node (node (node (node (lf 155653) (lf 139647037456408) (lf 909828290805055524) (lf 155653)) (node (lf 35736342732825) (lf 1116978477548240924) (lf 35736342732825) (lf 35736342732825)) (node (lf 99739700883462732043010058) (lf 119852807847988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177937) (lf 7305658325498614562824) (lf 16175177937) (lf 16175177937))) (node (node (lf 79174032212100) (lf 139646432870411) (lf 882809992917844030) (lf 79174032212100)) (node (lf 1333091880732508196) (lf 981870487519576092) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698586323) (lf 116555078336566) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 8781343810401557757964) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 1053965465221333003) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 981901273039798312) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332690001999) (lf 1144030862041055308) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391797) (lf 8191075026037589147668) (lf 3391797) (lf 3391797))) (node (node (lf 1261025489527685128) (lf 131948911951896) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 140200686117023) (lf 981879282807177260) (lf 140200686117023) (lf 140200686117023)) (node (lf 13208400238163494748198) (lf 9150666044325327929434) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457387) (lf 972886381230080022) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 7305703377987562766374) (lf 1335431)) (node (lf 123708011454609) (lf 864776894657495068) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495237412451287052) (lf 123151745466420) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 999900281473581064) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 105558217064459) (lf 118760813297738) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 94561490010152) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 131948912361526) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260687) (lf 7010528436916257636364) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 1117024657037197323) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 123152148201512) (lf 1466419) (lf 1466419)) (node (lf 1008928926708908190) (lf 1117021358502264908) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293511) (lf 855785094202769428) (lf 3293511) (lf 3293511))) (node (node (lf 18143888236565) (lf 1053947873035026456) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624206496) (lf 94564845797420) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407411962059) (lf 9372063010803357253738) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506547) (lf 7453223280784909303834) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 131950724382760) (lf 8191237165519779430438) (lf 4630618117)) (node (lf 11476967587) (lf 1008892084880850972) (lf 11476967587) (lf 11476967587)) (node (lf 16040730831) (lf 1144037459110920244) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 8781541966586139164680) (lf 2039929) (lf 2039929))) (node (node (lf 385031) (lf 128649974611979) (lf 972886384317087812) (lf 385031)) (node (lf 1062946280693907596) (lf 119852807651368) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16644833497) (lf 954868680964603968) (lf 16644833497) (lf 16644833497)) (node (lf 3162395) (lf 7305766414088694906892) (lf 3162395) (lf 3162395))) (node (node (lf 46732801187861) (lf 1144000075715018776) (lf 46732801187861) (lf 46732801187861)) (node (lf 1573049) (lf 94563100688428) (lf 1573049) (lf 1573049)) (node (lf 123710025113761) (lf 9150593983432754987092) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375445) (lf 972891878654083092) (lf 3375445) (lf 3375445))) (node (node (lf 121506840682645) (lf 119852807929880) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 1080958476085936172) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 7010429355525432049672) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473791) (lf 7231871362397781671968) (lf 3473791) (lf 3473791)))) (node (node (node (lf 188423) (lf 105557411659783) (lf 882806693846089776) (lf 188423)) (node (lf 56628003282983) (lf 981870486714155036) (lf 56628003282983) (lf 56628003282983)) (node (lf 101553901350691461298487312) (lf 105559961894966) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140204310257855) (lf 7305577262904345001996) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695903) (lf 128649974693899) (lf 1071975471858434118) (lf 1695903)) (node (lf 12819243183) (lf 954868679756480552) (lf 12819243183) (lf 12819243183)) (node (lf 120410684874907) (lf 9150566950839874437184) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 7674521155976508391444) (lf 3227943) (lf 3227943))) (node (node (lf 47830836387863) (lf 954857684640038936) (lf 47830836387863) (lf 47830836387863)) (node (lf 532525) (lf 1053936877918666796) (lf 532525) (lf 532525)) (node (lf 15772442819) (lf 136347495743574) (lf 15772442819) (lf 15772442819)) (node (lf 3277151) (lf 7305703369191469744150) (lf 3277151) (lf 3277151))) (node (node (lf 4228112407) (lf 139646433280024) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 128649974431796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317913600174) (lf 7305604282303086018568) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 9060122648) (lf 7674728328156437577760) (lf 9060122648) (lf 9060122648))))) (node (node (node (node (lf 548875) (lf 85765396856843) (lf 7305766427282834440228) (lf 548875)) (node (lf 53328528744465) (lf 7084324429206577840156) (lf 53328528744465) (lf 53328528744465)) (node (lf 981897982089117834) (lf 131948912148532) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1085498367919390896) (lf 7305676339897124077576) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1138699) (lf 9060401206) (lf 891820490707484740) (lf 1138699)) (node (lf 58826892337187) (lf 9371927859933582409756) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698569875) (lf 6845808694) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 7231844329804901122060) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 1117015860944044043) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 1117009263874179112) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909938719) (lf 119853613269068) (lf 52232909938719) (lf 52232909938719)) (node (lf 3424567) (lf 7674584206371291693076) (lf 3424567) (lf 3424567))) (node (node (lf 10404098780955983101962) (lf 5100716056) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1581121) (lf 1080958476085723180) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 1117015860944093280) (lf 1925227) (lf 1925227)) (node (lf 3309935) (lf 972891878788300822) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597579) (lf 9060139048) (lf 891813892429758502) (lf 1597579)) (node (lf 8265006124671624773776) (lf 981870486713958428) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436465223) (lf 136347495612468) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 7674701293364533772296) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293049477) (lf 1008911878707740736) (lf 1071971072872398928) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 954857684640038952) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990909030104334484) (lf 1144042956669141046) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195157) (lf 8191120057635816423436) (lf 3195157) (lf 3195157))) (node (node (lf 10403111059) (lf 1144050653250650123) (lf 10403111059) (lf 10403111059)) (node (lf 3557187605) (lf 128649974825000) (lf 3557187605) (lf 3557187605)) (node (lf 1144036915530023070) (lf 1144050653250650188) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457353) (lf 118759605043220) (lf 3457353) (lf 3457353))) (node (node (lf 18143888187405) (lf 123151745384472) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 8265123224305089069100) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458493610) (lf 5903588682303826657288) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424633) (lf 7674611231267590848538) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 864785690750451723) (lf 8191291208715307974694) (lf 9463472261)) (node (lf 15235080355) (lf 1116978477548355612) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 139646433280052) (lf 14966972615) (lf 14966972615)) (node (lf 3080313) (lf 8781587002582412951560) (lf 3080313) (lf 3080313))) (node (node (lf 1187979) (lf 139646433067019) (lf 8191291225207982391364) (lf 1187979)) (node (lf 3288719403) (lf 131948911951912) (lf 3288719403) (lf 3288719403)) (node (lf 50033349713947) (lf 9371900858127027437632) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 7674728317161321299980) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670547) (lf 5100601368) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644571321) (lf 1008900880973856812) (lf 16644571321) (lf 16644571321)) (node (lf 123709622460577) (lf 1144030862041202772) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490133) (lf 1071975468502990868) (lf 3490133) (lf 3490133))) (node (node (lf 990879889489084564) (lf 139646433148952) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 9150638997438796218412) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332567638062) (lf 7674512142180183867400) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 9060024331) (lf 7231916398394055458848) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1237127) (lf 116553870114827) (lf 118759605272624) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 954848888681562140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123159329751184) (lf 116553870311478) (lf 123159329751184) (lf 123159329751184)) (node (lf 140204243140798) (lf 8191020978444014092300) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1140957193) (lf 136348770959446) (lf 1071975472126869578) (lf 1140957193)) (node (lf 16040452267) (lf 105559961894952) (lf 16040452267) (lf 16040452267)) (node (lf 990912328639266970) (lf 8855446067257749012544) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424553) (lf 6125012668180596998164) (lf 3424553) (lf 3424553))) (node (node (lf 84023517546408279781031942) (lf 1080958476085461016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 368669) (lf 864785691555921964) (lf 368669) (lf 368669)) (node (lf 1941701) (lf 1117024657037197398) (lf 1941701) (lf 1941701)) (node (lf 3408225) (lf 891813891356016662) (lf 3408225) (lf 3408225))) (node (node (lf 10805829783) (lf 774704900767809564) (lf 10805829783) (lf 10805829783)) (node (lf 13826056326) (lf 105558217064500) (lf 13826056326) (lf 13826056326)) (node (lf 1974385) (lf 7305631303900850290696) (lf 1974385) (lf 1974385)) (node (lf 5100470283) (lf 972886381901168672) (lf 5100470283) (lf 5100470283))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848891969896476) (lf 7453376408669798318116) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 8043555121041219354652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8634058124478159274122) (lf 981901273039798324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 7674638242969750470664) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 123151745204235) (lf 999906881764573252) (lf 614411)) (node (lf 11611234467) (lf 9371954881531346681884) (lf 11611234467) (lf 11611234467)) (node (lf 186922681647172) (lf 1008926169741606966) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178765) (lf 972865489837752332) (lf 3178765) (lf 3178765))) (node (node (lf 7674638256168252833928) (lf 131950455947366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 6845808680) (lf 132503030833297) (lf 132503030833297)) (node (lf 105785658223678075989245982) (lf 123152148201548) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309887) (lf 7305658332095684329492) (lf 3309887) (lf 3309887))) (node (node (lf 120407194837147) (lf 123151745204248) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187619047604256) (lf 8043735273822407524396) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630363545429098538) (lf 9372026976508780085344) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441009) (lf 6051252716781923729434) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7158066364012550996100) (lf 9328836648) (lf 999900283486847014) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1080949679992504348) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 1053962166686400564) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 7453367386077380771848) (lf 8523800679) (lf 8523800679))) (node (node (lf 774704907479523466) (lf 1053947873035026443) (lf 7674728344649111994430) (lf 774704907479523466)) (node (lf 130303739125925) (lf 94564845453352) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426780905495) (lf 105558888251456) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211543) (lf 7305703363693911605260) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 85765531074584) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 1080992560946429992) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556818464) (lf 1117009263874195540) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293515) (lf 7305793440084505690132) (lf 3293515) (lf 3293515))) (node (node (lf 10477894764999764770828) (lf 139646433067032) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6644392003) (lf 9150566939844758159404) (lf 6644392003) (lf 6644392003)) (node (lf 15906726061) (lf 972854494452875272) (lf 15906726061) (lf 15906726061)) (node (lf 3539321) (lf 936849887898239002) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000375941) (lf 1008900880973791243) (lf 7305703380186586021930) (lf 10000375941)) (node (lf 29140078370853) (lf 864776896133988380) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465229) (lf 1117024657037197364) (lf 5436465229) (lf 5436465229)) (node (lf 1941725) (lf 5903624713299868942348) (lf 1941725) (lf 1941725))) (node (node (lf 1695889) (lf 116555078336523) (lf 8781650085962545086532) (lf 1695889)) (node (lf 3154468903) (lf 116553870131240) (lf 3154468903) (lf 3154468903)) (node (lf 1558295504352788506) (lf 1053947873035206720) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211553) (lf 7674755338759085572108) (lf 3211553) (lf 3211553))) (node (node (lf 116558702747794) (lf 123151745089560) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819194011) (lf 1116987273641361452) (lf 12819194011) (lf 12819194011)) (node (lf 1013431976446263456) (lf 1080983764853276758) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424599) (lf 7305631311597431685142) (lf 3424599) (lf 3424599))) (node (node (lf 1302559) (lf 1144034160575987736) (lf 1302559) (lf 1302559)) (node (lf 5167947781) (lf 9372062976718496792620) (lf 5167947781) (lf 5167947781)) (node (lf 132507192090831) (lf 828744803935240200) (lf 132507192090831) (lf 132507192090831)) (node (lf 123154362793995) (lf 882806692772347936) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1677795333) (lf 6845530123) (lf 972885283463266352) (lf 1677795333)) (node (lf 95668720124038) (lf 8855392004271011168284) (lf 95668720124038) (lf 95668720124038)) (node (lf 131956429430928) (lf 6845726774) (lf 131956429430928) (lf 131956429430928)) (node (lf 3195139) (lf 6051225687487578062860) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 119853613269003) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 116553870311464) (lf 1450033) (lf 1450033)) (node (lf 14832853149) (lf 1080969471202213952) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 972862191839690772) (lf 3244331) (lf 3244331))) (node (node (lf 10604437638) (lf 105557411659800) (lf 10604437638) (lf 10604437638)) (node (lf 11732417495893667069982) (lf 8265006130714777223212) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808365639) (lf 8855446081551400173658) (lf 61029808365639) (lf 61029808365639)) (node (lf 3514795) (lf 1071957876451164182) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 85767007567900) (lf 12819095707) (lf 12819095707)) (node (lf 5436383241) (lf 1008911876090232884) (lf 5436383241) (lf 5436383241)) (node (lf 1657386792661942320) (lf 828752500516749320) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 119855827861528) (lf 7305658340891777351716) (lf 119855827861528) (lf 119855827861528))))) (node (node (node (node (lf 1335429) (lf 1008892084880637963) (lf 8191291207615796346916) (lf 1335429)) (node (lf 123708011454623) (lf 8855211860285916020764) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535388872717) (lf 1080980466318344244) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 891813890416492552) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 131950455947318) (lf 118760544862278) (lf 1663115)) (node (lf 8633859947400709554314) (lf 9150638988642703196188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530389) (lf 1053965465221333046) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326221) (lf 7674593209172499939340) (lf 3326221) (lf 3326221))) (node (node (lf 3422724115) (lf 136348770959462) (lf 3422724115) (lf 3422724115)) (node (lf 1080961229026328720) (lf 1008926169741606952) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 140202833862815) (lf 128649974825036) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457347) (lf 972870987932844052) (lf 3457347) (lf 3457347))) (node (node (lf 14698143899) (lf 105558888153112) (lf 14698143899) (lf 14698143899)) (node (lf 106115288670369) (lf 9150539918246993887276) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407546245347) (lf 1117024657037197414) (lf 131407546245347) (lf 131407546245347)) (node (lf 3359091) (lf 7305631313796454940698) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 128651921014824) (lf 7305793449980110340134) (lf 2483101701)) (node (lf 2886000675) (lf 85767007682588) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 123152148201524) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7453376393276635529224) (lf 7986798647) (lf 7986798647))) (node (node (lf 385041) (lf 9060401228) (lf 8191246185913173721150) (lf 385041)) (node (lf 130304007577741) (lf 105557411659816) (lf 130304007577741) (lf 130304007577741)) (node (lf 136904298930389) (lf 1116998268757835840) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 891813890684928012) (lf 3326231) (lf 3326231))) (node (node (lf 29139004497941) (lf 85768752300056) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578662) (lf 1144046255204073512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025212113) (lf 9371927890719907987540) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440973) (lf 7674737328758622568468) (lf 3440973) (lf 3440973))) (node (node (lf 86322065875085) (lf 1053958868151468056) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 8855446056262632734764) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 6051198663690790535176) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 972886381498515482) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 1080958476085461003) (lf 999900283755282474) (lf 13221666949)) (node (lf 11611185285) (lf 8633941003393546321948) (lf 11611185285) (lf 11611185285)) (node (lf 5436448785) (lf 954868679756480566) (lf 5436448785) (lf 5436448785)) (node (lf 1720444884563640414) (lf 6493920523659648335884) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302663) (lf 123154362794070) (lf 972891882009526342) (lf 1302663)) (node (lf 7449468967) (lf 6845546536) (lf 7449468967) (lf 7449468967)) (node (lf 121510733439179) (lf 8265123235300205346880) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227941) (lf 8781650055176219508748) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 139646432772120) (lf 1237015) (lf 1237015)) (node (lf 12752076954) (lf 954857684640120876) (lf 12752076954) (lf 12752076954)) (node (lf 7181459523) (lf 1080987063388209238) (lf 7181459523) (lf 7181459523)) (node (lf 3391835) (lf 828753600967917590) (lf 3391835) (lf 3391835))) (node (node (lf 6375612447) (lf 1144037459110920216) (lf 6375612447) (lf 6375612447)) (node (lf 5839052867) (lf 5771804724) (lf 5839052867) (lf 5839052867)) (node (lf 140203773485263) (lf 972859992011096072) (lf 140203773485263) (lf 140203773485263)) (node (lf 2684551175) (lf 999900283084193824) (lf 2684551175) (lf 2684551175)))) (node (node (node (lf 2751668233) (lf 128652189450292) (lf 972886382974910512) (lf 2751668233)) (node (lf 26940786663461) (lf 85768752775196) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704933395) (lf 139646433067062) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 1144034160575987719) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 6845726760) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008927827197329564) (lf 9371999937318829768768) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178801) (lf 7231844334202947633172) (lf 3178801) (lf 3178801))) (node (node (lf 18143619751945) (lf 119852807651352) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575599) (lf 9150449846254446313516) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 1117012562409209946) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 7674728322658879438870) (lf 3457383) (lf 3457383))) (node (node (lf 14966841503) (lf 1008892084880736284) (lf 14966841503) (lf 14966841503)) (node (lf 180325276221448) (lf 1116998268757737524) (lf 180325276221448) (lf 180325276221448)) (node (lf 132507192107217) (lf 972867688592605192) (lf 132507192107217) (lf 132507192107217)) (node (lf 9060532248) (lf 7305703376888051138596) (lf 9060532248) (lf 9060532248)))))) (node (node (node (node (node (lf 286725) (lf 85764591550471) (lf 936849888569327652) (lf 286725)) (node (lf 53328528777241) (lf 1144000075715117084) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 123151745384500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177905) (lf 7674593206973476683784) (lf 16175177905) (lf 16175177905))) (node (node (lf 9195012228) (lf 105557411676167) (lf 891817192172601406) (lf 9195012228)) (node (lf 1333091880732508168) (lf 8634058096983858167836) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14295916739) (lf 1080980466318344246) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 6051252709085342334988) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 1080987064931844192) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 1008922871206674472) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 69825498701911) (lf 6845808716) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 6272631656766815633428) (lf 3522869) (lf 3522869))) (node (node (lf 1261025489527668744) (lf 136347495333912) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 17114325167) (lf 1008900880974053420) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012120989734) (lf 9372026973210245202010) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506539) (lf 8191246163922941165590) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597575) (lf 3489988615) (lf 972874287675736102) (lf 1597575)) (node (lf 864779649745649808) (lf 85767007666204) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1495239061920055308) (lf 6845808692) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1728691) (lf 1071957875511640072) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 105558888153095) (lf 1071967774337515594) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 94561624227880) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217476) (lf 136347495743542) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3293455) (lf 7305676342096147333132) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 1117024658312331376) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1080987063388209192) (lf 3691421747) (lf 3691421747)) (node (lf 1144037465621479582) (lf 1144042956669141068) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3342663) (lf 882806691967041556) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236557) (lf 1080969471201902616) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 1080958476085805100) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407411765419) (lf 9372063014101892137072) (lf 131407411765419) (lf 131407411765419)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 136348502523944) (lf 7674737338654227218470) (lf 2483200005)) (node (lf 12013838499) (lf 85768752513052) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 128649974825012) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 7674755336560062316552) (lf 25233924214) (lf 25233924214))) (node (node (lf 385055) (lf 131948912148491) (lf 8191246189211708604484) (lf 385055)) (node (lf 1062944631225090188) (lf 123151745187880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136354476007636) (lf 8634031095177303195712) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195163) (lf 7453340366678639755276) (lf 3195163) (lf 3195163))) (node (node (lf 46732801122309) (lf 94560953106456) (lf 46732801122309) (lf 46732801122309)) (node (lf 16644571321) (lf 954857684640104492) (lf 16644571321) (lf 16644571321)) (node (lf 123709890961617) (lf 9371954912317672259668) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391829) (lf 8191291198819703324692) (lf 3391829) (lf 3391829))) (node (node (lf 121506840682637) (lf 123151745466392) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 1116987273641771052) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833839) (lf 7231790284410349322248) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506559) (lf 7305658338692754096160) (lf 3506559) (lf 3506559)))) (node (node (node (lf 319495) (lf 105557411659787) (lf 891813893100847152) (lf 319495)) (node (lf 56628540153895) (lf 85768752693276) (lf 56628540153895) (lf 56628540153895)) (node (lf 132506252353743) (lf 1053947873035026486) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773386943) (lf 7453151215494289850380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695919) (lf 131948912230411) (lf 8781650087062056714310) (lf 1695919)) (node (lf 16040468655) (lf 105558888153128) (lf 16040468655) (lf 16040468655)) (node (lf 999920078253867210) (lf 9371927879724791709760) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260711) (lf 972859992816402452) (lf 3260711) (lf 3260711))) (node (node (lf 47832447000599) (lf 94563771711512) (lf 47832447000599) (lf 47832447000599)) (node (lf 532509) (lf 1080958476085542956) (lf 532509) (lf 532509)) (node (lf 15772442787) (lf 139646433280086) (lf 15772442787) (lf 15772442787)) (node (lf 3318163) (lf 972874286601994262) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 1117021358502264856) (lf 6375596055) (lf 6375596055)) (node (lf 113263053914246) (lf 131948911968308) (lf 113263053914246) (lf 113263053914246)) (node (lf 9372026984762365821102) (lf 7674539163777948139528) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 9060139032) (lf 972885282389524512) (lf 9060139032) (lf 9060139032))))) (node (node (node (node (lf 286739) (lf 85765531074571) (lf 7674701308757696561188) (lf 286739)) (node (lf 53330676293657) (lf 774704902915325980) (lf 53330676293657) (lf 53330676293657)) (node (lf 1053955576127045770) (lf 136347495530548) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 974947) (lf 972870987127537672) (lf 974947) (lf 974947))) (node (node (lf 106507) (lf 119855827861558) (lf 909834889216999492) (lf 106507)) (node (lf 10994466657705893576714) (lf 1008892085283848220) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981901281160872082) (lf 131948912230454) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227913) (lf 7305631306099873546252) (lf 3227913) (lf 3227913))) (node (node (lf 11879587985) (lf 1144037459110920199) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 1144030862041055272) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364418639) (lf 1080983764853276748) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522871) (lf 972867689397911572) (lf 3522871) (lf 3522871))) (node (node (lf 85232590831888008332066826) (lf 116553870131224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 1116987273641558060) (lf 4362592289) (lf 4362592289)) (node (lf 61030076801067) (lf 1144037459110969440) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342703) (lf 8191291199919214952470) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335443) (lf 3624206347) (lf 909828290939273254) (lf 1335443)) (node (lf 1008911880453079184) (lf 1008892084880834588) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6376005711) (lf 139646433148980) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 972881982243979272) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 1008911876090232843) (lf 122060287705182) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 94563771711528) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573102740) (lf 1117024657037197366) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3227925) (lf 8781415867995595816972) (lf 3227925) (lf 3227925))) (node (node (lf 12013723795) (lf 85764591550488) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 131948912361512) (lf 3557072917) (lf 3557072917)) (node (lf 1843297) (lf 981901273039814740) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 999900282278887444) (lf 3162443) (lf 3162443))) (node (node (lf 2214830101) (lf 6845726744) (lf 2214830101) (lf 2214830101)) (node (lf 5033746499) (lf 981879283612598316) (lf 5033746499) (lf 5033746499)) (node (lf 1062978719843958954) (lf 7231754255613330292744) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3449251) (lf 8191120065332397817882) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 94563100622859) (lf 8781587019075087368230) (lf 10000343173)) (node (lf 15235113123) (lf 1144000075715231772) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 1080992560946430004) (lf 16040714439) (lf 16040714439)) (node (lf 16712130745) (lf 999917873659625480) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187975) (lf 116557292945492) (lf 8781587035567761784900) (lf 1187975)) (node (lf 3288719399) (lf 136347495333928) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275530) (lf 981890277923536960) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326235) (lf 7674737324360576057356) (lf 3326235) (lf 3326235))) (node (node (lf 117108525670533) (lf 116553870016536) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644571321) (lf 94564845518892) (lf 16644571321) (lf 16644571321)) (node (lf 1013431976714764496) (lf 9150666041026793046100) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3539285) (lf 7305604289999667413014) (lf 3539285) (lf 3539285))) (node (node (lf 990879889489084556) (lf 1008926169741606936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5167947843) (lf 9371999926323713490988) (lf 5167947843) (lf 5167947843)) (node (lf 110621361578709332299202606) (lf 972858892499451912) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 9060139019) (lf 7305703374689027883040) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 1368199) (lf 9060401204) (lf 7305766433879904206896) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 8265096193911231774748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 131955422773392) (lf 5771984950) (lf 131955422773392) (lf 131955422773392)) (node (lf 140203706269886) (lf 8781316788803793485836) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214731789) (lf 139647037456470) (lf 999917878491463760) (lf 2214731789)) (node (lf 12819226791) (lf 1080969471201902632) (lf 12819226791) (lf 12819226791)) (node (lf 999919527894007962) (lf 9150593972437638709312) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457321) (lf 7231817312605183361044) (lf 3457321) (lf 3457321))) (node (node (lf 86871553228934) (lf 1116987273641295896) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 1941669) (lf 1144046255204073558) (lf 1941669) (lf 1941669)) (node (lf 3440993) (lf 936849887629803542) (lf 3440993) (lf 3440993))) (node (node (lf 12819112095) (lf 85765396955164) (lf 12819112095) (lf 12819112095)) (node (lf 5436399685) (lf 954868679756480564) (lf 5436399685) (lf 5436399685)) (node (lf 62129856716849) (lf 7674566185375712411656) (lf 62129856716849) (lf 62129856716849)) (node (lf 116557292929048) (lf 972891879459389472) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 1106053) (lf 954848888546885643) (lf 7674737337554715590692) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 8264916049926136627228) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921925) (lf 1008922871206674484) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 972874285662470152) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 9060532278) (lf 1071964475802632260) (lf 1155211)) (node (lf 15772000427) (lf 1053928081826037788) (lf 15772000427) (lf 15772000427)) (node (lf 186922681647124) (lf 1080983764853276726) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195149) (lf 828752500785184780) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 131948912361483) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 128649974693928) (lf 132504104607889) (lf 132504104607889)) (node (lf 123710025195727) (lf 1080987063388209228) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 7674593213570546450452) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 6845546520) (lf 10537361555) (lf 10537361555)) (node (lf 106115691389105) (lf 8265096202707324796972) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545428901930) (lf 9372063005305799114848) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457393) (lf 6125039693076896153626) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 119855827861544) (lf 1071957877524906022) (lf 1089541)) (node (lf 2885984291) (lf 1116978477548339228) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 1080983764853276724) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 7674728314962298044424) (lf 8523800663) (lf 8523800663))) (node (node (lf 774704907278172292) (lf 1080969471201902603) (lf 8191237178713918963774) (lf 774704907278172292)) (node (lf 130303739125901) (lf 1080958476085461032) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856248672326) (lf 981890277923455040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227927) (lf 7453277316283856453644) (lf 3227927) (lf 3227927))) (node (node (lf 7748434236364146507923) (lf 864776894657298456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1117021358502264872) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457250336) (lf 1144030862041071700) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342667) (lf 7453367392674450538516) (lf 3342667) (lf 3342667))) (node (node (lf 88521223397525) (lf 116554004594712) (lf 88521223397525) (lf 88521223397525)) (node (lf 97322144410151951708749891) (lf 9371927868729675431980) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1974509) (lf 5534689829625983565832) (lf 1974509) (lf 1974509)) (node (lf 3187075) (lf 118759605092378) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 1008900883859898412) (lf 882806693443436586) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 8043645193033766928412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7583965263) (lf 1144046255204073524) (lf 7583965263) (lf 7583965263)) (node (lf 1933532) (lf 6051198665889813790732) (lf 1933532) (lf 1933532))) (node (node (lf 1302667) (lf 1117009263874179083) (lf 7674755370644922777670) (lf 1302667)) (node (lf 4228243499) (lf 5771804712) (lf 4228243499) (lf 4228243499)) (node (lf 12765570287405265141786) (lf 1080969471202082880) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244321) (lf 8191264172823892541452) (lf 3244321) (lf 3244321))) (node (node (lf 116558232961156) (lf 6845431832) (lf 116558232961156) (lf 116558232961156)) (node (lf 12013887643) (lf 1144008871808237612) (lf 12013887643) (lf 12013887643)) (node (lf 1013430876934635680) (lf 1117012562409111638) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3490135) (lf 972865490508840982) (lf 3490135) (lf 3490135))) (node (node (lf 2214846491) (lf 123152148201496) (lf 2214846491) (lf 2214846491)) (node (lf 14295801989) (lf 105557411676212) (lf 14295801989) (lf 14295801989)) (node (lf 132507192090799) (lf 7231799291609604079624) (lf 132507192090799) (lf 132507192090799)) (node (lf 9060532235) (lf 891813892027105312) (lf 9060532235) (lf 9060532235)))) (node (node (node (lf 2751537157) (lf 128649974415367) (lf 8191237171017337569328) (lf 2751537157)) (node (lf 11208507526) (lf 9150539909450900865052) (lf 11208507526) (lf 11208507526)) (node (lf 1728595) (lf 128649974612022) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 6125012663782550487052) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 1053962166686400523) (lf 3288473609) (lf 3288473609)) (node (lf 26941189365801) (lf 5771984936) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101305045) (lf 1116998268758048832) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 6051252713483388846100) (lf 3309867) (lf 3309867))) (node (node (lf 18143619768341) (lf 5100699672) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719620923834398) (lf 864785693300752428) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 61029808365607) (lf 9150593986731289870426) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359079) (lf 7305766419586253045782) (lf 3359079) (lf 3359079))) (node (node (lf 14966579355) (lf 954848888546983964) (lf 14966579355) (lf 14966579355)) (node (lf 180325276237892) (lf 105559961894964) (lf 180325276237892) (lf 180325276237892)) (node (lf 1657386792661942320) (lf 7231862342004387381256) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 119852807421963) (lf 972868789983297572) (lf 119852807421963) (lf 119852807421963))))) (node (node (node (node (lf 1597573) (lf 85768752300043) (lf 999917875538673700) (lf 1597573)) (node (lf 106113677893777) (lf 9150359765465805717532) (lf 106113677893777) (lf 106113677893777)) (node (lf 1495239061920104516) (lf 1117009263874179124) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 909828288926007304) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 131948911968267) (lf 999907981276201030) (lf 1155085)) (node (lf 1417261) (lf 9371999917527620468764) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 1080987063388209206) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162383) (lf 972868788372684812) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 139646433280011) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 1080983764853276712) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202699612367) (lf 131948912361548) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211591) (lf 7231916391796985692180) (lf 3211591) (lf 3211591))) (node (node (lf 14698111123) (lf 981890277923356696) (lf 14698111123) (lf 14698111123)) (node (lf 869299194036617376) (lf 9371900847131911159852) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407546245323) (lf 1144046255204073574) (lf 131407546245323) (lf 131407546245323)) (node (lf 3391859) (lf 7453205266386399789082) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 128649974317067) (lf 7453367402570055188518) (lf 4630585349)) (node (lf 3422871587) (lf 954848888547098652) (lf 3422871587) (lf 3422871587)) (node (lf 14027448523) (lf 1053965465221333044) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 7674737322161552801800) (lf 7986667575) (lf 7986667575))) (node (node (lf 647185) (lf 119852807847947) (lf 8781587032269226901566) (lf 647185)) (node (lf 130303739076749) (lf 5100699688) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354476007636) (lf 1144019866924712000) (lf 136354476007636) (lf 136354476007636)) (node (lf 3424537) (lf 909828289194442764) (lf 3424537) (lf 3424537))) (node (node (lf 46731190542357) (lf 1053928081825431576) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 1144050653250650152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025212065) (lf 1008922871609426004) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457357) (lf 972886381095862292) (lf 3457357) (lf 3457357))) (node (node (lf 121506572230805) (lf 1080980466318344216) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 9150593961442522431532) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 6124985639985762959368) (lf 62129856929895) (lf 62129856929895)) (node (lf 3383707) (lf 7674755346455666966554) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 1116987273641295883) (lf 7305793452179133595690) (lf 13221798021)) (node (lf 94569074278532) (lf 8855301932278463594524) (lf 94569074278532) (lf 94569074278532)) (node (lf 62128917192781) (lf 105558888153142) (lf 62128917192781) (lf 62128917192781)) (node (lf 1720444884563640382) (lf 828743704692031500) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433735) (lf 123151745466379) (lf 8191291226307494019142) (lf 1433735)) (node (lf 7449600047) (lf 128649974431784) (lf 7449600047) (lf 7449600047)) (node (lf 121510733373595) (lf 981890278728876096) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260709) (lf 828744804740546580) (lf 3260709) (lf 3260709))) (node (node (lf 30238247673875) (lf 94561490010136) (lf 30238247673875) (lf 30238247673875)) (node (lf 11946770586) (lf 94563771793452) (lf 11946770586) (lf 11946770586)) (node (lf 1925347) (lf 1144037459110920278) (lf 1925347) (lf 1925347)) (node (lf 3440987) (lf 7305658333195195957270) (lf 3440987) (lf 3440987))) (node (node (lf 2080595991) (lf 128649974824984) (lf 2080595991) (lf 2080595991)) (node (lf 5839118407) (lf 119852807667764) (lf 5839118407) (lf 5839118407)) (node (lf 140203773485231) (lf 5903651732698609958920) (lf 140203773485231) (lf 140203773485231)) (node (lf 9060024344) (lf 1071957877122252832) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 79790579942186610048679940) (lf 131948911951883) (lf 972891880533131312) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 1080949679992782876) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107619411) (lf 116554004594742) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 1144034160575987723) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 131948912148520) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826911) (lf 9372062987713613070400) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7305631310497920057364) (lf 3211569) (lf 3211569))) (node (node (lf 10330320810210796666888) (lf 123151745187864) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 65427854647335) (lf 1144034160576086106) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359083) (lf 972885281718435862) (lf 3359083) (lf 3359083))) (node (node (lf 1318945) (lf 85768752398364) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1144019866924613684) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 6494001586253917896712) (lf 16175194321) (lf 16175194321)) (node (lf 131950455947288) (lf 972874287541518372) (lf 131950455947288) (lf 131950455947288)))))) (node (node (node (node (node (lf 155659) (lf 85764591550475) (lf 118759605174308) (lf 155659)) (node (lf 53328528777233) (lf 774704901304713244) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385788735498) (lf 6845726772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057660081) (lf 972868788104249352) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9664798854) (lf 9060319286) (lf 936853188446388286) (lf 9664798854)) (node (lf 1333091880732491784) (lf 8855419025868775440412) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14295916691) (lf 1144030862041055286) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 6125039685380314759180) (lf 3383707) (lf 3383707))) (node (node (lf 10805715081) (lf 1080987063388209163) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 116555078336552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232909938767) (lf 136347495612492) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 6493992585651732906004) (lf 3359031) (lf 3359031))) (node (node (lf 1269787) (lf 139646432870424) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 94564845715500) (lf 17114325151) (lf 17114325151)) (node (lf 2040049) (lf 9372063002007264231514) (lf 2040049) (lf 2040049)) (node (lf 3162479) (lf 7674755344256643710998) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1204363) (lf 3489988619) (lf 855785095410728998) (lf 1204363)) (node (lf 1008894837821505680) (lf 954848888547082268) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1695823) (lf 128649974693940) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 7231979435594699227144) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 81000834017453136196747268) (lf 105562176667712) (lf 118761215950928) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 864785690750451752) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573217428) (lf 139646433280054) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 1144046255808168048) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 1117015860944044072) (lf 1466531) (lf 1466531)) (node (lf 9371954918371161129118) (lf 1117024657037197388) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408201) (lf 891813891221798932) (lf 3408201) (lf 3408201))) (node (node (lf 15944730714125) (lf 1116998268757737496) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1116987273641639980) (lf 1597507) (lf 1597507)) (node (lf 1071986469458690250) (lf 5460866824533992112136) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3375481) (lf 7453232287984164061210) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 136348770959400) (lf 972886382303821862) (lf 4630683653)) (node (lf 11476983971) (lf 1053928081825644572) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 131948912361524) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 972891877848776712) (lf 25233924214) (lf 25233924214))) (node (node (lf 647215) (lf 136347495530503) (lf 8781541999571487998020) (lf 647215)) (node (lf 1062946280693858444) (lf 6845530152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794139) (lf 8855392024062220468288) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 972881982512414732) (lf 3244315) (lf 3244315))) (node (node (lf 83417800140907063963435012) (lf 3489988632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16644571321) (lf 94563771777068) (lf 16644571321) (lf 16644571321)) (node (lf 123709890961569) (lf 1080980466318491732) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424597) (lf 8781587009179482718228) (lf 3424597) (lf 3424597))) (node (node (lf 121506572181645) (lf 6845808664) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 1144008871808647212) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 7305577260705321746440) (lf 69826438291535) (lf 69826438291535)) (node (lf 9059893259) (lf 7305676353091263610912) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 581639) (lf 5100699659) (lf 909828291610361904) (lf 581639)) (node (lf 30239724199971) (lf 1116978477548535836) (lf 30239724199971) (lf 30239724199971)) (node (lf 132506252353681) (lf 1080969471201902646) (lf 132506252353681) (lf 132506252353681)) (node (lf 140204243271902) (lf 7674512144379207122956) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 7600842271574581133446) (lf 136348502523990) (lf 8191291228506517274698) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 981890277923356712) (lf 11745452199) (lf 11745452199)) (node (lf 999920078253867162) (lf 1008911876493148224) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309863) (lf 8191029990041315360788) (lf 3309863) (lf 3309863))) (node (node (lf 84022336846697872777953286) (lf 981879282806915096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 434221) (lf 1116987273641377836) (lf 434221) (lf 434221)) (node (lf 1859781) (lf 1117021358502264918) (lf 1859781) (lf 1859781)) (node (lf 3342687) (lf 855785094336987158) (lf 3342687) (lf 3342687))) (node (node (lf 6375858207) (lf 1144042956669141016) (lf 6375858207) (lf 6375858207)) (node (lf 113263053914246) (lf 136347495350324) (lf 113263053914246) (lf 113263053914246)) (node (lf 1144046262788145326) (lf 828750301493461000) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 105562176487448) (lf 8191237162221244547104) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 548883) (lf 864776894657298443) (lf 8191210142822503530532) (lf 548883)) (node (lf 87045020344130017658339344) (lf 7822194192156302082076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1053962173398212746) (lf 139646433067060) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 974931) (lf 828759097586614280) (lf 974931) (lf 974931))) (node (node (lf 221195) (lf 119852807667723) (lf 936856486981271620) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8634085118581622439964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 136347495612470) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 7453205258689818394636) (lf 3260681) (lf 3260681))) (node (node (lf 14027071633) (lf 1144037459110920203) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 119852807929896) (lf 106114751766673) (lf 106114751766673)) (node (lf 105785658228184424664121374) (lf 1117012562409111628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162431) (lf 828753600833699860) (lf 3162431) (lf 3162431))) (node (node (lf 10404368998033136959498) (lf 5771804696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 1144008871808434220) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 9150639026026098540640) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 8781587010278994346006) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597587) (lf 9060319272) (lf 936849888703545382) (lf 1597587)) (node (lf 1008911880453062800) (lf 85768752496668) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449747535) (lf 1008926169741606964) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 8191210127429340741640) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 105562176798784) (lf 130856380727406) (lf 702640716170477700)) (node (lf 97318390292621) (lf 981879282806915112) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 1144046255204073526) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277077) (lf 828759097855049740) (lf 3277077) (lf 3277077))) (node (node (lf 14161207443) (lf 774704900767711256) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 136347495743528) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332689952801) (lf 1008922871206690900) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 1071957876316946452) (lf 3195211) (lf 3195211))) (node (node (lf 2214830093) (lf 131948912148504) (lf 2214830093) (lf 2214830093)) (node (lf 5570617411) (lf 8634058105779951190060) (lf 5570617411) (lf 5570617411)) (node (lf 16175177963) (lf 7305541231908302716936) (lf 16175177963) (lf 16175177963)) (node (lf 3473785) (lf 7453277323980437848090) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074084997) (lf 954857684640038923) (lf 999917875672891430) (lf 11074084997)) (node (lf 1351717) (lf 864776895462899740) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 1117021358502264884) (lf 16040845519) (lf 16040845519)) (node (lf 16711884985) (lf 5534689831825006821388) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302673) (lf 116554004594699) (lf 999917877686157380) (lf 1302673)) (node (lf 4228259887) (lf 139646432870440) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275482) (lf 1008911876090413120) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440925) (lf 972886380558991372) (lf 3440925) (lf 3440925))) (node (node (lf 85771907383428) (lf 5771690008) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819259563) (lf 1053936877918650412) (lf 12819259563) (lf 12819259563)) (node (lf 1013431976714764448) (lf 9372062998708729348180) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359063) (lf 972862191973908502) (lf 3359063) (lf 3359063))) (node (node (lf 990878240020267148) (lf 119853613269016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704818755) (lf 9150666019036560490540) (lf 5704818755) (lf 5704818755)) (node (lf 110621361574202983892762670) (lf 8191020976244990836744) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 9060319243) (lf 972874287273082912) (lf 9060319243) (lf 9060319243)))) (node (node (node (lf 1630343) (lf 5771788299) (lf 7305793455477668479024) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 954848889755303964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069898670224) (lf 119852807847990) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1148553160883421374) (lf 7305586270103599759372) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3288473613) (lf 139646433148939) (lf 1071975472529522768) (lf 3288473613)) (node (lf 16040452263) (lf 1116998268757737512) (lf 16040452263) (lf 16040452263)) (node (lf 15101305051) (lf 9371954901322555981888) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 7305604288900155785236) (lf 3162411) (lf 3162411))) (node (node (lf 86871553228934) (lf 1144008871808172056) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956087) (lf 864785692227010604) (lf 69823350956087) (lf 69823350956087)) (node (lf 1613989) (lf 1144050653250650198) (lf 1613989) (lf 1613989)) (node (lf 3473761) (lf 118759605059606) (lf 3473761) (lf 3473761))) (node (node (lf 14966595743) (lf 85765531172892) (lf 14966595743) (lf 14966595743)) (node (lf 4765294601) (lf 105558888153140) (lf 4765294601) (lf 4765294601)) (node (lf 202317723713616) (lf 972865489569316872) (lf 202317723713616) (lf 202317723713616)) (node (lf 116553869885451) (lf 999917875270238240) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 1138821) (lf 85767678558219) (lf 972886382169604132) (lf 1138821)) (node (lf 106113677910173) (lf 774704904660156444) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535388921869) (lf 116555078336564) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 855785093397463048) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 6845546507) (lf 909835988728627270) (lf 1269899)) (node (lf 15772016811) (lf 1080949679992913948) (lf 15772016811) (lf 15772016811)) (node (lf 1531270608053633044) (lf 1117012562409111606) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 828753600296828940) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 136348502524006) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 131948912230440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202833862875) (lf 1117015860944044108) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440961) (lf 972868788909555732) (lf 3440961) (lf 3440961))) (node (node (lf 120407060603027) (lf 131948911968280) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389089) (lf 8634031084182186917932) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630361895557480490) (lf 1117021358502264934) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 6272613645666841002010) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 123154362794024) (lf 7305766428382346068006) (lf 872488965)) (node (lf 3422855203) (lf 1144000075715215388) (lf 3422855203) (lf 3422855203)) (node (lf 6375989319) (lf 1117012562409111604) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 972885280778911752) (lf 8523800631) (lf 8523800631))) (node (node (lf 139275) (lf 1116998268757737483) (lf 7674737351848366751806) (lf 139275)) (node (lf 97318390243469) (lf 1116987273641295912) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 1008911876090331200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277079) (lf 972874285930905612) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 954848888546885656) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 1144042956669141032) (lf 65424633159703) (lf 65424633159703)) (node (lf 193520556703776) (lf 8265123246295321624660) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375437) (lf 7674728321559367811092) (lf 3375437) (lf 3375437))) (node (node (lf 88521223397517) (lf 1008922871206674456) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 1008900881376870444) (lf 13356277955) (lf 13356277955)) (node (lf 16175177901) (lf 5682263782215928414216) (lf 16175177901) (lf 16175177901)) (node (lf 3219847) (lf 7674701303260138422298) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 94564845453323) (lf 936849888971980842) (lf 13221601413)) (node (lf 10773096719422698307588) (lf 8265006121918684200988) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6510223437) (lf 1144050653250650164) (lf 6510223437) (lf 6510223437)) (node (lf 2089087) (lf 6124985642184786214924) (lf 2089087) (lf 2089087))) (node (node (lf 1433739) (lf 119855827861590) (lf 972888583474593862) (lf 1433739)) (node (lf 7449468971) (lf 119852807667752) (lf 7449468971) (lf 7449468971)) (node (lf 122610379350219) (lf 1116998268757917760) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277089) (lf 8781559983183671934988) (lf 3277089) (lf 3277089))) (node (node (lf 954848892909928580) (lf 131948911853592) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752142506) (lf 864785690750533676) (lf 12752142506) (lf 12752142506)) (node (lf 1859683) (lf 1144034160575987798) (lf 1859683) (lf 1859683)) (node (lf 3539287) (lf 7305649325995941199894) (lf 3539287) (lf 3539287))) (node (node (lf 2214846487) (lf 1080987063388209176) (lf 2214846487) (lf 2214846487)) (node (lf 116561454579844) (lf 5100716084) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203907735759) (lf 7305586267904576503816) (lf 140203907735759) (lf 140203907735759)) (node (lf 85770966892568) (lf 936849888300892192) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1677860873) (lf 128651921014836) (lf 7453376415266868084784) (lf 1677860873)) (node (lf 11678310534) (lf 9371900838335818137628) (lf 11678310534) (lf 11678310534)) (node (lf 5839167571) (lf 131948912148534) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 6272586616372495335436) (lf 3260675) (lf 3260675))) (node (node (lf 5435957257) (lf 1080983764853276683) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622121) (lf 119852807847976) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101304989) (lf 1144019866924924992) (lf 15101304989) (lf 15101304989)) (node (lf 3326251) (lf 6125039689778361270292) (lf 3326251) (lf 3326251))) (node (node (lf 13745439023113) (lf 116553870114840) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251527134608588390430) (lf 8633941012189639344172) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 56631493189671) (lf 9371954915616207143002) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408231) (lf 972881983183503382) (lf 3408231) (lf 3408231))) (node (node (lf 12819095703) (lf 85767678656540) (lf 12819095703) (lf 12819095703)) (node (lf 180324605132808) (lf 1053947873035026484) (lf 180324605132808) (lf 180324605132808)) (node (lf 202317723467824) (lf 7305649318299359805448) (lf 202317723467824) (lf 202317723467824)) (node (lf 123154362794008) (lf 828755800930730020) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1138823) (lf 1053928081825431563) (lf 828755801064947750) (lf 1138823)) (node (lf 123705863938193) (lf 9371720694350722990108) (lf 123705863938193) (lf 123705863938193)) (node (lf 12248998395249496195084) (lf 1144030862041055284) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023603) (lf 936849886690279432) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 136348502523958) (lf 1071965575314260038) (lf 42334217805837)) (node (lf 26941055131685) (lf 9150666010240467468316) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237781) (lf 1117015860944044086) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211535) (lf 8191102043237306908684) (lf 3211535) (lf 3211535))) (node (node (lf 3422740499) (lf 1117021358502264843) (lf 3422740499) (lf 3422740499)) (node (lf 1080969475564880016) (lf 1117012562409111592) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 140202699612319) (lf 136347495743564) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227975) (lf 7305703368091958116372) (lf 3227975) (lf 3227975))) (node (node (lf 8043492070650799079562) (lf 1008911876090232856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624272048) (lf 981879282807259180) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407546245291) (lf 1144050653250650214) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424627) (lf 7674566195271317061658) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409392645) (lf 128652189450280) (lf 7674728331454972461094) (lf 1409392645)) (node (lf 6644097059) (lf 85767678771228) (lf 6644097059) (lf 6644097059)) (node (lf 14027448519) (lf 1080987063388209204) (lf 14027448519) (lf 14027448519)) (node (lf 17114800375) (lf 972886380290555912) (lf 17114800375) (lf 17114800375))) (node (node (lf 385035) (lf 123154362794060) (lf 8781650082664010203198) (lf 385035)) (node (lf 792728653582860428) (lf 116553870114856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15034163412) (lf 954868679890862144) (lf 15034163412) (lf 15034163412)) (node (lf 3490073) (lf 936849886958714892) (lf 3490073) (lf 3490073))) (node (node (lf 29138736029701) (lf 1080949679992307736) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512780695877238806) (lf 94561624293420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025179345) (lf 8634085149367948017748) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490125) (lf 8191246162823429537812) (lf 3490125) (lf 3490125))) (node (node (lf 121506572230797) (lf 1117009263874179096) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 9371954890327439704108) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574827) (lf 6493920521460625080328) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408255) (lf 7305649331493499338784) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1105927) (lf 1144008871808172043) (lf 7674728333653995716650) (lf 1105927)) (node (lf 30239321546787) (lf 9150449837458353291292) (lf 30239321546787) (lf 30239321546787)) (node (lf 7584096337) (lf 981890277923356726) (lf 7584096337) (lf 7584096337)) (node (lf 1720444884563509310) (lf 7010429357724455305228) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695879) (lf 9060532310) (lf 8781587036667273412678) (lf 1695879)) (node (lf 11879702699) (lf 131948911968296) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 8634058116775067467840) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 7231799298206673846292) (lf 3162407) (lf 3162407))) (node (node (lf 47830433718291) (lf 864785690750451736) (lf 47830433718291) (lf 47830433718291)) (node (lf 104465551409306) (lf 981879282806997036) (lf 104465551409306) (lf 104465551409306)) (node (lf 1859779) (lf 128649974825046) (lf 1859779) (lf 1859779)) (node (lf 3473755) (lf 972868789043773462) (lf 3473755) (lf 3473755))) (node (node (lf 4228112411) (lf 131948912361496) (lf 4228112411) (lf 4228112411)) (node (lf 6912860231) (lf 123151745204276) (lf 6912860231) (lf 6912860231)) (node (lf 1144046262788374734) (lf 828747002958528520) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 94567060045848) (lf 7305766425083811184672) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 79174032212100) (lf 136347495333899) (lf 8781587024572645507120) (lf 79174032212100)) (node (lf 26940786663433) (lf 1116978477548617756) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151171) (lf 981901273039798326) (lf 5839151171) (lf 5839151171)) (node (lf 3449251) (lf 7674539165976971395084) (lf 3449251) (lf 3449251))) (node (node (lf 9731940489) (lf 123154362843232) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 136347495530536) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332690034775) (lf 1008922871206674508) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 7674566191972782178324) (lf 3244337) (lf 3244337))) (node (node (lf 1261025489527685140) (lf 6845530136) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114341567) (lf 954857684640301100) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219142) (lf 9150639022727563657306) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391851) (lf 8191237156723686408214) (lf 3391851) (lf 3391851))) (node (node (lf 35736342749213) (lf 1053928081825529884) (lf 35736342749213) (lf 35736342749213)) (node (lf 58829979623499) (lf 116553870311476) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194289) (lf 828753600028393480) (lf 16175194289) (lf 16175194289)) (node (lf 136348502523928) (lf 882806693040783396) (lf 136348502523928) (lf 136348502523928)))))))
set_option maxRecDepth 524288 in
private def p33459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b608b817502cd49ae04b81f524c5441617585e88103012c04046a3809e4412064c6a30191462e0258069231549a6027822ea4cf013c88a4087819e036c0435265822210fc07352638222498622080e6a4bf4734052525d8212496e03480868113014404446af8f121aba92cc38f041d495e2de8b3aa4ab02448ee52538d8a1c72928c1a10449493e03683eaa49b1e743bb522f875a48ba8dbd1b70191466e169919aa497044492352498e3a1cbe3db872ea48f026416f80e6881f026c20752458626039a8dcc0c9237205a2209c09b0825490e5968b330b862cea920c06d05c2039a91ec1df011e48f291fc4410a551b9e19a86e6a47b047491dc33523b948e6069831ea46f00dc05252358d1a1bca353c6a7019148ce25084c4a46301840bc8168a45f163c203520182f2480234ec69d019148b68ce826aa447488c064479d8f721e7430c522b8c120c7a914c059029d489e030827d007601f2912c68d0dfd471e0bc80f304fe0b3437351a5871e0c1a373c061238e1d943738269001a00148d251c780c21a4435c91c6a36f46dc13652238d461c463c48710a443182418d51a9819246a410a521f853a0c5a90ec6b50d8d46be00980c9235e19ca90dc7650de948661ca834ca42f01ac0fc816ea42b17fc88847258e2a1c92909c3950bfe0c7a8e6d1cd0191484602a82b1241f090c12e469f8d3e0322906c39b0699482e8ef820ea41301ac0fb816ca40f1a3434b520588fa13fc267519180da4642901c47909250a36048828ca403018407981d7041e059c35a86d4a3ff193c1a647418e821c5434d51fd8dea1d9434c51d582060adc18b49bb812a040c15b91d48e2f1eac38b467d8cfa1d0249ec93d1302306409e8a30927b24f409d814114e124f64dd8143127909c617082708ddb1e5c37651fb88f24612341c6830e9546461709190a3f311cc29951f78f7e1d6e3dc875aa3eb14cc8f9c4730c911eae3d687aa8d4b1a94064512f8eaa1dcc3e247458f721d12377c6ef225e0c028f8c221074547be31a85050cbd1eee3de87bb22f947b600b9136a3d7110c07345c780ca1a8c37280c90b8e09ba8f4c28f019246bc37851e78f6a1bba8f2c04f226d478e034810b010d478611d857b04dd1b8e3d286e2a3bf1b54346c7a50d19475e032827f23ad0216034804d0109477603180c9237205aa8edc10f0a9608b28ecc04d045d475e01c807c8d2b1edc34a5197a32e0c0a8eac0550159472e04880650476472c14786e123a71edc37851b7a36e1b8a8e8c2210749473e03291caa39b1a743da86928cfb032433e86a68d431a84064471f8f4a1c7a8e5c23b04d547261d684b107c5471e03e800302cd47160279112a387028418091c18d2a46fe3db86fc80ff013403f51bd813646ee21e80e68e031c0406446b58f4a1ad28dcc6b5236f1e9435047018d4644ac0b3467b8cf61c028dac5c316991ac63da86b0a347018c01d80f302f2465603e80c9232a1a22364c7890d911b7e8d186dea36707740b351b18f6a1b7a362c7b70d8946be3db869ea35b1b4410851ab81f2083c06491a9a32a1b428d3c12302d91ade35b87890dc946960b3807d0d62468e3da86888d571edc35551a18cf61b9a8cfc7bf0eff1ee43bf519d8dce032433d86a4a33708ec13451998602465e06486fb232b1ed434e519380da0bb48c8c24104e11e5625081548d031a043ca518f803a00c412e518d80a244128c5c0ff01054626084831aa1f718ac87d470d88be4512342c6850e19461e124824b0c4d461624a91838e961924341c6830f611a1e34387baa3030814299517f8c5a19128bec62b0cbd1c0e3dc87028d0f1a1c3d38648a2f7043c11551798c720f8425a517781ca14a28bac62b0c9145ce3a38494a2e318dc32f47078f7a1c1a8b7c53122db1d143dc876aa2d711e424a51698b820f8486f516782ca0cf28b2c32504ca0cea3cfc79f0c311d1e3d68746a2c718fc33446bf8d061afa8b0c07b1bb5457e3a187598f7a1d628aec7590f7a1e9a8adc10d062d456611180e6a2af08842aa467f8cfe1c2c19e51558c321d743d6879ea2a71d0c3a7c7bd0e9d45461ac835b064e0a6a8a7c315061a039a8a6c5f90ca9452e31e8165096d452632d85ef228f1eec3de878ea28b19148a1c53108e71eac3d6876c88d311a40698472a28311dc249513f803200bc1eb4245848a090c1ae513d86b20d7489dc09904860ba414d513986fe0d6289ac4f5226944de0348084a26b08a411381ed073d44361df910ca267026c22283bf082544c636f912f8f6a1bea387c2cf060a0dd437d87b50e1d0f9603783e4a25b1c84895c7890d6d44a606c80df0065449e037844507c9449631f8520a247193c262408180d2043c0405121889e039a88fc12909194476220911b83de148a117c107222508a611780cf0451446631f8650a22f150c2208470a22b01a40848082a22701a40415111821a0e6c18f510f85ca179a886c09b088a102a885c5490ca9442629d8654a20f07bc113853d0ca9440e04d83b92205149603783b707cd148629280e30a414416034810b0101440e21e840aa20310fc1f250ff87fe165287ec3ff09a543ee323865d0f4e43e63de87baa1ef18bc32441338266067a87ac6310c9142fe2428487006542ee85f90bb0af640e213cc24705ce09e2879c4ff08fa1332141c2650505) (ReplayFast.packedGroup 6 0x2302439d3071222225c04980910b2a16ec4398668a60f4c849838654a6230a541ab487390e60d849885321811e024c0469321103a13e427988d311e6230497b875f0e7a4c8e22b8420a6434c841b288b0a643225c1bf86690ba22454990931da63a2072990c08f012613e427988d311e6230497b9317263f1cf43af531d86d221ca98dc3110c154c1e98389150b6e4c3298cc2eb262b090c14d5307912e4c1c98a5317812602349805315812602442dc85b110ae24442ca85bb0cd24c4e1b1931186fe22c2987c5b326194c1e049808d0f0a1cfc983530d90ae4c2e1b38872a6131eac3c04897912e18fc48c86290126023432487a90e7216d448a930791824c0622e84208cc7198c1ac489791c218fc48c889701264c0445890f50f521d6c87988f30caa13cc1b2881ca603238431f89190c52187c047930111e64c169029303a5fa1d72980c8e1227219540cc84f1103a234c23b86490f521d1424a92ff828621ca97ec7ab0c914bee1bf8668a5f3110423380e6a5ef11e4269472380ca1c8c38f91a125eb1a84004826aa5e7024c21a869ca5e3025408080e6a5df006412e524da49a160294ec20f253a0282976c057015d4bae0f7810f24c144b603184b10f4a44b40b552e983560282973c2cf071e1a943898372a5cb03bc20c804323494b8e27b81d0a0e741ec1f79072a5c30b8c1ca922aa5bf012c05752dd85ca180496dc4430bc54b6626f8132a5af028494e8210a5ab0424044416783c60cd40b342a185a608ec15052d3876e43aa91ec2d3047648f294fc5b1253d4b4618d80e508d94b3e2a38654a4a3151432a45658aca4942966c053015d4b2e27c8654a59307b411243c387860f0431352c787760f5a962c2bb01614b0e3bc875d09994b062eb8666a57f0cb40a352b982064ae236fc233244e1b7c134522b822248aa95ec3b722014aee2a1822ca5730adc02a80b0a56f006488952b58b5e17442d552b385ca17fc18d52b18c0e1952957c0e508d54ab6885846aa557077c0c552a98d8a1b4c10752a786fa039a952c2e303f6498a890c1fb22414a8e2e980e687cf0f9c0b7529d8d2a1b4a38dc44f25390ed61da871aa2430bc489052a188960faa94fc55d0b59477e8ef8210a1d7112c1f250e9a1d610ec874529d8cca4a3a94dc03701d648f294cc41b014519de0b4912b0ced4a5e21f846aa52b180c32a52938ada1952150d2230d12479c150828ea46348c432a5291896205aa8d6c69d23594a3e17885e6a51b008c12e528b853a02c2378c0f50596024415180370de14a262268524a4db19941788388a4cb1d5430c525f820a02c291ec0a123fa0a3a377c091053e08d43775237821e089a1dec1c50ca90eee1de83bb0c4d48c602a82bd016148be0269112a45b1dc429851e1859a09ec8e451cb82aa13e40e651c981de010415391b6a38f043c23551c388f20f4424946f580a6070437a46ef85961bba8dbc08d23854696046925ea3470194916513580ca46da2e3c2db0b8d1ef60eb91a28f730b3c8d247b7812648ba3dac2d924791eb603391e08f4b10cc8e447a389f244d23d0c1d724d9020e03780828f3f01bc932479b83ae48c23cbc1d7238d1e3604692368f170b4c8e5478980b2097203ec06100f9062e047818a84d3019413440a5811a0292053c08d014d0a3e048828e831b023c0c6418f811e063a050c08d01411016049840487c7019c1f1426f80ca09ba135c06504d509b6032826c82d7018c0b5416980c605a20b3c06302cd100e049840281470234051478788ba1072203c093080d01fe035807e8ef31eb43cf47738f5a1de23a9c7ad0ea51ca63d687288e171eb438546eb8f5a1baa35ec7ad0d791ce63dc87388df31ee437c46758f4a19d236dc7a50db51ab63d286ac8d3b1ed434e46718f6a19c2396c7b50f0d1c663da872c8e0b1c6438246c18e321b023b8c7730ee11d863b987608eab1dcc3aa474b8ee61d2a39fc7730e7d0ed63cb83b48f071e5c3c1477b8f2e1dea39ec7970e791cae3cb872a8cf31ef433c477d8f7a1df23bac7bd0ee91c5638a878c8ecf1c543b347658eca1e2a3b1c7890ec51b5e3c486d68ce71edc33946d98f6e1b6230cc7a30c311c6e3d086188cf31e6c30c43b58e360ed2009c679002519de33b80128ceb19d400946738ce6004a338c6710025482e079806124154a1e0ef82d506e5466e032919aa367047403191b2a4ff075493f5285887e493a138c06d04e144060379100a22f043c88b440b8136102a05ac095016902c604a80b0881b026c20644118136104213ac06d04e909ce036827284ef01b413b429b81320a6a0b9c06b02e502b604a80ac81670254059417180d605c20b7c06b02dd04ce04b8132833f025c0cf43e980de0fa21f5c06f07d5449e1df9126a5070144117427980da09e2940c6d5041d1bbe377828ea3af07541c891d6a417482c03e51a780d6469a93fc08f0232068c0c552518ac600ca8ebc0f502f6068c90591d6a44703d48eb46f5820202be04a80ae82db01ac0f5816c8de30a3c37886f50f6e1d9437e8699060202841c59250a37f46fc378511d8a8644721f3c021005e0f9a1bcd22306f149f62fe927b8a9611c293cc1ef0a82089a93bc541045149d62d982c2a4e7174433647138eca1c4a938c505173d1cd638a87348d871ed4361526f811a03bc15380410141)) (q (ReplayFast.packedGroup 6 0x1ec415542980d2387c036902f01ba036c066822d063e50a4834942b84fe1f72a14c06b00d23db470f81791fad509e03780691c3609f4800542580de01a470d827f20c9508e31c926522f150863a78768a797037c06693caa2a711dca0f91532295507e0a0930aa83b444c00d8272a8370b348d1541989e60742a0bc233282b0b6c135541389f21292a08c051226d503e00e8025005600c485f84a8a81b44a41f2540b889a0f92a04c0e301a608b2a03c0d301a219942f454058772102aa01c4c9031d50060ee811d02d54ffe03181e50d494ff61e38626a7f70b4c13753f98cae1994715838f06e94fde1ea80590ae14fd631393f38892168c1e3840c90d31e0c3af48138fae1fb40a187e2901321a44048141102521a609e813b10d13e260b28e711f16105c7c453f189ee15429f6c1ed26a5184e28093ed0c26183c9f7c591233e196a9f6c5010c1a4f9a9f5c65327d307340e5805301614f9e28084cca7cb16f42ac8590a7c7015c05a53e185e617c284fd0951c4a0fbc84f53df9bfe40a49eec3ef20554f6e80f902d0b1e40d29ecc137065d4f5e3a1874f096d3a861538ea0a7ab04dc24a53d388ba0ffc85053d18c76099492653cf88b217ba9e6c09b012e13cc27453cb8bfa11c29e4c45707a2423a9e3d0f90cb94f1627e85bb0cd94f0e30c874b09254f060aa81cea77f1d2c30c53bd8b6a19529ddc3ff21e54ebe27793aea77316ec33453b7812a02642dc82c2a737025404c831127354ed632982c2a75b025404b93aca7673bd40d28e54a76313bc11353af8136025c28b84e8a75b13dc11081cca7570ffc26653a58136025c27893a4a2cf18f48b353a98c7a059409e84b722a612529d3c3ff0b2d472e04a8027002e025c8e581c8a74b120c27553a38ca607329d0c017005209729cfc03700f94e7634085eea73716dc16153998c624e6233fc67f0f814e6619e87b38c921a143d953978f6243d273fc1ab034639fa9cac5d10c154e4e0d38e92848f091c139539180ae02c29c7c75b0ed614ca9c6c24104e54e2e29480cf08dd492621883ad07c6492420353898a8214a29c3c11108dd19c603282330ce14e16086839b062d4e0e21a83ad0af60f8a9c0c11d23714dfe04984330d394df616c81e70d41095613e823304a94dee08182af01614de62c5829aa6ef18cc32e5375821a4dce0f680e6a6e304349b7c1ef01cd4db684883f3214d4dae22683eaa6d30b7c14d831b0b5e169a9b3c609087e11b23ddc7bb0f4d4d9620b84151cc14d8e2f893618d021eba8fbd1f7099d4d7e1a186508683043c0808e6686730ce43088340a6bb00dc20b80a2a6b71324201535987e63df29abc05902a947f611d80a123fa0a329aac1dd023a062a903d2070141172e2c785caa6a7026417480e6a6a30bb4139534f822e047472851b980c646e290ec1dd031648740b45235a46a0a329a6c2a3269708ec14651bf85960c048df828ca6930b2c11a829f051d470620b82a7014a4704181534783e204ac0b7460d8ec21f143af87830b7e1644306865a86430aec08180b086330c840688318a61b4c341d25345a61614143a190f90cb54d0e2e0934188be452299fc45d22914c369528554a61711dc24a491d8ee21f12480c4f50ca9056627a84a482a7056400c815291e716fc32e48e185d20e22469c4830949230625d933c90af16bc32a481d820a11ba26ac4d5123a023c049808d11c2240442b881d11a613c4460933f11e5215e985932510ad238698688e1264b16e432a53218b66195297fc05707720f5a40ed32512024c8427784f70eba2304479881d0e8e0f4423c92ff092d4c96049808d26824c9440e88c108ae0f4420f873b0e8e4bfc24c5341812602343af873d1182115c1e8841ea67f115c48c875f0e7a108299ec4f10906129a99dc48309554ce60cc81cea61f4c3c99a5337852a0d7299ac5bf0b294cce2ae85a6a63b08841d0530f8efa1cda922c7450a0a45ce3b58530923314042684915811e024c97b847922e61d72488c4f3116306642734873890613923eac61d09c9135643986550faa13543af87830eba1eac04980910b6216e448888570b2e0d8c30688b112324bea439c87311c224023eac87312021f54470c4f726391f5626a875f0f0616ec3ea8911261e19523eac09301221652271c30b24891356047809311c211d426a84d311e5135648a887312021354470861d0cce17442eb93210faa022c049808d01221224271840d09d1138e30e86670bae176433584e303e6039c23383530aa24bc4753533188ce1542993c5d901cd4c4e10f821901cd238648a8873120213549908655264e16dc479885709ce0dac0cc881c89ab023c04984fd0a2e23cc470847d09a9245648a887312024c84049808d01224c9c479851711824c4c27484e50c3a19ac33385bb266224442ca932b8f0a1cfc995533183e60bc443989010faa022c049808d0122176c07386550b3e3a9c08292f10aa14c4e43989010a2e4c4c997c5b10ca94c4e049809112224c4c2dd84490b2a178c3c082f10f5619ac31489198c7e192448c53138cda19542dc931310ad4cb6049808d2657116421053298bc6167432a5327811e024c269847d11c14c86047809309de13d49905325811e024c27c84f3264323cc97b88d2a60f0c441d14897852a16a2439c8730f0a1cfc049808d2646) (ReplayFast.packedGroup 6 0x1ac1d783b11e523d0c32785411dfe03cca1f806d1e2a3ca40358ee300be1fc43e387ff07c212bc25983dd0c8a1e9c060823d05b60b647a38f3121f652121d8c06b0a7e150c79c8ee51e0205e41d8457d81be03341efd29508d90ec6036856f114e1f721d7c06b1e923d14773854b1e0650da007c0691b9e0124007816109863732007c06900da36f40358db51b82037c02f83df1b72075c6e6853f1b96225421580fb0c9e003c1f083af076208f4049808f1b9236dc2709404876301a40368dbd01ba033416d82d9059a37446e192131b7d08f60eb80c90d4a1b5c8d0823c875f01a40368dbd046615bc6dd423d83ae09bc0b2834b07160852060c23f047a19e2007c06900da36f40358db500be1f4447383af01820b6419a86a123ba1c7c007811f02420f8c2be85770f91030603480c11ba10ebe2bd82db0d421c7c1f1800f07620ebc8ee833706661f2632286790f4d0f7e2a08dcc8183370c87d866511d90126034852d28be211402494311b950126296884528be01bc0348049286238f2024d45f108a01240348021286237e47239357093e4a4a024c84528be058402485350eda1eac35e81850c961ffa024c8452862517c0348e4700d2517c7248161246638d426283a90092127c1ef80c11c261b9632a815d81ba033430285b90635030603580691bb2075c0368e05046609ec07c80c102b90f7e034808d011e1f1c6d88de5040a06ec3e4415d859a017c34f86a5283619cc8d0857d0aee047c09082690cf205743d386450ffd030603680691c0a0b340358dd903ae037c06d805f018210e41ef84311c9609ac72286e10dca19cc388811d1bca13849fc8526908b519ca2f947f1089520639786e0922f0b643734845a9020fbca2f816101be0334036891708e24124864856f203209f442250d180da4124166827d00d63e2c06d80cd02f23fb4113822d034207041c591c91db1245ea4083ef28be05840368917291243442b7948aa1a343249e590d0a9172114a45827d050241243049024a9173fd480c827f0c123ff2a44c0df019a01b42bd846b20915206a2f816101be0334037806d21b6411c2388609290241eaa43c46b21b552163328802a90309fca40548381b603341165481908a51fe8a1864aa8fb4264a37c3ef211d50cea1694329f3751bc7cd81a71d1951be0d581a31cf5517ea3783f328be115c0b0806f0986430c037806d208e15bc80b827d105d184630b8611096951ee0bc8fe0a8f315ac32a547780de01ac7a981771df951d63e5869ca8e718ac32d547184fa1f72a37c06f28be01a4a338e3ea8db120c291546b872e08b2a34c1610989517e1f683f100d2517c71b946782c2130aa32c0df004a244aa31c3ad08054e060ee9380a8bf009400a83d70ad6037c06d8ddd28be148ca2dc4f10ca937762b58dab893a19526d4cda91b72369c0d28db69b5336a46d581a71bb936a60d581a31b5151663b88532922716bc206489b915e386a3fdc89b112105860b087f712261feaa29c47722f1511e18883a4a86b0f8479350b987e63de2489c4570fd1237e0348e18912b01bc44a83f107e63cca44ac06f00d2371c1f68dc48fcb01ac034945282c31f9432787fb02c222541f883f300de01ac7b5908b02ee128479348958fca193c03680691bfe1f94327806f00d2237c489889507c2386a489c1650fca193c03580691ba5226e22f889a82c312fc3f2415d82c205748d748af87e20fcc84548419226210441b48a79e2e09f4786482b828212623f2c0690ff601b4035945f288e229c3f28ddb1c0e244ca1a47e580de01b403583f128c63e0c82383970fca42e403d83351055229e06d80cd045a229ca2d858728b1229e03780691c7e50dc06d80cd045a01a46f7806f1c7e229c1f088ff041a22baa31c06f00da0fc4a2d87e5208d517e037806928bb39341f890e0a8b701bc03583f11f0605e47f554598fee117c3fe48418b0e117c42049138b0e516422f889b04ca244aa26c06f00da01a47018ff39fe60a04811542984f609f470a47fb8ff650a4a2f806928ba1f7406e80cd28b609fca26907d28c3161c18f545b80da516aa2fc0db0ff60334116942928be5184a268feca8c301ac0bc944d1f15517e034945da89a391a3fdd42900da1feca2dd049289b037c066944ca8b3224413288fe8ff750a406f80cd00d21fec723944d8b0e11c23fdd44d285250c40358f8b286a09fc83e839b1fda05e43f2c7dd0ff61f92a2bc0691c995136a1494472159237e46f888b04ca20c2a23c0df01b6194431f8528a85350a4a269446a8a73d44a298dc100d601a4a2ac1751ba5514e0358f5100d2379a7a8cf5102f205ec76e4f519df205dc7a8545184de1adc0b5544f804200540aa544d81be036c294544b82ee3db2a23c64f288d512624f86549fb705e47ed5447a86242a2781c17702f23c0a466ce231ee205dc796486d919a050443654458b8243c2a21c65f245b48b43e2544189e606640e55421a842452aa1fc17902f63b8a453c8db041a229aa14c64f28511fee13287faa87b1954a1dc4f907ad204e1bf83a290132024409543989e61952a1bc7fb07c21fc2a1ac7dd1062059441554298b0e50a2a19c06d00d237fc81082811fe150c606f942f819a11aaa16c27f04fa3fe2a14c0df019a01b4035806908e23db48178e1f28520dfc84383350fca))) (q (q (ReplayFast.packedGroup 6 0x1ac08f83ef07e243248248f8b0ade12c480c827d1061249e06d80cd0386089a3e8c021002a13dc27a81508f7b003c27e806d00d601a4372857d108a221c3de8049086e38547238ddb1c0e03f416683ed096238dc3e8856f27fe37ec8d0823304f609a419a8e2d0a9a036c066946b023d1ef6493806f075e13f403590db20f63e0c1f9842d04fe0b34861856f202e15346dd8feb0a5e1f4c3de492789fa01b403583ef07e243248248f8b20fa15bc46d90190a9a434246dc43700be079425887d1000703d413f82cd0d3a46e4344800300f9229e1cd922a910f01bc4438f3d07e23d0a443c0691b9922062588830908b01bc422909b07e2429a401c5b506f1047e03580691bde391c6ed852f0962236a024c06f00d238fa007c00f114e0124401888107e20fbc08f888691db1824236411f823e433c29d90c8910f200c4408049110d239e11d91a2910f15f41f783f128f24322440c00f0092200c4438880913f51c480a488180de436c1f988812185223616991ce910f229c02487f3110d1b7e13e86de91170bcc13f944c910f01bc87048038092003c0378069100638fc0348e4707da220471b47bb8f7645d2440c11f28f121160348e209007229c02494570fe7033406f88448fc714ec9de4611802a497c2bac5b70ca908f613d941a823f009400a84a307ad01264538049018315142be40498182003c0348049023e39241f6823d1c710de606e80cd063d047e00788a7018201242a08539023e0fb41bc806d00d208f4700437986f219540668069002a08f42dc856d016237d40208dac86f301ac0348655047a37546f481d701f60486215806900be0484704809105a61a7434985b101be03340348025002a16e42b680b1081a37d46d68e33054a105c052412181ba008c2dc85b10535047e45385390caa0304034800f114e513c2508e35093614e42a0812100d601a46ec8021002a053c08f837909c206ec72284191b610de606f80cd004a13ac9f585b3081904860608069001e513c2508e3500d6376408f806901be00942058e45019a005420c8db10b7202c208fc7e9117605944434049818201bc0348e3d023e0124060806900de386c327806b1bae04843ff8165113d048631786450f4e1d3c25a847d0fe60594446411f80920304034806f1c36193c720806d1c0601ac6eb80df01b6222c19a8e290a560dfc1a34049818201a40378e1b0c9e229c72085411bd603ec0358dd703ae01b4701805f0a2e200c02488e711da18ac8ba87a90f4e43e432f865b05b20cd421791dd0d42003408f81210dc61e742ba826e809301a4060806f00d6375c0368e031c36229c72085411bd6075c07d864f0a2e18440b2889f00d20304037806b1bae01b47018e1b114e39042a08deb03ae03ec32785170c2214e431786450f4e43e4034806f00da380c70d804905b20b3471492191c210126034806f00d6375c7208803114e145c07d81d7001e012402f8021002a0de432f89270d3a1b44440814f03420d84109437980d201bc0358dd702ca390440188a70a2e03ec0eb800f0092017c3f18379124f01bc034842f08aa390c8a689268fc701a40378e41100603ec32d842f0fc5200e03780690126023c71d84e11bc51f8e034806f00d6375c0eb805f0d3a1b44034806f00d6375c0eb8021002a053c0d0838d0425184602f87c70ffe1fc4401862f22ea1e9c87c874f0cbe196c25a82d9066a10bc24087008183229c007806f00da01ac06083f307de513c25d84f50afa43748228f810a823fa4079817903ae1ffc3f8862f0c8a1ea43d3870321f21d3c30884b508fa1fcc28b88030cbe0b64373827d065e1f8a6dec0df019a36de301846c8183003c4538049018214fc29c8db7289e128432a856d01ba033400a80230b6a16e42d887e90ffa02c43ef829b08b23b2c82f82a5202112be7f083f11fc5030606084af07e208f43cad0cb0a963f9a257c06f218a08f6250944e818301bc010801501821e5486240c181e636dc036806b00be0fc46de944f097612843f887c70ffe3dfc849904307c20f7431784af0c8a1e9c060823d05b20b346dfd0b525c241d26dec0f300da01ac010801521963e3482584a103ae15bc0a8901b0342477c9134db7804200543ca806f00d636dc1f890c51ef21504a3d4db79b6e432c7bd854102f23f8a6dbc53f0a963dfc0bc8fe6920b423c29f909291ff09f480248a7914e012447f83e111b522fe012801507ad229e02480df019a01bc03680691b6e229ca348e3f208e430c1f990db08e218246da907a914f229c0078dbd009201bc03480df019a36fc23889051c7a116445f4dbf893e4ef26dec06f00d238fc6db80df019a01bc86183f3290d36de0248db7001d36ee06d80cd00de089c11681a103820e2c8f08ece9b730cd485b4db7804a00541eb84a1075e01bc0348e3f076315bc1d89016875f01bc0369046801f0ebc007806f00d2371c453c049114d0ebe007806f00d2371c1d78f3b1e7a3cfc0358ee10a823bf40bc806f00d2371c44a806d1e2615bca388f08875f01bc0078f3f01be03341d788458a760f7a1d7c049001e01a40378dc700da3c4c06f80cd08e218246da8f1e801f003c02483af286221126dac27f106d21161f783f1108a3cda453c7f700f620da422c8450ade3c2a422c06d1e2a0ec613e8836875f003c1f783f10092) (ReplayFast.packedGroup 6 0xa8419b83f30762100423f8117076a0e2c0eb817b01e601bc06e80cd00be009400a8379062e16dc2ff83d72162431c32a82d9066a10bc27b87010de21f4a200c06f00da009400a8401207511fe037806b004a00547bc8401a8761b921dac17b007201bc0eb920124160cd413e90b10ade402a19bc3b1054215f4024800f00de01b40359099208a3e0408b833707160e546dc9200866f01bc1da8fb9080203740668317063e16dc036806f208a17fc32a90df037e0b6c766808d066d100603790da876b01bc036904502f604dc06e81870392475444f43b185420124007817b0fad0cde035806f1f0201b4822817b01e600e400a80230666489c80a825d053a0adc1568ecd23fa4182199c1d7022e05ec079803900be1a24345868f0d621a7435586d70f360524108848f0a5a140ca3442a18afa0124007817b01e60334037806d00d600540d081ab03460a848228f811d9a3ee40eb80ad053a0ccc4dd82af202a4184913823305a648d2199c06b00de3e04036904520f236b4911827f0dce1a2485b91e706a64d2c83042a1801e06ac0d0806f019a01ac00a82a1015e39ba150c1a1001e06ac03780cd00da005415080af1d310a860eb800f022e068402483f3111606ac0bd80f3007201bc02f87ed1d923b3c1d886e51d6636b4911827f0f2e1b9c344868b066e0ccc76186b106a61e6c7528091054217e434e847f0802156c1da43b1804a00541d84dad80de0b3416c82d320da0d4c829488b834201bc0668015015e3e6a3fbc57d0092003c0bd806f21321bc43fb457d81be03342be846a8ffb222c037944d0c2309f47fd457d8092003c2be87fd02f6037c06687d709ee18422bec049001e05ec09b92e30afa1f5a44ac015251915f606d81a1004201bc00787fd1f36067c277857c8ffb06843f6c0cd002a02ba378c52f28bd17e6048823b0ce50126034806f009238fa2cfd479023f009400a84f507ad0126034806f023e003c0358dd71c3601240ba8deb0a8e193c159c6550b6a1622024c11f056613d4034806f009238f432a87e908b216d43fe42b38fda01bc0348025002a1fa41eb83d11c61012606f80cd08da047c02485452529047e034806f1c3601a40378dc31c7d003e0079431056636ec0378069023e386c70c83ed1c3d144603780691bd237b41f68dea823f047c0078dc2824336c41f68dac801f0acc6dd811f001e0374037806b00d2017c011852d0de238247658dd9024238c46f58dd71b8e152c32a81e51c7a1bd42168daf011a010c078841b1dc63844166867d234a17b414e82a31c86382c2cf829a8243376403580690a2237146ea8de903ca152c32a8e350dea36b40788121008215b46fa45118a22152c6ec88da8a230ea41f684371bb214b406f80dd00d2017c44a8dcb1bda079425886550dea36c47718e131dbe1c943b383e30a2215ec32b8e4b0bf2179a771c60522213b7e04682cd01de1a9a765ce09056636ec08f806f00d2386c70c8de707da152c70f48db89fa236a308c61108d9382600784fd03fa047c6dd82b31bb2236e46d86549bb3008400a854509ea13dc0a888949b9701ac0348dd51b930fb46ec489580d222546e548db8ca636f42a84881a6c217ba378c2b31b76047c037806d00d2380c70083ed01823812159c11f00de01b444088db07e60acc8158f13208a193c6e4857c8567047c15986f124a2037ca1786f18566236c1f98881023e01bc3788f3a9bf30cd43cb4de382f2477c03e4dc98042005424f815109ee1312378c021002a51240aa42b391b60fcc440806f004637246f186f1047608cc6de9061056640526f1c06f1b7a3cea6e4c8db07e636ec06f80cd00de36dca3e46f1823e236c1f98881001e01bc327815d1b7a41e46f1827f0de237226f1c65309fa15442614dd1854e02926e7c54b28611bc606e80db019a01bc00a80230c0616bc2db85f928ca1bc26e4c0df01ba036c066806f004a005401185b10b7211b420685e30de30a6c05890d521be41843788ecc91b722046dd811f001e01bc84588db0c9e370c6e48fe10a8e1954037806d20760574837827f1b9e1622159c2b30f11373e037806d2076037406d80cd002a008c30285af0b6e17e4a32906f053602c486390c120ba3b2411d86f18b1e1bc26e4c06f2116193c79984fd03fa130424f85509b87193c26148dba86236ec440806f00d63de408f854b1fc205e4228908b07ea193c39587ff0f5e192a440c3f107de36ec08f800f01be03340358dc311b6193c260849f11021fc42588dc89103003c08f8dbb07de0fc46e188db0c9e130424f80df019a01ac4408dc987be3dea440c07b1102003a46dc3f107de36ec08f80df019a01bc035947d1ed2236c23581790a963f4a6e1c06b1dbe12c46e148db87e20fbc6dd800f01be0334037806d00d651f47b4902908da236c30490629b8710dc06f80cd00da01ac02f8f371dbe3c44a18846d03ca152c2a286090c223bec78e8e6102f202340014dbb823e249e00a8025110f15ac6d583d68cfb19f42314831836e02ba3e8c5c106de4dda3dec0c1286112766e08f2707e23ca21d8c49d07ad047e3de80250042005408f84f709ea0f5c0ab83b08d071a0c249411fa862047a1d8c06f00d2373479e83ef1e71047e3de800f00de221c3e88927023e01241d790db1fd60fcc29783b12185047e3e8892700da)) (q (ReplayFast.packedGroup 6 0x418c910860904ab0ae40efd25108e102b60078039004601f4056856f286502b606f80cd11d9008e01180ad124e2112056c023015a037c066806b03be0cdc7b741df81be033419b80492862150c856811b89621fc2056c6890d621a2c0078039009204dc036806b00be1f1c08d87bd1fb23dbc81883cf0f42075c08b90a308620eb4056411b801e01ac3e386890d621a2c02483f1007201b402f8fd71eda40bc3d081d7022e05a41ed83dd015b02b433940c583ca12c40b440ad84ce1a72011c6890d6201241f883ef001e01ac848908f1ed2045c011854b120a3f4c258879a804701241f7806d20520fc484786910cf61a2439691b101be0374066806f00d2008c23893cb0bd6182484f9063087215ec168827f0606473c2e4829d26f24152024c0df019a01bc02480ad018a046c0ef88af066e42620efc11b001e01ac03780c51ed601240bb806d205602b46e7909901ee077c34482a083bf0314024800f00d601bc7b58177022e02b408d8dcf213203dc0ef8541213a079421682550a8e0de48328399100619521bcc06f00da40ac02f827f059a51d20efc049018a01bc00780ad00d63dac0bb811b1b9e426407b806d2056017c0ef909d03ca10b41c9906506f20b3491194750d110e4e0628049001e01ac0378f6b02ee045c056811b1b9e426407b81df213a0794216825500da40ac1cc88031b56210425e42a1a44e15bc800425580d601bc7b5806d2056017c84282d9066a1f3438041df818a01bc056806b1ed6046c6e7909900da40ac27e816128be24240ef8255066a224212ac06f20ca07f4842839911560e4c38b864a83bf012403780c5015a046c6e7909909fa517c0368db52055046e037909b018b02b4024800f00de0a84062907b018a046c00780490072077c0bb811704aa0ebc911868b0d5603340128015015e0f5c0d083b0879f009400a9103267a0f5a12ac1df02ee00e403783af04fe488c34586d90ade405c7678233054e095a0efc06f00d63e0a062c11b001e012405682a100de01ac6e7864f0ade1ff41e7817700ee3e047b18f57018a3dd412a8e6f0fda077c0db81191e990956035806f00da05dc7ae8039019a017c04682a708a6068409d927904aa3e1436d842d26f9114e16691c907160d120efc06b00de01b47ae82cd1b9e3e04066805f002a1fb40db84531e9a1b2c364808f03be19ec064845525160c0a229c06b00de06840db92ab1e9903161cb856b01890f3e024800f015a0a84037811b0ade1ff4327803900d60f3c07b807d0d121ac4229942b1ec6045c0b3850320d9114e037856f0c9e0a8401c806d204601ac037806d1eba03dc3e3805f0ffa01f43448503206e0b3c0f1869d08a61fa2281c397068d0f3e0078049015a01bc6e782a100da4114a159078823702b4024806f0666046c32784c3009201bc05683330236151c32a804900de003c05683330236151c3278137079e0e5c11084c101b600842558625090611fe0cf8358879f02b4024800f06660f3c0bb87e70b720d8c3ef43cf80de01ac85c8f808667037c0668db706650ed61108808866f152c235433381be033495642a185420e6c40142a1826e0e6c06e9215245647fc06f806f004a00541d7811b07ae4cf42b785670816405c2d3827d107620bc41a83ff21ad046e86183f321b503169679482815b0124007806f00da03147ea8fc5015a3f3408d82a105760adc7df827d019a0054057806f01be195441784f708d620dc22b8fe88543033400a80b082931954302831a823701bc0358f53022e01b47e2813728ee00e402f8025002a3a3404680eb02360a8434b80a101460a7444a8fbf244e08cc34586730d560f340a48fe1091e0f5a150c06f1d1a03ac0358f53022e01b47e2813728ee1a3435a922702ce3efc7ef856f25c23f841f98fe8823701bc74680eb00d63d4c08b806d1f8a04dca3b803901ba03347cd82a11fbe078c16c833502ce1b9c35c827d0e263efc1b9838b062e0a74156811b1f8d0a8606e80cd00de0e541a98fc7243e046e036806f1f8a08ec16980eb011a017c14686f324361a3433a8699244e1e347df83cd0ade3f82056c00f00de01ac0628f53022e01b47e28137009251dc91182cd0d12479c35881671fbe046c0568e8d1f360d4c9a68fc6815b003c02480c500de046c0d0813728ee01b47e292230d2219ec166827f01ea033400a80ad053a0d94180411b80de01ac7a98117026e51dc0368fc524461a2434586ab0d2a03d401c805f0292123c45f8fe107a20f3c05185f91d1a3f1c9088fbf0f9e19c2062c00f009200e4037806d00d605ec2be82a1066e0ccc06281d703b23dac7ae8f811ec60fcc911827f1ef23e0c344868b0c9e46c435588bf091e0524006811b04d24e643ff43338092003c0bd806f00da01ac1da90451f0241e4911827f059a436c3e58332876b0124007817b01e600e4037806d07e60ed410886d50d1a01f43fe847f244615bc81d447f80de15bc83743b1891e05221bcc06f00da5094815433785420124079800f007201bc09b80cd00da01ac1d88337076a0de48158f6b0fee075c6f184f725c648c4a13437986f210061ca8342876b14b437843798762012419b83f30802003c23f8117054205ec0798039026e037403783b507160de424784f90292074435486af23aa1ac43478167244e402a1bcc00f0092) (q (ReplayFast.packedGroup 6 0x17049bb48df83d2039a46dc36906c2295a46bc36914d922fe31585c30ab21abc2cc48bb86d229c2458c8b106d20d8452848b1944e0d945f648ab94620d945fb489f8c2a19b244ac3490741224631f866a911731446268c45184e117c8b44887a20a182a43cc1e9045521b61b0836914b5179617585e490bf4c242cb485b81da4b5a42cc0ef236d212e31a9344908b11049c5484183ca44b208dc1e9023502b62d980ac907701046e8483785c25072309c5bf0c2520d60f09402906303c494c482f82224d9a404c2e326e9200e23b93a88fff07bc9c447fd823a48723fdc11124411fde01f92e885ab0b5414647b981f21ee23dbc4310f6d1eb616b87ac8f4b019c3d2471789e21c5a124c24904e90a8621482a082bb07d40ae43cf83ea0f3a3f9c2e524291fc61b791708fdb07ec93647e9820a4b123f3c5b126651f960fa92d88b43168415a879b8f361f5c05847df877212aa3eec40f081a0f1445847d7803600743e9c29b01ca10323e7c6530cce19b430e835309cd1f362ac85968f97194c3e3c1990f7b139c312835c8f370344069829b006210322cac5950f361b923d0c44f05d6039a3cdc3670b7216d442d479588ba14c22cac6e506ce1654379478d86c20d9c42547858126238c87988f48e7f187c1ab46f38b7216c442c45958de60d9c2ca85b901260234048885f26564cd22cac3610de60d9c04980910b72212c1bf878d0e7e1ec43c287952772165239fc4fd011e024c39f8761262e1344429851710a11e56314863f0c8e21723c6c093012219b433585bb0c5218fc2ca86af10b91cb611093f08e2f066422946f38b721bca385c36710b51bce1b3884c8dcb16d443e86e50b72212417d88268de34c0c87946e58dca16d443e46e58dca1354373877f0f2216f42f846e781264f9426a46e58b6221e236cc2e104ed1ac612082748d5f4c2432446a98c2e124a348c5f726c2192a338c1050165185622482eb0b4a178a308c44f03f6199429345f984764fea2f0c05902ad177e1b4836b16a50e4e1c993931f4117267a88e208b3f13d4253457d82120c7a2adc35d055a44f2133c03704cd144611982d904d1140e07f92de895f13bc229c48309cd0cce31584b285430eac20a840284cf03ac903807c83bf3fcc13f861082cf041c92d415d888e1384293411b83724ec40cf40dd821a08941168317063e036e27b85748183177c07285e0815b0a5416040798b8219743e0870b0ee60cec30a858080d7186c310918704e1017e36c86e08093496c89b80d3003a0f92011c57b2829003e011800f009201ac02f83ef1efa0fc40568f8a80bf01ac0348dda8047003c024805f01be0334012801508d6221c011405f81820124007859f004701ac6e583ef07e23dea007c04900de01e422980db07de0fc401180dd001e12bc2a0811b0f29003e06e80790092036c1f783f108a6008c036903f001e05dc02f8267023641c4865815d0a72195206ec0790092036c00781770a05008e03c8dcf01be0334235800f01b605dc3e3804907de114c03c811700460374036805f0a5a14fc0ef80f30236410c133833302cd046e00780db02ee046c02441df80da017c7f38fc303ca10dc25881df00063f2a06dc00f026e0124011807908a60a840ba80db1b8504861f68e4881b7193c03484c109ea12ac241855b0a22150406d83ed1c7212c446b83ed01be03340348025002a22ec2058e33082e132409088311bc1036e2a080df01b601a401280211c9238d425888d71176102c72284c90832379409081b7033d156e034854b0a7e236c6f845038a06130a19bc3370f61140e08d816089671a1c32d423d846608f2229c92700f110b629f83dd898e148a1edc1d1033d0f3e270819e876b075c07c91b8876309742b843af8bf21a7a1bcc0ed2539077e06f80cd0c1205740ef416783ae045c0b386b50daa084410a81ab071648ac75843338a5a075c07980cd002a02b40b386b50daa08440d080ae82cf03140b38dbe84cf075c0798117244609fc16686890d1a1ac48d8879b07c20f7497a411f88f21a0a03cc3790092099c1f883ef00f2432408f800f004603742aa83af066641f21d7c06d209205dca15407980920de4007826702ee046c3f98078872706ac0d18e8080f301241f790cf1b7a01e21bcc00f04ce05dc024811b06f2099c007817702c21ffa1bcc0df019a11ac024826707e20fbc864806d20920de425884b30c8a1ec43b8856f203209f4298883686f3003c13381770fe10cde3b8853686673b8c32a426784ce0a86a1b804884cf01a4024800f026e036c06681751bde099c71b83ed1c8e0a8411685490a8612b472684b110d90a8609b94310a9212b41da426780d2003c0ba8def00da381c01180db019a009400a83331c8e167c113822d072e38b419a943d0b6a1fea011c00f00d2008c13382a102ee3882150c26700d63dba133c00f026e008c3f28069009201ac1338dd307e2373ca254267801e008c0bb892700d2003c09b80230fca012446f83ed1b9e387a011c0690046099c4228e1f00920fb44938e1884cf037c066846b00d201ac0118dd300921fc471084b10a7e388a056cdbd01be03342358079823e1952011c02300f21f72011c04907e201bc0368023015a51f481792270ade4012056c00f004601241f780df01ba033403680ad212240a491392231ffe) (ReplayFast.packedGroup 6 0x1f1c4438a8f0b0e2a8450ec36714392a8632a84dd06b60db41b38a1f1bb2285a54dc36706c2282a547c09b07fa28dc51883b1081a039451785c30fae1e0c3e1937706da454426e86548f8f13cc3e3488782ae221c1b487d294730f149fe488786d209340ab88870b0e177a443c36b16aa195426e835b06da37645a643b1806200741d846af81ca034c35747d78ab2170c2c846a986ca1aa22c6c58d0fae1e6c44349ff86ce2e5a45fc367141d22ee1b0836716d9221e0cc93c0849b055c2c6824c90bf0d9c50c47d386d62d3a3dfc36716ed1abe18b8dc28d530dac5a0458d805a00bc3e9424d8fae093401883b1878e0ee41d8424d881a44a4126824306170f5c2b841b180aa02ba0abc587036250e40ab90111161055e0d8943902ae1abc45841b1a87206c4808886d287206c4808858d0616297c5118a591472156431683250c921ea43ce847714a50c2e0ab9439061606c439f83871d9a1634808809b0caa0d1426e835d0c3e4b0420680250772138c07382c3020a0d8451693c9144916360d88157202250e418583650caa09dc26e835d0c3e4b0420683b906d20d145f58bf517aa2aec26dc26507a240a2211c43d0a9906c60d8943902ae1abc2118ecd0d51108e7668365036250e40ab86af09b506c6a1c81570d5e21b40ab94390d5e06c42118a6114be288c31586490f4e28e41a283250b1a294a185c0d101ca0c2c20682c3003a02ba2c6d0f90c5611dc282867928e6163482d46af8622370c16082c300aa02bc06881050bd24c6a211c42306c228d2211c361146e18ac32487a721f228841b791ef145106c61b2842306d20ff45f58bd521ea1ea41e881b08d53295c2ccc3611459136e1b48bf288470da45fd4157a872055c211901110da3f0c14483fd0b321abc51084db145d16661b4828907fa0d9478e8bd509b7156442f41579d9a50e42c381570caa136c2cc88bb183116662c38599183a0da453a459985120ff445883111b86103444383c708d6043c1d1834f0c4e18a432387a90efe165c2ac8c17066f0da45374157a872166435483371a462a6c0a18d9706c233e41888dc3195209e4206802f003a0ee459a815704ca0f4478843378b321aa4766943906d22a745478a950c5621b41888337148e07f4192917513fe0e8c3d3826506da1c1c19d46a99d9a50e46278c3d14623144604862b188a0d945fb8311066e2f8c0fe917515920e8c3d487a704ca0f441b687450e0e1aa419d43379b86221c228833722e91666766943907fa166432a84db117e0da476f83111b86103444383c708a211ac08783a306da0d3c313862920461ea43df8647154240dc54c4edf86d23b7c14483fd06d21aba45fc28907fa0da445f8a668d5f1abc528c36114b11abe2ac862d0d5d22fe53488bf14c9166676683fd0b32294418886551b86136c2068887078e1144235810f07460db41a786270c52408c3d487bf0c8e315c62490378b861972811c73907a210722ccc28907fa303c606862b0c8a1664603501b944a0d945f54ecd89de1952528c28928720ff45288ecd117e3c726e1c43d1b8540563c087ab22fd40461bf86550cd61374805c61f22713ffe21e840c83631ce43a281b0884718fc44886550cce0d3c26d93f4836312640d884229ff70efc222840c9fe718941ac473f8e7e19aa7f4c35d06ae07cc0cf4fe78bfa199a7f1c36910293f7e047808d1fbe13527f0c14312293f7e13c857b1ce93f363ad90f29f97026c85f84a5094e0ee47e3c14b00653f0e7718ecc8fbf026c019814f0fbd3efe07183889f7316fc28483329f4313fc3864f85824a053a784cce319ea33b466b8c6908f23c227bfc75b22e53cfe62a8c43189616f49f28f3f1ec516663d4877f0b313dd61b089a89ec7117c2f74f31804a3cc2674c36119d133ee1b08cfa9ebb0d8467c4f57828247ea7a9c36119f91abe35785969e9b0d846714f4786c2337a7a2cc531d86310279fc77d0f1d3cee31b836f0cb93cce017801d02a93cc606f84129e3f156431687c89213156431989089c87304c7218c189e3b28bc1b28bf49e2b07c4785c12b033d3c2687983250ab24552781c61709293b9e879915f2615227e1bf889e9dc70da476fc36114bd3b3651a836517f53b2e1b48a9e9d930da454d4e439c86307a761cc370c26315a759c7ab0c9538ce7198a509d630d846624ea58efe1e442f74e818c9e379a71ec5091c7939be31985c10cb5390e60d8613182922ae088831e90db21b44554e3586d238d271ec3e121c938d61b08a549c670da41b08a609c6316fc2e18d889c5b35745948ca113b6384e0b291609c1714042828d2c9287050c0a089429c1316fc2e18c469beb11e49f34df188f24f9c3159302896b124c25a83ed0a6137b631f92c09bd708942a84de988f24bdc8af84929bcb14246ac4de39b0e367c6b783e109fe43826f0c5c3066537662e190fa9ba3050c0a089349b9f0da451c4dcba1f21fc26e3c365145937169b68e2099e3331467c8cdf19e24bdc8ae917e9b8711243054dbf861e0b1a6dec53708e711cc3254909921216626ddc3e10afd16662ac85c30b3136e612185709b6b45d4322862f185936c62df90fa9b5f31448f78c269b5b4cd42df87830f8619726d5c5c91309217e42f90f494a328dc1b28bfc93773c8c79786591e59249e54f81431a9924263bc8780920b))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc40ab87d720aa103c224843d0d7e1f2437846bfa0aa055c6f6841109f200c4798801d0d7d37b60c2907a97fb41e45fd46f1830a3b8a1e3c3691531061682a81570de2103c2248185258219b430f837f0822103c1e386a989f24ef21e3c3b9078e00bc071819f0d5216dc1ae90751b85061682a8411078a00740178031081e10f43788f3102ae061444387d7081e03942088449087a1f2401780e301360ff40cf915106da2ff46f68fcba0222d325fecb5506d628da0c2d05508220ee41e2840f087a038c0728157013641bc0c247d789f21afe2618fca830b1bc482a841107720f14207843d01c6034c0ab914d09f212ac09b822d17fa18ac1fe86450f521ec43bf86bf0fae2fd461d897f158e083403d818497fb2ff46078c43130e083422b834d1fad453682a840f082200bc89e80e301ca20dc20883b9078e103c224843d0b6e15c4156860aa27b41541d8841094b30d741ac82e905351bc682a8dab0de1221e27a872d0fbd1bc682a815706d2103c20880e5087a00c41e283b914b24b0430f86f109ea154444384ab036a0d74896c6550b6e0a6a378d2c10c520ff437884f90caa16dc1b08a578c921ea41b3875b16e62dc48798b6e8de30ff41b08a5714aa1bc45294a59a0aa10441dc83c5081e10f407180e502ae026c52c906f89ea154444384ab036a19542db906e94b34154208836902ae296427c85750761439622b853094c340bc13f8e1e94b30ff41b08a5714c22954280899f14b143561b38b74a1a3038c0cf488781c613d444350cf8c460d5a2efc5df146941ee1b48a1ca0ab055c758c4f1277937ae14982c4910f034c21e8dea8d5f16dca2d468389e2120c02e805909550ec62da83b082af1a0c357888702ae1a0c357840f089210f460c85b726363ac2357c5870d5d37b62e187d7233e4dda357c1571b561aba6dccdb9053536ae2da905499e30d9c5cd47c98b6e4c6a357c68302ae1abc6788cc91986316c2ac83250c62330465f847d0f9133c61b086ae95430ca41ab46af82ae2a848678aa102ae16d483d86ae95431a0c60e815718260ff460a8c170c5a1bc4608499f8fae467c80a468382ae0ff43418dab133e16d43578655081e104407192c11bda370c01783c70772187c2b882ad0ab63f340c38aa106c233c25bbcb77169d267e3418157133e433e2da8655081e104427b80e32582370c01783c70772187c0cf855b0ae13f3627b819f06b93c2623b8d54933f1a0c0ab840f1bda267a357c5b50d5d267e3418dab154216d4341815707fa103c20880e32582370c017801d078e0ee432a861f0c5215c427d816f068a499c25e855b02aa06e41b08f090c8a17243d4899f13363f344ce4aa18d06055c5508ded081d2a863418aa11b57055c1bf866d0892103a550c5b50d06055c1fe840f0822038c9608dc3005e00741e383b90caa187c314857109f605bc1a29267097a156c0aa81b91b5619142e487a912fa25ec7e689789417282c354c6a91541282e1b0836914151a0e2da86829ebb0d9c50cc36914313d4e260854c9be30d9c5c44cfb97ea0d8c5a646838b0e055c7a9868299d3050424a46838d06055c6748cfa9b7315846dc4cfb87fa3d7486890cf1be233ec6c74df19be2434a867d0cf21a1434e1b38bb8a1a32ebc1b38c329ebb31447a3c367179933ee6f88367179533a60ab8683081e10f4224931b07fa33ec8688f4719d233ec8688df11eb9434661990cf989e37c461e4cfb99f63142341c5870d05289e1b08cb68efb1d643be8a268d07055c3418f539ea641ee830865509ee103c20880e501c611246e1802f078e0ee498d883720eb0ab42b85061887a103a82ec36120f51a0e0ab86831ea70ec42084b4186ce284a39dd07517e51a0e0ab90610d061cec5a0905d02ae0ff42078411087a11241dc8f531bea14043b087c5202a0d8467a50158b8618cc32d4f539af6343c76fc5c307a2115c8664b4196820ff48ba83610f523b7c6734b4182ae0ff46f891750f521dfc1b087d719b91cee341815707fa103c208844907721cec61b8c41181a2d0428083d121a51cee39d8c3b202a1f5a39dcdf122ea30c476f87a88d071a0c7a98cef07fa433c1b08cf70c5a0f4422b92fd0e761072867c36119791a0e0ab8c3918ae11e46078c4b07a21a0c8bf50c786ce2eca85fc3250f9142e61b38baaa16b0d9c5df509f86ce2ed283dc36716f541e61b18b52a0eb0d8c5a5507197e20d8c5a44b7da0da0d845be506f871245425bec36716f941b65aa836317f94186188905f9b86103a82ec36119d933be1b08cee8d5f0ec4357841292df2da45d4816512dd416e09e8986a0ab103c208843d08924c6c1d84837833e20da513c7d7186237d461d483787120d6a3eecb4506d6289a3e7c109106d055e2da81568f97194c3e587dd08921f3a829c36317f5412e1bf873ea0870dac510503786c62faa811c5050cb540461b58a2e8337066c1c384e70c3a19aa33cc3250c7619e2788c5590b8636ea76fc77f0fad12d63b887550e9618d423b850509693766070822496ef0d8c5fb4b4198ae170c6244a9ba36a2d52547cc430b8630ea126c63f0ccd055e0ab824d151e2d0480894391535282e1b38a0a968350e48088aa1940e0d8c5114a8f82ae09341b490110d51221e5cb83671831217e02a80b4849b09343e38157110e2a3c42f8157049a) (ReplayFast.packedGroup 6 0x38f461c84ff18591836234860d0c9e03044cf8ec3018230246288457188a1704855499f9852302c61a8c4d18aa311c27f899e911713e49de814d0a421214234860d01820fa44458daf1d87117c7618c39181e0ffc79f4ec38b7e43c471ec5050a0230826d7cc29186a31546238e091c79316622c888088eb05343548c5908ea36bc1a4836d073e0e8408681b506360b7c1ad460d985e308c6028c3d188630fc1ff860c88eb13e423a86251b6137d655d8363154511d627c86a9029a3b0c1b68359030e11d46d8c4c3094936be7a28df51b6a1ea43d3875b21f236bc7dc8db11872303c9dd8c2c9f7330a48f78c549d8737d47618db50f4e43e46d78c5d1b6241b262ecb5106c62fe223ac475029a1aa47dc814d0d52317262cc4f90956189462c9129030e437a894ca590396073c00d821d0161437e0a686a918b213e425584751f7337d47618db50f521ebc3d891290eb61a043b8836d1f720d2486f845d0a6e17dc0fe82f30739437e60490df1805316627c84ab0c4a1aa40a68c59030e31767a2847518ba1ea46da4c5998b20d640f681caa2bb040c18d51298f4e43e43d4875b1b5e437c61091ef1871437e90290fd18013ee6614920518693b0e6298c4f186e30341ff8ec29e8b313c61b8c0d07fe3d126facc2f184630f46218c411f7230fa62ec75b18ba0d8c5fb8beb21fa2fc262ecb4f168643f45a44b7186b20d6c04c816094af13f4805414d829a215627c94788f37025c04c835a8d7f040c9c843c981a6148a0b0c327065200ca0a6c4f90d7e4ef442a814d09064e9438b81990a3a147c275840d1ff600c452c861f21fe05843f6846906c20d9c3df8b6b16f22dbc5ba845d07c216f486f422d8c9218c43178c5c82c345441ad80d10f3608b40e6414da2ba13f452b912502c22dc45d691b709f212ac0a6814b01b2111c22591291bea0f225b8c4f90d7e4ef452b846922ba449442a848522aa10441bf935f0c9e0d845b84a57a33e457435f885509f24ef42558a5706fe479c8fec35b06b2026430f90fea3cf06440da85230746477e07280d30635467e8ae86bf10aa13e49de915506fe295a8aec6bf10aa13e49de919f0c7e45728cfc4f90d7e4ef442a919f2016295a5b8c3670f7e2dc45b593d316f1295e1b08a56a017402c89e51d586a219aa8e7c37f0741467e1b084f9233e12ac0da86bf10aa4ef452b837f1129295e52b905ca33f1afc42a84f9277a18748aed13d06c20d9c3df8b7116d62de45d08b6e98b3072c0e781010459295e62c863114ad316662f8c5918ba319c5d08c6494af0d9c3df8a5716e20ffc5b54ba188be0ffc4b0485589f21afc8ae8ba110aa467a8e5c2df0535215635f83671be221545de837f22c6113c8da8522a36f446c29191cb236b07d43ef519f97421afc1b38df1177a45a631f913c97431afc27c8ba122bb120c9d2871703321474275840d0062296430f8df121ff0dfc8a8835b21a70bac3344ba1a1fe13f4869836717562e145d083ff08fa43dc8ae84cca2ab189430e835903ea4536291844f0cd1450e0728522a1ff1afc86983671be22eac5c28ba106fe43dc39f866d0f520a242dd877f21fd44f61bf866a8d7f13e435f913389064e9438b819909d6111c3ef8528a19716fc22e90caa1cf43d422b9142a1bb0ee4206509f8b7e51ca35fc5210d7d41e61b38bce975b0c9c2b0862697530ffc3094b8186ce2ef235fc6bf175a427c3548367179a2f445c7845d07fe2ea44b0c4ff1efe43ca35fcbad09f21afc1b38baf277a2d7c5cf8bb10c6e2e0c28285bf267d1afe5d686bf0a021aa41b390dd20f216fc30983ff17022d6431a847d0cb61f043a9914b12c141e62808b8b07fe41e286ec36717922d8c31b8b8908ba3f1c5e050cba45a51ca259c5bf09653d761ff8f5ca0f311a422b90e6a097450c87a5011843a0e8a7e3c5c122913cc62828ccc933f0ffc4cf4bada16a2eb485c4df589f218842b0855f1f8e12aa5d6d0d30d520d9c5dd8b8507fe37d24b7d36322e91afe04d86bf088e057429387df81c207ec8a846bf8fbe06141fe84f90e2e3cc41b3840f0822038c21e83c5077212ac8d386bf17a22ed45d4896f171e13fc22e8f8c8d7f3d745cf86bf17593d762808613133e2f0a7a3c8810c913cc638b87df030a0ff41b38bab17762efc6facba10c1b11f4284860d099937c61b3836116e527fe09b81fd03951f7e7ae818520221f7c4ff858d89e616343e349ff830a1f7c1fe913321a6103c21e844920963d1c4ff8df108ba0d9c5d78b6308f214046fa83250c6e4374878875d178215cc3bc47df8fbe3cc283ac63f112209341a893f49e630614798506f8eba1d4c8a5505587721042798d0d3081e10f422490111e62412c1b38b89179a117428094451781412e1b38bc8a023227c3df4f3186ce2eba771c7530eb9227e44f904a9c9318ac3188caa9bdb0b448cc4185a0aa103c224843d227a1f242db818502ae195427c886c910f432c86e83ef1c911efe1b087be8fa73d743e98a308fbf1c5c7ae47d786ce2eb2378c367176d06162c381848d7f14144cf418582ae026c82a8f31030a13d48308551081e104407280e3006200bc00e83c50772221c3ef84ab036a19542db8a5922a20e2430f92c0830b061482a83fd0d7e30dc6208be7185613fc23e90f30eba1d4c8a589848d7f4154208801d0062)) (q (ReplayFast.packedGroup 6 0x2d661e88457155345bc90148bb81da1a543fb47758a0a39ba306c4b311761dd40a5858708d22aa427981990caa41742b580c10b1a13f45ac836716c62e0c22e860d16b62f1c1e885bd21992d6e2df83d1219918365ce860d16b52e0e5e88b991dbe2f0a5b1c457179a2f245b18b7f17812d665c1836716b22e2c5c38b8f0b7a18ec9a04b839a4a346c6908c750c6e4d0a554c58708d2052c1b38aa91d862e0a5c4c7710f312e0e0608b83171211745c9921f176a16fc877864f21552e4e5c98f5d17392e265e88f5d17612e0e22b8bcd175e2f245b18bc10a022dfe31b8fc695532dfc5c48b5917162e0c5548b8708f20c942ac85bd27a122ee0a5836706c222ec3df8b5716d62dbc5ba832508ee18f42ac83d127852de623e84ff22952da617d828296cb16fc79d49ff91c2189419484eb088e103400e8155242523861ae88e106b11dd625987750c7e37c482e837f227a06648b1844f0b76052c2c385e305d60d5c191836717722e545b08ab1176e2eac13285590c7611e49264775a16a12cc2c38367170a2ee45dd8ab1176e2d84718826508b218cc2ac85ef0b021a1e3ba878e89672e440cc89ff09662d4c343905d20a51a1e5c8814b244627fc2598c531882303422e8c4f16a6315c2c685bf09fa2f9c5b487c30d0217cc17d8acc8967052c5c88199244627fc5b284b320ba3ee434384fd21be3d12343c19909e6139c27486250f962de2259cb6502962e4491189ff0b1a13f43438bbf0966303c5f4845d20952efe6048e4923f91a1e62a862b0d0e313480a8c469703034c2944b65972206645c0905d16ca1f043d589ff21ea2f7a5c0c9ff0e752d960a58b91244627fc61f8c3d0b1a467c62149ff82962e44911819913fe41742c684fd16ca2e041b38bcb171a2f4c5e78b6708ba48b45b4c5bf0c6e196a5b2c14b172206644ff905d0b1a13f49118bbf06ce48c45b28b690c6219243d387b121f21dc484f853108ba2e3a5b4cb5921962da25b2cb6521ce2e2a918ce4917922e248fec45d22892efe0a58b91033227fc82e858d09fa488c1b38bbf17722eec259c62b096541761bf91fc93ff27fc82e522389e64ef2903c44708192de61ae835905d2481a4ffcb91033213cc0a593bd1be222ec1b0836716d62de45b7845d0c5e192497e87a90eda1d1429b89ff261548561e891408b1b0664279858d09d1467e27e909ea2e716ec33349e993d2457e0a0916a9bc3090c8e5433d864a0cf2608c61f0cd12e5e6028c2f187a0f4423c83ff2406457c52b4b919722052c5cb8c11181a307461b921f189d30465c8814b172e30446f08c0317ba0f4487a87a90e8a45046104de19bc211e41e8841d24060ffc3a5939717c53c7e23c83d108ae107490183ff0e8a05348b94de188f230245eb86311e8a3784607837f0c921ebc3408f1f1816117c38693c50bdd3c7e1bf8c090b6a4ef46038f1f06460d641ab81b9240e0b7c1d14a57899a295c2694de18a0237846034c119722052c5cb8bff1826115c60c83ff12c230425cbcc0517be310460a8b97185d2e460d08b91233e0d9c90a8bb317962e3490fc479243d10761e88457083948561b08367242a2e0c5af863107a2115c32487a90f621ce43a28771084a12642988537007e0504910c1db06f148561b38479242a2e5c23c8b63243f0f4422b83ff083b124c20e921d8e7a1d2290acb5917120c9431886490f521e742ac8b86a33f0d9c5de8b8516c22eac5cbc3d10c6248525c8c14b233e0d9c5cb8b9316fe0ffc22b8961172148661e89215a306480a909c1cb039e0404058520b8b7e17ba903cdb90536480600d803107ad479e1e88de8a36f0f4465a4bfda0ba2ff28dac8bb21fd467e1b38b94864f0c9c1ab40798c6e01e28aac3250c620cea87fcb4506c62fb27fdcd7508f2350a3efc0d50fbd007e04b801f16e136be016848d175931760b0835697433dbc8188e211e56422419a8177132511d67b790311c4241ac7ec8df9211105f631586310c5a329a0a5c8550295053662885011865052e23a8ba109f24ef4234863f029a052c24193a50e2e066428f84ab09fa13ac87f91a7026e0ff47fd915518ba36bc22e85310ed61db439c877f0d7a1e1c210809d039a07f48cf91b502fa059461393e5184905f60be8f8187de3e028dac98127ca25fa8cfcbe327ca2f826d7cc0112ea2f5c603845f02ca36ba8aac4691846301461f8bdf12fa30ec0b284591b5f0f847c0414b88ea13e45d093bd029a44cc0a58daf1d8718fc1bf913d22c6113c29180d5236936be8aa8f4508ba3b0c83884ff12c214c41ff876d0ea636ba8aacc29181630d462683ff1eff115c4b04db1a40a13fc7bf414b88d213e46178c23180a30f461f8bdf12fa0ffc0b284591f0e36c40b8814b095544ce2079129888e11241264db1890a121c20881711f0d2e8627c8ba1090636c286fc6450f621dc4298845d18b941b61b18b3e974313e45d08db09b5f309c4c08be31b5e40de23e914a9e8b40dc5a14a57830e295a5d0c4f908ea4ef40a68f4517421cea79fc5590b7a164a5d0cf3f189e30dc6298c0d174230aa79fcfb918ba3cfc3864fb98c6218bc5ed4f458c3a0dfc8aa913c9e7f3b0c27f90709d872d1c1b18bee9b5f30cc27f8c2688eb13e489984749117111c294460d8b7e18dc8a44475829a13e423a93bd0a42222c30684a4933f) (q (ReplayFast.packedGroup 6 0x34de1778272800701940014cef99de310a697c20d1a53115c29b49c59c162712690c34d167a40c4803827d1c413456853909b1a070fc47104cfd88d6182a67bc28104f637fa59ecb3d161a2cc45908acf12b6050431691fa8f7b1ef46764ce59bc6365265eccbd07a2332a58dc7a90f621d143b88b1b2406340c8728d44963735dc8728d1084cf38841338ec08f7b2c6c3de411f99fa33dc6658ce5023e45fa686c97b0a1225e24e6d08920d60e3c7ec49c59a5e142469b49c39386273428489c49a13274c27f89ca99cf14142808b0e99734084a168e0e8be334842f84c958c82189a649c05b02a92c6e671850119d927a622b8d28824f049c094862692c307bc29445c98b9230e23deccbb19c62d6466445f199b6339c667850907c242722e4cc43181e307c4cf8b5889b72c9c1328d8a89a3122c273441d85ca0c7a1e2c36115d900962ae85b3052a16a47bd8025033213cc3de87ed06b50a0e0fd8388804b3dec2ae85b3052a16a42d6844908160ee42b891f7004a161c2ff83450d62195416184f9037e07140e3918b097a41ac7108fd920623ed48eb8f2a804b47dc2ae85b3052a16a42d6844908160f141dc8571049e00bc01280310b923dec04d83fd0b7606842c592330bba3dd4936827301d202a4191861f05860bcc9c3810d0caa13e42f88b1b21fa193c26884db08be17d44b087930dd60a0c1b08cb3197e36ec20e44db853a324c75f902f20ae423c021923c89a30c8c4f484d1193a2c946c48d1509b63502141cc2517b60a0c5604c939926115c1b08cb89927115c60544d1944e11642fa87910e061d6c19784d1026e07224f4cac5187630545ef8c0513d230fa58dc3c507722c6c9af864f1926325422f85f50f221e6438187710a6213f483a93d90391325664a8d0d163a35e422b928a99272f745618c351862117c9454b1b9ae235cc6498d37163634244f4c26507a2116481f45f1868a4a342f89357039117c6268875d0ebe1d1c34085f11a9a27a4629528d9a1e2c7c6ba8c971b0635ec22e928b84ca40ba919c55d0b660a542d485ad0892102c012809b2642179c94780d124660d6a2e4c5b3233e16cc2ae82950b5a16a4224840b004a190c7bd809b0b760d1493885d10bfe175432a82c309f202a40df81c5038e462c073835b03ee0db42e452718c861622936c3570cc2189a268c18706a2134427e873ea48b0dbc87d523599ca0d8461c51fda13642441f78e209eeb1774073838723f9172625e90fb0b923dd44c35233832206fc07382e505853dee2d99439052a15742d985ad0b5211247bd809b08160094909835b0322039c18482c3246306fc32a521386f64a9a8fec19106b547de2d9919f89ee19527bdc0a9061e0b0a7bcc489081937567bd8dd507e23de28bec19909d545be2f6867ca1ff03440678388a1fb187c9af50ef876e0fa2683c3ff1a0d439e0be8644a1bf05947b750d385c60e227dcc36117c536ee23c8477199918361a8860c8e8316f46dd44638e82118a32dc6351f72196a5e8c4770c7a05945e884b7030e1d440e5874527a943361b38ab4a19711f45e850bf81a614aa85ac38703220d6284fc5190cd934ce23c847d1a6541fe1c290d306ad41be27c84a690d321a487e465f86de197a558c3671561414e0cc8358a09718d40b287f11f7344bc25b4aa786c20d9c5534f5d8f4e1ec487c877122fa14cc1b681fd11293d167a28bb29e9b3d3461b4f4586ce30da798c7190d253c7e1b38c149dcf18c485f4ba786ce2e9a76fc367183908b63d4822c97a318f40b28bd09d8740440734bd197a2133a724d3c70f1d197e31a847d0a1247dc32f4e4391222fe42914df182ca0f847c1473b9be21cea69dd27f03aa03ec9544d359a7613fc4e5915f1a6934ee6ab8d3b283e274a718c187039536be6d783671c7938269c790f29aa714042828d529b5f140493849c38a0214144e14d218a023cc268dc10703a131d62ac863b0b7a3156132858097f3458c227889097a33b8c25b4bcd888e148a5e4c8690b212efe018848c8f7f1efc5fb4b778f7e2dda4ffc63f26bd1f7e5b5836717d51f2e23e84ff20de4812306c1cb039a014c0aa458d806236ba259c3ff1dcd053623b93d6829716340a6860d029612cc0cc905d21fd16360a684b30b1a0534306819920ba1cea2c6c14d0c1a1f2c259c19909e6052c2c687df13fe052c2c684b309e619540cc87df029614a406c80e501a6111c8a893eb09d60e5c30e84bf0ca11f2e27993bd0332417432a87cb09fa2efc1b18b3f16862d445a3845d08ee14c43b68753229625725e0c45d18012efe5f58bf917aa2fbc22e84770a621db43a9914b12e51f2e27981990f9613a25dcc62f26092ec6071846a972f14bc210414d8296053430684b3176230545cb873a97633b0c5bb90ff20e2487c7a24baf85fe1a425d5c5230cd92e765c48530973350842984b9388be01ec7234b9181c611ba5c7cee321e52e1e223840e829b05345c84a8f85f617c23bec2fb0d210536306814b0b0e11a45c3814d180a30f46178c3f18860ffc54784590efa1e3c2f74b8797fe304c60c83ff1c8505365c3814d18122d646194b8781822e1c6018c39169230d46188ac317ba115c70482fb04ca41fc36c904c970f2e1c78f8c0e970f38242808f1f180e302c3199340970749148a04b63803600b40aa4b5b8a02) (ReplayFast.packedGroup 6 0x3f6c71147118e220dd2962c16502823b92956d02b096240ca954c5d10fcd4a76179839ea537225c14a90ce912f16cc44b523182ea48c28bec4f322f920ee077883a8fef03b43fb44d189e61342469c4f111a54a66091816c8e03018c380524583b24b9a918c1d7254d47068cf814aa32f0c3c18480e69b7f13bc6df415180b644fc0a8519386fe0e8c187905ca1cf18fc33382f1112142ee03d8e3ea0db44fc64950598bde4d8487b4fb982f23e0a632cfb918c9415e2dd85eea0a3016c1eb50398a3615427fbc66905d641fc1ad8131033d3d762eb93269ea30b949b8438387060e040734ec1870219a417291f09c5f088c1d14dbf8a2e154265ecf2b1c4205dc7b747bb815236fa2f8c05700b6072200fc0d501ae0e2400f44978d8a1a2a133c22125c5078623c8496802b1aa400a93bc82af07440e6812526ad005627b84c503c213cc1a68015053a17c42da81a1004a055c7178f5104b644dc7ae82c304f21eec133926d19791eee26287ba84cf13141a691750f521d148518ec124da424420c8267157a2bdc8af8af29ebb00547a8825b226e0094279815703c213dc262834d053a17c40d082ad232217fc82c90a320623b0471090af05a608ec2c7929a9ea338bc00a84f7098a07841a685f10b6a0b1c189860924b63712717c01503c217c42da856f227e324c1a6829d058a0b1c148831324b609e427b8e2f03920374020827909ee131471781c92812149468a4e2f89ee13140d081b9268e363c7174f0983da07225d9c5611765055e5c381569d4300cc0ca8b709c5f3884803826704fa40c2716c5d5023e182a6c7cf511bce51546e04d17957e0f4455e4ce58b6a467a5d9c5b520712ec68288ea11fed2e8604d8ba0906307ec1ac47bd89d21cee2208528862f032c06b831689a3065c26845c98a5213a214bc0e50b91047e16f82e50b5100569de801503c213dc27c84f3023e1ef494c83631765005627b814b002a13dc27981e1253a0a5c8ad8e2d24621f9c2dd81fd0e762df492287df86c241b239dc64b0f621dc439d8d290fbd047e68b811e8083033c5d84015906213dc0a584f31c5a48c43f385fd09ee052c279929d052e20c471685f10082339400a805903220722020c4f309f213dc418814b1c5a48c494e82791b1e17c42f584c5200e3b047ec90a72062428c835804101da09ec16691c0802b4a7404c8ce5002a013c08980e69b1f07841a64ce5a41e4a72418c1e109e613dc0a58831253a0b7c18b80d319ca483a68bc36317a5339600e840b121317fc3f348318aba16d42b885ff0fce16a41dc82df08161726069831683c316d48cf85b525960782122c043106107862da86550b92339493481b909e617c42da85eb0692091414e80250622417c161839f05120db48c984c503c2345c484926d20ad2cf690f89b083c313140f087bb9c4240c4835827f1679078687d8e211f6a40c4760906b21461eec03080eb04fe023c0f082db0866465a122cce5037217241228217043a13cc0a5825d253a005c00a8d8f052e039c716c5b50ba6370c3f34d8f898a49a41cd839906b6483c02e8d4f8c12371267ec0d101ca33f269ac02d25dd339667b8ce4921331046c78c9f064a2422683cd551a0e359a672c14b09e617242f8929d241e01640e48353112917262da85c90ca92e861dc803296370ee46e1840a8b9317c42da8ffb09e6353c10e81c30692496c10b814b0aba4a742b88099052e44fc0b78e2f098a1f9c88685b50aba15c41e58ba11c5a339487385c90f522c6c3a28d349c5f174c6d7c00f01cd2e862da855d253a09e42b884c50fce44341d891030816182c2238399174213146d78bb31e1238ba6d7d1751b5e3d726cac4110abe0ee42b84d4f8b6a17c47fd834907420e9418a84f30b6a052c2ae929d0ae20a641a985ff26d207241d8805b0615345e6a78d171b2940e600d80310615403e35f8f011b9a05e4772500d960a099469e4e2f9c5e140461b8b1f1a1e094c22b900c9c5f38bc8079039217609f459752a7822e05a294ec55d0b6a16a42d685d324630ec42054ffb86220b1a35fc6bf1bb605ec7aa46bf82ea05dc6f745f18be216d432a81c50692511c1d286bf2461345e6d18d2b243e361a484cffb1a2e362c6ba83ff121133de1a4944697672e345d98b9b19ee2d6282bcb0b20ae2cd2147c58f051d17c635485f0a5330d8c5de528f88ae4a2e1e884248be317c491880a90b6a467c9459297098a462c946c34d23f94a2e2f885b5233e13148c5834d1b8949b6710906b04fe40c2918c5b5233e052c2ae857100aa09749188244a17f033c85f523d911613aa919c2f10bd1475e25893809eeb040c7ba4cbd96162cd482b8b26823f32f408f50fda1123c268568659215d34e690384ea9a6734cc7848d38a0eb064c2734ce58a42339282bcb1f243e2bfa2f8c5b5259616d48cf90570296157497f85ad0fce174c02b918b242217fc32a8525016213cc0e281bf019e149c2f8505780ae0f5c05485b5233e462c2b79057252a18242358de309e607140df82c101c60edc2f8c8e104f217c282bc05707ae0edc8cf918b068a131468a45f1869e17c27bdcb2708ae2bfa65cccb91be650b47f84f759c16182a690c05724bd17c625e834d1a4227342f890ac9c17034406985e899ef2ef42808bb2997333dc65c4de3888211aa6bcc3611859)))) (q (q (ReplayFast.packedGroup 6 0x3cc6fc86df1cb639543fd860904aa39a2288d49d1cae0cd416c81d301c6038435c912b0e264684288827d04fe395472d8e5d0ff618249159111055a0e2c7298e5906ee03cc048823b0cae171c8878e6c8a23527472b833503a6038448b8511233603d472a8e591cb6521e15687faa36707b40fb8e5302f2393a898c5251cc1229e21994648f6b03e407a87639ca6059c6d345cf81ea4ea2287c1eb03d2393c8d98e50810f021c6d344af9cd212bc3da8e52895f03840bc8e4f095e44c472b44af81c6521c0bc8e4f1cba193c07981d300c207dc72f82dd03e2394404780c90ec61a943b281f91cd6196445385cf0b1639ac72881d301c6130c260852d095e143c264840f1cc9229e2bd949e8f6b521c07081eb03d207bc0f68e4f1ca239ac72f949d1cba395c3da80f501ee396c4538e668f6b038c3da84b1293f0fac7315487887210d4a43549d81c209daa4dc27901223962a39c2ad0635514601d803d1caa15bc730513184e600b40b8400d83c6018c19a80070d424774371800d04dd001e003800928a10c0e2f680fd05920bb41748e571cb251cca3b8e55111a44c4181540184de1adca00549987e2399a3f6c3950fd9525e0bc9348a92b12c49a4543f83f619942d2943f0a55524e2ff85e6a92301a408480e6a91f17ac18c548d87e2399c29f8e68a9170764167869ca91310ac2149487a8ca398a925c2cd05a6396c9258e58a90b110c332853f0a514d96a089364848f0b2416582cd1cb2091c72b548387da5044730547f853e3962a3ec5cb068151ee1ca8e5ca69305bc7275261886e4984735512d83da037237ec39b1cb91bde00c822e8b970fc41f68da725063982206c2eb0892169430a840d081e00c426e912c86070a7c13d830286e3163c165809126920a7c37b91d30e2a1bf434f85cb06e20c12473c09111cd51de13d827f1caa369ca3ad4730d46399aa39c3f128e347946d35261886210ac7328e6701364982a34c091011e39641a98e50a8cf449c7315465a24e3992a2fc1d302e54b062bd83a908720f8a864c2b71a412d160738f5d258211043054a0f941e38dc1f890c8941f0fb41f78e469383250c4e0496392c62d145078141140d2d1609d813d1689258e4b1892f0286257283ac4f320e9515e23e84cc9e6f4d9479b5455a8aa3d0420c8e66a8ab106c20a8e64a89f1464960544d88761a72a25c947129a050c49645cb85ae172aa24c35d03e60d5a82dc93b14de050451749439286416c51b5445820a378a2e4c5270b92039a9d9c10b245d3f4626b93ba9de7117429b4bc988f204f424a439387263bca266c3ff179213322e4c0d901aa026c04b85c89e0f0a941518f069f37027c2124f939fa205e47b34ef582ee3c8a42cc03710b13ba69d98ee89d0b3a147c981a71de93a1e0d38e869ddf3e6c777543f8a5213bc275543d834a0842929c7a524a620d2a1dc55d005e0a541948897253e0d74224819d081550de04c809b253d50ce14a80ad28630b14a17c103015d50b61aa862680d709e403585a8a85725c4a13c98d028624ca5e0cbc118515096270911aa8431f240a54ec3a32e3b0aa0ec105282b10f423654038442153a9fec68900f94fee296846e9a13078c9534a7598460d846674a3594ea050451a49db820a15524dac9791272050c4da49c3938634244ed4c558c7631529fcc1ef03d2402a9fac37f073d4fae0838226a7b30bec22c86909ea3113c7a8483183ea20c29ebc06100c6019c6eb42138a5e084a9eac06101ea0b2c0645225a7520a0491253d3849a4a948b153d18c5e13fc8a253cb89de13dc0cf53c980aa497a9e3c05b09494eae23e93aa826316cc14a835b06ae188c09883cf0b5904a6092812909cd4f1627c84aa9ceb06ac0d18e749f3303042f1844f0cd53c0621f83ea9def0e0c3354e8b8a9a043c2a74e799cf2069c0d18e8a9cf339e40d58f989ddf3bbc7314eeb9dd6395a779ce691de606947804eef9dfa06947774eeb9dd6069477b53a980764ea29d2c54f0aaa11049d283a2a78738840bc8f6e82d300b40a7411d823a05a29e0c127029d49fe36986c524fd4eee2239404a77313d4a3c53b1898e067a912d22506014ea6140807ca74b4ac49ccc11108d94e5e06780e308d94e4e21e90dca71f07e40b9538b8122023c73b51bf846a0a7c8df46ef9cb639543778e58a71305d472e5381a31a15529bec97d12f214144c35379948627ec1328a8ca6074c0c13b812f01c205ba9bbc27701c205ca9bac1eb03954db60268154a56f05cc0b880cf256d002e005801123454da61729239221d4d9e03591910ae14d8e21d842f0a614b9e2d892e68b9f10ec2e7536180c6019419f535f8b6e0b029a6c4ef0a2e139a9a5c12302e14d161778276a68707dc0b944238a2a108c272534185e617da999c4ff0a654cae09e8498a64f0cec19f81e302d14c6e223840a92df43ec4b7929d86da4a72982cdc30ba6169a8b8c77b0f853a967528590974301745d0467f8c6e19fc8b851bb83d2025c08791baa607461c13a5261821601a40fd9260a5ff041c2aa52fd81320b9c07352f5823207540c6529183ca4a42977c10b25d314fc6f152e78aba16a296fc5d10b51114e2788452a5b309942c247278e8a1c9a96bd031066a4222967c6350cfe47ba7edc1991fe5198e30f861d0332198c4884481822e120425b4f719ee2) (ReplayFast.packedGroup 6 0x30c08a91b923ba05e49c483351b4e01a472f40238032008c92044078af651dc00540238f6a4b8472781e50d8e398c25880111ca2030c017827f001615ec736802305ab02440498e591cca11242d2819d0825008e9708e4f0186079472e86c71cc612c408a91b923ba05e473483351ca6397c1cb91fe80171c8c00583e28023008c0088e6d06e6395c9708e4f03ba023c3638e6301860454010802700ca0b949a782d501ce524408681111b4e394c7338179085639748eb87011cd60cd43f68e5e85ab004473686c705aa398a011c0111cda1b1c731802305ab110c0c5c2a11ccd008e0c3802f0032008401382d50d8e398c9708e4f00ca061c0088e6d1cb6008c0c583731cae0cd472f84071cd612c4013802101ce1ed40ee80c3011e018c21686a70ece1a7c3628115005e15f432b8513098e132473285a5082515f670585a51069101e013802101ce00bc00c940702c2101c1ae442da5c2393c1b98e5703160cd472f8e5b0046004473681870d8e398c01780190042009c0328427086e10c40738e6b1cca501c2d282d582c20d720c5ce5b00460dcc72b86c71cc64b847278021004e01940c58e5f05aa109c215926101ce0d046d387971ca50b5672d818b1cbe1ed40088e6d25c2393c0ee808f0d8e398c06181150042009c03291dd096239ac734844f22421994a4287ff1cce063ea4181128317008c3da83731cae062c3638e6325c2393c010802700ca109c21580e71cce042c1a08da71bf2394a011c7b5002239b41b98e5725c2393c0ee86c71cc6030c08a802f00ca039417882eb1cbe396419a82d52556063c21b8431098e39ac73284130bba14aa008c3731cae4b8472781dd011e1b1c73180c30af610e400880231cb61ed4a00943f1b4e0cd49528e5e8047004407286c71cc60dcc72b92e11c9e077408a806505be0b8c72c8e5f04760cd489887ad287e39ac73486e101ee1b14733842d031d00463638e6306e6395c2bd92e11c9e0454010802700ca004407480f701ce399c220843d1cd6494c73240118d8e398c21c83731cae15ec9708e4f03ba023c03180c30d4a1a9c8d08725287e15f472d94772802008c6d38011000a0f8c0b291948afb4b8472783731cae50fc72e83351cbe1b1c731843903ba030c04780630d4a1d942bd8065072a0e2432b85cd0bd615f46d388ab293150fe3638e6308724b8472781dd0186023c03186a523420dcc72b857b022a1c0489a826f28ee08cc72d8e5500f649de9338da690831b1c73192e11c9e0454010802700ca03a407b80e71cce110421e8e6b108239921b9c02d04e9062e3638e6325c2393c04781dd022a030c8ee8e69096239ac03186a50e261a7c362924506e6062c729838b034249da955c6c71cc64b84727808f03ba045406191dd1cd212c473580630d4a1c4c34f86c525564a1c0d09245071649dc72952a585c60ba472d8e590f6a09fc4735241a26e369a90dd2e11c9e00840138065254a044472f9241066a395a365c3531cb11b1e01783e88d6f1adc2fc42d58d961c4c90d86c70dc608ec19a82d504d20be4943408384fe51dc6d380831cc550063da857b047a51d472a52e1a5c24d0c72f53fba932369a9a7c021004e019407480f701ce110c73352e182560db493ec12d06b1492e03281728187030c164802d04e520d641a8e648d9b399c2adce6305430fc4a418da681870b240108027005a019472b82db059a0b4c7368e5b1cb2030c150829b09c6178a150ce5705a6396416c8e5f06a6030c16d8e6d00ca0a8473584078cca50fc245852a8543395c1698e5905b639b42d28e650b160b6472f83531ca2031c08a802f099220d43668735080e0eb4a058e628187395c16d8e6d089239942268e63075a113c7358021244e399c1698e59059a396c16c8e5f018e030c05f8115005e0064013816106a6394426488350d8e1b3439a84070542162c730855b1caa08cc33a803b25aa369a913c2db1cda0194221924aa3d709341a551b380620fa2898c2db096215eca005111885e10e421a8e671cc6399404d879e922f0fc473148a787d2398a3fdc42f05ba1a823dcce5f0ec7078ca2f8e4e8b8f0b7ca43451181265192034c2f100d20194084839523da0c7c1c485d701cd12be17291ea851f396411882d7051d021e8d085f880cb021c0328e67095e398c071850f87e644c207bc0f701f61d8a257c0651cce0fc404342558c124e5a032c087293a395c03281d304aa397c0f681f303f646cc7298e511cd603cc04784af1cc6229c72e92e1257a396c73082cd04fe00f48ca44af84aa397c0f98e51011e07b472980f303f639ac0fb8e4f269e46cca4e8e5703a6038421b84b1018a000c8eb912b1cb60b4c3478e59244e521c72a4255a93a395c0e980e3019e038416c82551c9e07c40fc81eb1ca239ac729808f01e612bc2888e5b0c12171c28786d127f60852287d49d1cae01940e9850e8b8f0e2c9154511895e095472781eb1ca603cc0f88e51011e07e4735949d1cae074c07180cf04fe0e3c28882150a5a11c4a4e8e5705b201940e985eb0bfa1ee4736944d0df5144612a8e4f03d6394c07981f11ca2023c0fc8e6b293a395c16c806503a61b44287c69d086e229c73144af895e39b42fe939684ab038c0678255095e39a40bc8e6d24fa394a12ad49d1cae0cd416c80e3019e0384288850f1ca6)) (q (ReplayFast.packedGroup 6 0x76c04986a10e3e1e949a4416b82d6194c13c9191058905ae072831b010e369c304949882931d942e6405f81ca017c0a480871b4e195415c8e5504fa1b6472b405f9cc6021c6d39499017a109c07280df01b2021c6d3806500d21824931843d1cda0c6c7358e6528a2017a08ac56f1ca9017e14e816b1cae017c72a85c71cb2163c3c5405fa82e017c08a416b875a05ac1f1871d23a609c413c828e82d7001c0329494822b0a741198256817b045472b816b031e39b42bd8e63017a08f20cbd4971ca502f60b5818f1cda045472b857b1cc6021c6d383f30179063e2ff841c82d7045472b818f0bfe18241868e6d1cce0b6c2bd8e6301ee0194888838b010e369c030816b224e112c7328e6b012651ec72f865903ce1c44064418f822a395c0c792b3063639b4072857b1cc614947308197047b20bc7334197810e0fcc6d3418f822a395c184818f1cce021c6d389170b12045472b818f1cce0194893816b0896065c2268e6c832f39ac7328429012603dc1c580871b4e01842dd82db0fce0934a3d8e5f0cb2079c352871306ee099492b8b3682d701bc0b580e6831f01940348e6d0af6398c21f879f02d700ac1f2411585c2464413c81151cce182418d85b9058904562ad80c785c202e2061d18704e5021e0438e6d0186398ca05801d226d030e8f194831ccd021e04391e30186399a043c511010e478c73380f7085e492c727806324ba396c12381671ca6075c2f6852f0cfa51948f193651ccd030ea418e62817b43bc73040b9a36609ca043d2a11cd5020e2ae857080d317f472e85890c9e39a2010c10f0bfa110c93d40118bfa110c9cc400d822212ba005c00f001a019400582e524c500360038029002e00ac04d8e6508625034731400b9ca6369c72d800d1cae004472f838f1b4e002c0bc80bd018e4e3472a922504f251fa008ce531b4e109c032800b0cca14a40328010801b002c0328df91cbe0034008d2f90e35003633284270a51002e17782f11cae37e472f4007805e1b1c73180111ca2001c21384370862021c7354007802239449708e4f01860454010802700ca001c7358083001a002c73682d5089e039c0348e67068249ac0858e531cb6369c0bc83b4810f104c73240698d8e398c00c83f12481002e0038e6b001a004472886c71cc60064010800b1cb649ac73383f1222a369a005c6c71cc60dcc72b857b000e39ac006806901064b8472780c30042009ca3b800b03ae394c0b392eb27f5003604183731cae1b1c73192e11c9e030c0c78087032e39b42bd800d1cbe0b8c1748e5b1cb251dc181888d1cce1ba43929383258239948818e60810f039404183731cae001c73586c71cc64b847278115017203dc3da8e671cb6486c17282df02d639b472c86b90af6021a0cbc08306e6395c9708e4f0186045417882eb1cbe39640f1833524a9063e04183731cae001c73580111ca24b8472780c3022a13847328093031e065c73682f11cbe078c91d4197831e004472880071cd6138473284c701060dcc72b86c71cc64b8472780c30af600349248e5f0b1e0ba472c418f81ca020c0038e6b25c2393c08a80b901ee1ed47338e5b24360b9416f816b1cda3964359872f0af9020e1b98e57000e39ac3638e6300ca39a404180f70f6a01a47338e5b01ca14fc90d82e505be148c7368e590af617e4a40857c81071b1c73192e11c9e39a40038e6b0022394401080270106075c0f18e531cbe059c6d3818f25d652620c7c54101a203943ff911b0702065c43c408386e6395c3638e6304de397c04182e305d20bc472d8e591cda024411d857b28ee506a041c08305aa09b47364083a5c2393c1b98e57010639741378e5f0d8e398c0038e6b0022394403180c300ca1a9c34f871523a60f840c7825f047a396c3f683951cda0d4c1c48e590cae0a342e6829d291d08f611e827f0dc1063e1b98e570022394406188e70d95020e1378e5f0d8e398c73480071cd60084013806501061adc736844f290a144c33291211cce524c0c7426f8d8e398c9708e4f06e6395c19a86b71cda0b541f0826e8dc351c472a426fa5c2393c06181150e02018c35086e306e6395c89a826f0466395403d94708d6f020c1b98e57000e39ac0088e510d8e398c9708e4f00c6030c010857b04da1a8489a86e328ee09bc72d823324d6395473383f124ed09b63638e6306e609b472b408386e6395c3638e630106024472c82eb1cda09b62bd84d481071adc72d80d106e6395c9708e4f00c6030c00c86a10dc609b473682eb1cb2020c8cd426d8d8e398c061857b28ee09b235bc3731cae1b1c73192e11c9e018c06182e505be39b472c857b012246742fc457d802239443638e63098e13843db8e648a27113c33287fe885b111ca12441389c2102a034c021004e019407480f701ce110473340238db2396a003c00706e6395a003d2e11c9e001c19a842d1cbd001e0118e5b0d8e398c0348e6d0af6104c9708e4f03ca12c406181151082001c8ee442d8046396c3638e6300d239b42bd841309fa019472e839523d60e22209c6c71cc64b84727811505be0b8c72c8e5f066a1adc94840698046396c9708e4f03ca1b1c73184b100223944061811500ca0b949a782d523ba01a419a8e531cbe0e64086819504490b560088e51005e0b52034c0231cb60b949a792e11c9e07943638e630962) (q (ReplayFast.packedGroup 6 0x10b61ff88690b2110761b0895c88270dfc200c4012279020e2d88082880f0664295440187420e7c7a88668854702741518bb087f303446ec43f7a0b60fdc09e814312fd0fde4dc813b182d0f4e21e840a879b10cc9ad43af839a014c0e54389852a50ec0128fe886ef4414919835686e308146944341824a067a191c12503d2067a183c323060e0da46164323860e13c427a83231a22346423e84ff1366081463d914b0ea61db4999432386e20c1c27884f506ee0d041ff847d071213fc28585071b1a15641f08639075e134c0c38ca102ca12e43a887550efe165c144835d064618621e1c3c307d10ebe31c83e10ab2243c486875d0ebe1ca43a987730f0612e42c8859702be0b5c594807b07ee0fe42c183cd07a6116c1d7438988fa4eac3ae875b0ea61dac8bc8d8d08ae081429a437793a6270c4f1847d27560dce771917886e30c1c27884f51b2234946c089e71ad2115c10284ff08fa14d43b6875322f236621a0c36918710c1e54e8a6909e22a2c1ff84f515263dfc54043039782308a173c6352046196c42587c502ea516216dc5b3052a0b1216ac45d0bdd0b4e1bf8bf8859b174433442b98baa4a8a150c60f09290a3e27a8554851b00bc00e814e84e309c409e8141146509c6539813b183509be5e78bbd08ba2e32136c09b088e4dba134c4ff1c11097e03180671dc1091e113810d073d08f67b68f2902ee387a119c4ff1ad9079e6a885051ae1065e6b98d531b09063e0fa8bcc831744fc9e5416b9a6e16a208ac3e10b090336188839e818f283c1f98e3e817b16dc23640b9a7863f62043c5b90ae101be27c932480db2d841b38bde80d324448be8831111501962d982950b59017e17893728047054c6c7400b83e63c22002c0c10bce11242d64003800a397400182d91cbe0b342008e5a800f17fc18c400380be000c00394890681001e00180870046017c08980071cca002ca334007a496393c04384350866001a011c0030016398c02f81111cce10a4a32400ba496393c02f8087085610e421b8e670682001e736800b1cd5000e00180059cae017c06882768007492c72780871b4e000c0bc8e53000e39741cb91ff1cd1000e00394690006017c9258e4f03ae394c1a081e51cd6021c6d383f31cc2172c9698e628007019472d80232496393c02f80e901a6021c6d380610d42465400186e3000a09ac1f0949e80cb008c00394692496393c02f810d1ca6075c0888e6701d2034c0438da700c2465401e806c8047017c0438da704fe396c0888e6700be034c043806f1b4d001e9258e4f00be03a40438da71cbe001c72d810d1ca605e40118e57066a1b7c05c8e548047008c003c0871b4e001c140827f031639541208e56800f017c07480871b4e01849258e4f1cbe078c066869d0d12034c08a8e61000e395c19a8069018d001e0438da7000e00ec72a824100be03441394007a496393c72f81e3010e369c030805f01d2033434e8689022a39840038065232a525c05e8e52822b021c6d3803d02d5033672f924b1c9e017c06880cd000e024404980010012396473281151caa090c5d08e61031605ac34491b1031e4e3472b418f866a09a20c5c05f01a2021c6d3827f04e6395a0b5c05f01d2021c6d3800700ca0fcc03e8341032d04569258e4f1cbe021c6d382812936395c19a882c81ef150421640bd80be034c05e40c780be03a40438da700c2399c1a081111ca6491472d40bda8fa149473140b980be044411e406f87e601b673080698a4a245a02fc0691cce021c6d3818f00be398c1db805f114d01a602f8f011cc5017e00380652692017c3b18e5f010e369c03281e503ae39ac7298e5d291a51aa02fc00700ca05bc727805f00da395c16680871b4e09fc3da806100d239b42bd8439080e13548d191350d3a00140b293fc80d30a840348e6680db021c6d3806f1cce245c0378e6700da0394043850f1b4d01be03792851cc501be03682e705de01bc05c8e6525ce4e4a05cc06d05ce39641778e6d0b1e01bc21c82ed1cbe039402f87b505e6021c6d38061017215bc72a86ef06e20e3c2f5816b1ca502e60438da705020452037c0871b4e0fbc730406d80da017c0438da700ca01bc73391bd1cca02f473180b905024e3472a40bd80de399c0368065087e039c0159100817301bc733806d00ca0ff405c8e6b08824bf40738e5900d239b42c780bd0882021c6d3948d08e102f603486030b5620fa05cc06f1cce017c003806500d239a473680b905a21ed40438da700c24bcc37d8689000e01949c68e552752065c168854b23b60e2c18385eb08d102e60f2934880df02e42ad405f9cb6017c03780c71cad01be0438da700de09f472a818b03ce399a037c18b1cce03dc72d805f00de02f4032825f248e091c213844b088a113472a8e6b1cca39b41198093282e0b6c8d0826d2345097e0c58e6701ee396c02f806f017a021c6d3806100ca396404882d3111a1b8c8d0825f1072039c213844b0d4a39ac136d45f27fe393a12fce59012203dc0438da700c20b941718e6d1cbe1ee43fd4247831608f673380871b4e079e2b7818f87e639820c5ce5b105e017e02f88ed0d9905ae238854b1cd1037e16f947280bf398c072805f01be48ac0c540df817a05ac72b818b010e369c37e8e5301e6109c07280df01b20184003806524c610f49138e6b1cca) (ReplayFast.packedGroup 6 0x16c469411d83ba0472063ca0f018e430a287c89b2131137e27a84bb0a990cce1768276808f011c26f8c4c81cf0e446de40479302143c62780e7187a011c5fb820d0c961ec43b883328a1f011c073859710da143c2cf85cc8a1f311426f8c4d01ce30f422f8c510b82143c2f7459f89be3134073859f187917ce3a485bb0d020b5226fc04717ee21b40738597187a16dca1c8c09259630cc60c83d124061d143b584df1a5117360378c188b3f302422e83d10b3e30cc5ac920309fa1d24126868120ad167e073804710da165c299c4f32649143e0738c3d008e2fdc3cc87710a6e137e1068980896f1414a2144618b6e4b2a023c46118a2309c0238c4d01ce30f42828c0908ba14c43b490f90eea3112230cc09096e13f42309169189d12de0738c3d008e313422e85310ede1a042308c4f0c7e0b542dd92fa8903189430e913d09be44e2230c461184e18bc0738c3d008e3134604845d0c8a1ec43b8853109fa0dfc3364461984e18bc0738c3d008e31342dd845f1e8d0cce22f8536850b47e487b404781ce30f42cb83110b6e309c023930703fa0a14808821713020ccc299876d0ea650e45f1903718650cce0738c3d10ee21ec27e850518a23d74336428581ce165c02380cd184e30f4518828509fa1414628889106910a160738597008e4c1c0fe8c27187a14cc3b6875317c62604401914b183211f43578c32808f309c0738c3d06da011c518837f18a214148f787c50ee246044c04047808e30cc07385970b6e50e2023cc2701ce165c2db838b187a131c27f82850a624ccc22881fd0f9218440238c4f0bf22b249a28c45209e09945f140478342039c61e804725963062142cc2708fa039c61e84ff0eda1d4c5f1914b130106a62e0851082370994142404788ee18bc32491f50f521e9c3d887450e9e1dc49859141096e1204298804703ae05d40a380fb0d5a4a02073cbe3184e0ccc56480e7146206a4627811b09fa26044018165183213d425d916108ab0214a0884ac847718f41f092d881cf1b2c08d84550a2e30cc61381a9189e18fc28c851b047613dc27e887710f6260476080e706fe0e8c5f181110aaa12ec2cf4455988a314411d84f70352313c08d84fd0b9a313473787c10ea61154228855509763064a298c2688ab1734626811b09fa31443198fc6847708845fb8981043e046c0f785410a861734626887515920bfc613833324b601ec8b08e151c8e058c18c80dd05be0b8422a8461053a0b247068e070476143a2cfcbd11831133e25d84a6867312ec0b7812f824604bc2cf4333a71e046a0e7c4f7261a4c720d4c11b09fa21dc43d833318a2145c28d8519184e30cc317847d0672191c3d4875b099e061c0d4886d232e0dfc1ad83a3052245620d4c11b09fa0ccc62885171866309c23e862f0672191c3d4875b099e061c0d48c1909ea195428c840f1812146c43b887b17c617cc0e681cf0a8615048d38f89130117ce05482b501ce0e141ad43398666314408d85171866309c23e84fd16ee41740c384cf0eba1eac87b41a982360ccc62885171866309c23e862f09fa19243d487450eb645ac26781a9146213dc19c8655044217ca307c4f722ad0ce623c916b099e04dc71843338b9a313408d84fd0cb60cca08dc11b18a20ce462789810c1e1b84518460f8d8e17346268339189e183c5a7877d159117ce2dc8b768b8f19748a385f286730ce461384bb18321b342e387908d9b1734626860f023631442f7865b8b82311219cc981023617343668bf70dbe28c432d84f51832054c09e83388cb71b345fb86df14622604745865b1832054c09e8ac91302496c371c07b1b99196e3668bf70a9e086c2a6811b18a22f8c4c0865b1866309c0b981650a123e42370c62b06d62d3c2dc86550c8e13d427787a9183230cc3a28bc88dbf13dca0146cd871621b4365cb770d8f16e48cf46b7a6820e9232dc8d3272621ca19ccc51189a311406085c11e95046e08d85cd189a0ce462784bb049a30642dd8c270c1e302490a939d0e910ce619c860f8b9a313422c8c0886732f8c2e68c4d067216ec44090f4867319b4622917f0f4e1c1c3a78981184e0db4318864302ca4d0c19c91670c2e12e42bd837f068e3dca08dc5cd02361534228860f17ee309c1bf8c4d112219b462785bb20b1183e08d854d08a21734307811b0a9a153c745887710f61a9432d824d189d1a96221805e8cb7190c08d854f03da0e2c6138be313020d1c0b990de8c1f3134448866b0cda313c31485bb1e8d046e27b811b0aa621b41bf86038cda4b741d1411b930213d460c84ef186611e427b8a31027a046c8998c4f188a18b48c2411b89ee180c30780af0032046c805886c8c1f13dc518854909de30245f1836517ee402c10d8f0b1f12309a301c4f7044621b22e6c5cd0b0e313a2fcc64f288d178636087568b9b4ef46048c450c5a13d42778c19243230ca2e5c4f52779171e3a292151811031e06390da8b2f2d3c1b5814b14611646745846d0a99163e13c83568b0b050c24c45818b02366c2e18da08b0316fc2e08d968afb367c6d285bd1b45156e7c98e168a6b3f747b981791c4914a62ac85c30b01144e2d685a705d6179a288ce490bdd143e04891e88a17152c8e345079a6a1782257c27908e309dc176835682ab016c250913f02a911162d8814a886b3f047ad81791bfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda452841f786c230a209ac6210c46186c09a81f903ee19aa743c5b71d7a1c0273aceeb1cea3a1c7ca462f8c5a18ba6f2c1411331079e0f385011bc927ae7cc89eb06ce27b27ccc36915453e4e4f68aa386d62a8a645c367208518be317863119153e261888e548ecf13bc3b34f7f9d7a0b027bccce502951d9e30d87669e073c0c7834f7382020b0a7aec4f526493d4628b91d48f671ecc8aa4f4b86924c72784c1050361274e4e98f0906d628ca7a3c143000527c655d836913e13cfe110814a9e1703848a147678c42145c3b38c269c5f37647174f0986ce274a783cb4d06d6052c5174f0386ce0da40a58a169dff302c02383ff18691c0e32487a90e8a1c0c781832e878b0f145654ef781c2033c18d4ef595963ba61b48a009dc7130465e416b84f205aa735d3471cd5174e2e9940495d32ba41b08ac49dc3481c0c24ec3808245ea760c36913f93af60d882c29d733884795817b1fb13a865c18b12842f0d8467d40b5816a044a0c9c21709e6064c9f44b81819e2e0274ac369159d3a461b08ac095e32b3c1b08af09d1b3db40bc8e1e9d0b36bc9e593309cfb4f1c2534e738c5614048a24e6d889e38c2735c123072539a61b480469ccf4e3c7b74e6582ca4b3a33fc1650a1219fa0e7c221275a073c36f4e6386fe0b3489e8e51223607d4983905c831f17442d782cd24e6187c30d818f06b12d4623084f916a139867cc86689cbf194c1634e5d8252165a72dc1eb02e5396606980e304490c860e88057064130f60c88dd8843b087410b911b001e30f272bce571cb2105c20a8eb89cb3423420d8ebc9caf3afc8508419211d26ce26189b28d4b18fc352824c9ca70c547294e5586fe1e6c1d190111caa085c3318da70cd139561bf879b0746404410b8da71ca22eac336861b08821c6ca104e539a4a369c84f4e5186fe453489e4e4f8cd2187c420440d8a2e1032726c10301651e860a58a0a801f003c3d048df801e237a245c00f0915104e00784128d4b003c3524831801e20c20e7c00f039d1006007840084db003c13642b9801e0ae2724c00f23790036007800c80bf003c02f4b45801e2d12718c00f1d85172600785c89c5b003c77b4e09801e4f4a62ec00f18b9376600791968707003c1c14dbd801e46ea6d3c00f1eb936960078f509b47003c7504d99801e484a0b0c00f02c12dc60078b709b23003c9f64d81801e4dc26b9c00f26a52026007880889c7003c2714d71801e4bc26b6c00f262535a600791209a4b003c8a74033801e00ca2b1c5d1052a158a68cc77f0eed158e2b186669943159444b4c7b89fe0a1262cc517269a3de427447d58faa309a2b1d2b50ac61ba25dfc02d177d314614a90cf00c912ae1ea93f70955313e05a93e300aa020a626cfdb22f93116312917c987b06641ad45a389de145c310861b09ca168c6134c338c7e13c425d8c328acb003c2b24c33801e145c9d786a5184f145c333418f831e169a2b1c5632635103689e861d06fe19b439f900b09de10342724c1f8a2e153a3e3c00f0f8e2444149848a98330e648964c0998b219125fbc3ef207d1d062ac874097c713d42604bd18af642ba5e6c4ef27792f063ca82d509fa45ca5d0d01d1c9a09f48274b919bce388c2978e1e96ef099403c4b5190ae052a5a7c5b30b512cde1f09044965313bc42b4ac989e24cea549c4b11ebd2a062dc910a94ef16f40234a73a5ae3dba534c4a1192528d627a854c946316f42f74a1b8502381a4f3c4830265274e50d836916a1104e1bf879b082527069c79343112126ce27c84ac930309948aa493f927e3ba24a1c943034e069477f49438006068c74848df812e237a49fce850356068c739484b933e212c617448d89de13d42464917813e000a14fc29f1d29243604680931cf923b6048808d01263a9a473c4f50959229e2de8b36913711f4660448b891612240194429885610bc21490d8911b15540f7854c8d4b19ac2a786a50a990a863a282a0911701942248896910302b416d808302064bb243dc8970f5a01923b4d01b06c21da243cc4a102a5125e377849700f921de77a8e1690eb0a5493a47a181321e82439c44308d921a60678b909097310c2848c2290830dfc1ab483fa2fe4c2479f483984e224fc0a18982906b3c1c00148318cd23d44335407d807203cc0bd807c8d430c6483442cb81220b2c350457d8b0215f240ec0f301d63a32393c29525cd0fd68a0872707e91ffe23e84ff28451fb6168936323311ee622e85f68f6f401c835827b20611ed62ac8c548f5b112420547ab812a0afa3d2c27304f20b8415f47979286270453b813b183d1e2e07a91be8eeb03ac9cf476f820208923b6c76d146a04f409d8c1c8edb26fc4a081431309029607680a48ed30da45274767a7e613923b2c12d24111d8e1b080468ebf1e6c8a8459f83aa167a352c10f0d4914a63198528860f13e4183475583f65212394c63520451c8e04893d48e3f07bc95d442389de108a38dc5af26091c562189462899f13d426747118a765112380c31126bd1bf621e881c8ddf068c97a46e98b5e4b7a00fc02b003d1b862db8ffa8d9b13c44394323836a0c8a365c08d2715197608292ec8cb70e147fb430b8b6a0c2a308c4ef1f99007e00b801e8bf316bc716419b8a3e066a2e6c43f0a15138608092ec831f13840c7459f81da50f22cbc14f02a6) (ReplayFast.packedGroup 6 0x199a177c27326a20bba75bc61b0dd13a767f385509d2707b43354df98a3e41d26d9ce931d6e36cc74e8e711bf23b1a676c8351e09297e20593bb1e69269e15c85a8841b33b44d3820d1521269e4d38ced14bd401e070829b28913ff607282729feb113c2954f679ece25027f4c6cd13853efe1f0909a8ab742242a5855a9e6f379c79b8fd2891306642798489081213aa77dc0e51f7d179e06880d30bcd079e0f38efa9f0350c41604ced840a080c6764f6793b208244d34f3787de3f525e4cbc91bcd0c7607080cf06393cd62ed866c835318cc0d441978a42065a77ed23d09cd065e0cb90ac83cf079c6be84ff1ac93bee0f38d8c9ddb16d42b84ea188be31da43bc8771ecd3a068ef93869cf33db48438335205d39d64c58265135939a62aa854f02224ac4220846c927f24fc6d44e27983e2cd24d7ce27135e0fbc1f990b69c4f42cc71383f121613906132893a9c533bbc6d483ef1cf2000c71481a51dd938e6893940b0fcd144ea0285129c57515479b8f349c533bec1f78efc9c03380422b845f15f938065928af988b22be24ebc4a50ca615c23cfcf8b26b2376a301c0410f3d0e0e1c18602927f24fc13e8e74935f38a41f68e2a935726bc4eb845913553786893936b0fcd375613c934525cd37266f08dfe998337546608dc89baf0b8c18d4dc99b92375a4d7c45708be26ba6fdd04720820fb48244de1a0560fc48174005800a16a2090ce39024239022d5c5a90b56026c2b24a1b943650a46fd827f1ff9286e8128a1b1fe937462b780c69b9f442c91b4b3196462c1c7508b309b27364c7034dbba0020fc48024d93a0820fcc8244bc997923f5a6adc0ed2351353e6a78e069aa7381c82383f12091346e832906307de383a5fbcbf71a35353e82083ef208d34e606880e1044d34be1568de09a37381470083ed1c052fde5fb83f307e240ea5fbcbf720890856079821499830fcc7c04c658882153a457c11125a114462df85108a1f143c457946f1c3d08ce23480c6832f08cc0cb4c63a5424dac1264c59a6864e3c3354c1f95fe0ffc58f4bf580f606025eacad302ca2c025e6c4ef18b1065e6ad8d930a12065a119cd530466065a457c8af07da38625cecb9d0bed2f261f98fd2975f0b942f14ba5835e10925c2c3d107e92dbe7408dee96af0f441f083f495d342fc2a947bf89061efc1dc84ea88e711cc69442ef85de19a2570c4ef183d29be22e82d51de61e542fb936305a2076c8d542c5813202541624a6ba31637fa52dc5590b86315252ad3190cd927c653583e114dd268e8c592d5058d262667d8626926b16fc9e7489b9b76226a3dfc4831a72114a2cccbef06ce2dba150c3650b31082e1058c6504160a843b189a285431efc150820b1cd2296a3dfc20b0ec50a86105804706c2082c3df820b008e16e4318806f198a3d5ca1c8cde8417082c150898906c225c2150c2a104161f7e3ef8b5717a90a8649a82a104162e1249ac2a10416373c5ea42a1926a16e4150820b233e0d8455c8bdf17ca117c5d7493584160a8449a836117ad24d61508ce50c961ec43b8820b06c234bc5ef42a184162f5449a85b90c961ea40378c5b02820a84381824f18c524d610586a917aa316c32581410f520a848fd922318bd10761b1841c91b7275422e89ac90730be45d247b385f62dba105c20b24e10d2e92d918b010a346a105c8391416082c321834b0f660d842e58cc106c20d9432184c11fd228a23d9c6310c8a1ea43a287b3144625cc2e58bed17922f345f847b38b6a240445883691ba215d48b584ef14a9082e1058a0a8e1f09d4294c01b226d0dc66e888b0841718c432287b10ee2082c1b0836512620d943b48d2f1459082e318864513e20a742f587b10ee2082c5118bf312e60dc45f5420b8c6219143d887710f5e1dec37683690ed2294446d893504ca14a48728d2900f61ecc0ed820b0e1e046a41ccce50f4218c432287b10ee2190c1a5806f10722ba426291e515c21ac42b78bf495d320e4321834b00de18c432287b10ee22ecc13a84c5200e40c4570827d04f6388492e906a95c30d845708ae91a5e251a41cc643069601bc3188839277a13cc26291e50d6215bc5fa902315c52fd66a7926c9073190c1a5806f0c6219143d487450b6a2ecc13a901b277a13cc6ca8839204613148038f2b20620cb41328bf4a047252455d8f5715cd20e65718cc310720994816501b80de04dc7998ee1277a131482884f32146424441c916b236d33061b2893098c7318c633917f0b7a20fc3d782890d024f841604b8586ca0d8451049bd88be2e1241cccb107fe3302138c83904e226f2518c45f14613fee0b89347268649f21fcc3f91ae13fde0b9934726964dd27f4cfe9256e437a7f4d0df02e64d2c0f58eb89fbf17048574a5397de0da452947c7a79a1f1a109c0fb042533ee30f8cfa9fbb13cc99c471f821e1c7a486c08f1219070e0e1849f02a53f6e03091948cb7038432d42a385e60a8a7e6c0f929153d462d994328427076c1094df59fbe1b2a62ec79b18b91d0631c874096af0d9c5ab4cfb8c4a3d449a6489b913632fa553caa71be92b8655e836115c1085e10b90d519f53e662df87288327033c0c94f9585c6457278ec19911c104be0978170917f0da445f4eeb86d62d32645c3691916282275ec1250b2d29261b48a4883ef07dc66a4a519e3a)) (q (ReplayFast.packedGroup 6 0x1df627092ed0cba2ba2388c057058d1a4633392db27e1174e63285548b070f84767419d89e20672261c4c311a506760ce87be8a6f15742d885ad0ba64b9a23dc3e108cb077c7088df688b709c44b182fb13d510962d892ca840f01bc0a5407580ea49c204fc5b1233d01d603a8643013e3394012820b0622051672a8014813f01d43218f790b6a020c04f80152872433a08dc7af0d021ea439c8786813f157404185b1002a50e42e890b70b4e1f241d8882c80eb49c408d8075176643d40a286e10a06027c87a842513e9027e1b4809e828b046c03a87dc813f49c408d8075176643d455f809f0fb901d60a2811b00ea49c45d9827521ea190c22d83110dc2140c1b4820713dd116e0a2807519150fee1b48a44828b01d49388ab902362ecc87a83fb013f1b842818424813b0dfc983407580ea18c404f86450f521d1404e808307963d4424c91411452444488281ad08e5027631880750c8a1ea43a287ed0c6243d408d9271176601d404f86450f521ce42da81450dc202742818425157a4a3c5624425862209d43218206828b2a8c0238eeb08b618c432287a70e0e1ebc3bd87a90e8a1ce4132855918aa160c2dd8067084a45040a28b4688b7011c31886450f5e1dec1b58f070707296c5aa409f80ea027c51286310c8a1ea43a2877c813f01d43189271013e020c1e58f510c8a1ea43a292031652161204fc0750c6249c42da86450f521d1404f8abd07a214da04fd0f524e201d408d86310c8a1ea43a287af0ef61e9c3838739008e16d404f847b0f6a16ec22d87c927361b8432a846722161c44232838288b7116c5a19215168d11ee60383d107ee126222dc5b504ca15643da85830b76019c0a28425879615c430d92fa828b45042498499180221bc30b847b027a3e6c19f833b264e116c0f186b50ff5027e87a927100ea046c5d982750b6a190c04f83110dc2140c103409f8c6219143d7877b008e190c86a809f14b63baa04fcc0f16aa312c04f826506923a5a03ac11b0d2218c49388bb304ea43d41c586450f521ec439c87450ee20da403a89f313f60f4422b882b093234a4872842506ce05149104075871625bc1b38369142a28341e8807492df0c44370918b1972448c50d482d86fe297a348d0f5023649c431886450f520da43a28bb304ea16d43218ecd0d220c44370918b040e27cc1e890de8d230d9c34883d1141920a62df834912dd01d61b380748fdb28943bec3d1228228a2395c36914791a463ee836906ce3b349018a128b0b2d241b58a2a8a6f3b342c243fba0862cfa1bcc109058d08061b4937880eb192c3d887710f5e1cac3d4873908e6115c87283fb084a076c03a807b06d20de208dc20121ea046c32192710dc21c04188918b04f2081e1a48cb8840314dc3f6820102361abc29b8691040e27e422b93d113ed081e1b485368403046c29b8691053a448487a838b1c02192c3be87af0f622b4441689ef10522b7c34087711a52439416a85f70402081c21d8dec8efb14dc08d869121ea0a741c5877d0fdb0da44f9477d8c620c9432387a70e0e4d843d887710f5e1a041b48807140211743868c090bee3bcc9b182d101f2076c8cc4691a2420da44fd4537a242046c14e90f507162b14412882713da2ae455e864b0c62115c3d891450ee213f469481fd0402081c29b8acb0e021abc9838ac306a639cc8058ace8a6f192c3d8877108ae1a443f68c0882371df408d91210a6e44c451685b508ae0da4a2d90408efb0d9c08d46b78ba24b9a08dc6b71c9a44844f5811b1696281c59f8b4308ae11cc3be8b4d0db209940d786091d35046e82186b713d6192c3d786ed05e60dac517811b00f624ba35bc6b7130228b68828a0c930314dc35b90f5224227ac2da8a2d2262192c3d3870708e607f41b483a31412285c1b68980945b2d2c5a1845708e607f4a2d83a316920dfc7398b548d6f0d9c35b9114831f0dfc0c746b7a1ea448429b85b50c961adc3d8877108ae34a40fe836b28b60e8c515837f1ce628da35bc36b145914de89089eb21ea1df41b3913113a6192c3d887710f5e1a04321845f0a6e07f41a486b6a26344841b48a148efb192c3d8877113a644c422f85370efa281c102892ea26330fc5a593d91809448627a932509ea4ef489089d2a25b088c15c51218c86446e2f58588917f444451647dd917e1f7288ad105144924be88a836906ce24ba88ac95d06d624c2888c36b06d22d2a882c36b06d22d0a87ac20b0106282c7a8cf5100ae0b6a2c2d2030b0a2b0a86fc9f9240627d2867c5d1219d1e1e3c382d521b30ff42dd87e6a1ab02cc7058670a19f1f9c2d890b70c160a5ca0250b78bfa440c3f350b3a3960e541ab50b189de139a84fc5fd018d42265df9186a0eb50dc2ed505b9e124ed21e4c0cf07914166028822f2701415e4e883ff136141165018aff013e2ada708c1df1c0609ec7084eb788be255a52ad13b14a90aae17d82aa8ac70a5475b8562a083285450993d1142140fe65d8cf907fe338a81dc2651325176e2ee85db1b5d1dae3a2876a9fcf1b641d14bc18c7a3f9a3b5c76b0f222f0281bc5bd07fe3a92812c5af2729408e1ff901ba7ca346463a4fe7a4ca2de2374c6e9191e18e465246e98c7618f46b146719c9a19c4305424b84ea09e412586e89e6b34e41d14b8988be14c45c485f49e0b439c2f14ec78892) (q (ReplayFast.packedGroup 6 0x2b32676ca1b1616280c8228f46975f154c2a686530ae2157ca058167018d2dc6282922d0e510f361d58419079a3cc40514a8182ca193c5a48a81256e396c9a58e3f1fd605ec79e4b49809243bc1f48f01005e05c43cf4a818c9e3e0a266c47d099920d641a8cec82d3006c0b44a11898e1482006c00d089e15424d3c15321fa1e5c79545839436160a4a1c4c5213d220626c85208bbf41ec2ef415789ee055a43dc1fb1ae520de11084f70c1e1b7c7348441272e48fc1d18d99033204140e645f9804a22022b2c63f05a6130e1bf81330b7219a489e83cf175e034417583a305860ef488343cf9cc204ce0128564816716e40a5409b859a161c00a9127013616d409980b30ade15a41e7918f10be34d41e984112636102c07280d301c611248e289a7241e016428780150b6a182c9c284c3135e2fdc714816f19820cd45a444c3824238a450843cf8b0e0d241e780b3059a161c00a80cd0416130c0d8851e8a4717fc15692e689870f3c066820b0b0e0b3400a80d1019e034c205802f08eb0a5441b43cf816615bc16691270b0e0f3c069840b081e0ec41a484750bfa4a6a23ac587002a143c281851e879f02cc2b4856f059a04cc2c38015224e026c2da91c503620f3c8c783d30822102c07280e30892269c90780590a1e182c9c2894317ee292c54c826514050f3e05991c50ade449c2c383cf068a143c1668587002a06c4304887520c10f3e1668587002a16d46d58a0d06224c1c2d28dc30c162a048e340b3859a161c00a85b51b2a020c7a885b51b2a020c1668587002a5014069808901c60ee403a813316e2006402d83d502de0d2477180b28267161c00a85b5079e36542ae8083280a14dc07181330c8250b21e7c56908ea130c017819f019e06c428f83cf0309147e2da8727052a17fc16144c390f6104223ad18f1a6a4344205439386d62572173cbdf17b22f6c1738970859b3d84166863f0d6e09e493984470c3e17442ae809b0b6a3dcc7bc8243242211d430585f9055a360469a918f04ba16bc1e7931b00b21a0c89c851f0a2e12f41a2816f07263ae4539893288eb3d8435b8f790ade15742e88f73059a18fc13c9273088e18242918345098614fc2a1851b08e9148e939818f0a76145c2ba918f2635130e0208523238e130c25e847582e611d27bccf610aba49cc2da85711fa2215a6d9ca1b208a36ca7b9c5b51ee615c48c692d50c153dce35192670c153d860c28b8709ae4ef2080c1010361080e07c82a724de080c1804ddf83a20734092936c9427387471184c91bbd16be2c38ce5029616bc50980150ad24ef42e8837f0b4e13cc8c783d308160a5c8124a1399ca052c2c38a130ba20052509d2230b0e33940a580150fce284c33649f386fe27cc2b24f1d86d2292a78dd3370c460192173c50508ee0b9a78cc27d04f6386c96a90649e0b2d9c1b38be692d74f2415e9108859703bc165495f934a25ac4af431f81c20c7a4b5c2ff05f225aa706d01d210209ec8274ae59e3a14aa4d2c2fb05f2269218fc0cf063d20e678d8e0d02ee3d823d9c7b3155a2b9417e8b168f6720e43d98cd491570c6445581111e093c4607292389bdf3f947f583ef1bdd38263008e089e0f1b649a2860a9c83390449943138b6e462c92d8313058d3c1607280bc96232b640b28b1086f3462c1bc925a9de3496c08592fe94b3401c0cf8a589ddf03449574eeb85c6458a41cc2ff10713b1e199934522c536a62218e6c928736a44a183f11ddd2eee7938dc107de3c924e5c9e307c2272a5c5d2a126d6199a4dec9bd08ae11645dd49bd937a2e2a74dc44304993a1e2d88e109d0b13cc77e47a38f460e92574c36915d139fe8158437206517a62d285e8965f3ca479283ed1e4d25264ab894505fa25222c1cb2f163241142c14e7388ae2d5a736cf050499250e4a18f9f128639fc7784e5da6a234dc8b148878b7209e4139936701a23dfa090c121110d091e12383a095d31404574412182420fc41f990c48ac316e42b082590ae13956146940e9c5f3dcc7bf44cd89fe13326a4c45d1239284e1d8931a9423284c5088509143d0f06950912707d20f0427240b3816625b248bcd631a92485468f40b39362054c3b680b3122e2502708c55d0009346668c8592977f18d480a91711e21247628285318a6224747374241848205aa061c273177e030a700caef06ca280a41ac003106a0a9c78c4a399472104225bc45f096d37de6fb8a3099eb33d41b08c489bef1a1c3a04b8388ae2e0a6f6d37d12fa1e544ba4c658b5616b4224805e98bb0a4c1934c3d81c2038c2f447ab81321eaa60cc19506b909b61368ec6981f0dfc85a907f227a39b433449f393e621d25aac5db253529be3d887710f5e1a043d48739262e29ba5a6cda305323172526c36914992d061a480cc8b0b16141b48b410b092d261b38a2095d3141453c4989843644b23b3c4830ece2622555c4c722192a8e085846c8f7f13c43df4a5f812e3a1210ec44f043928b60658e2e942b052c4e94a0d86223a1a503c2e3183112de31a84b68f7713c472e933c8acb0a54098873e85b71564a2b40ad86924fd204ac5b3015a0b6c3dd8095015627cc6cc888b0c4615940ca933693e70a54628835b2536112461e49818b6624024b7c5c1279d20b6168916e8ff70d9c55547ed86920e7a3eec27705da0e7a3c3c02d033d) (ReplayFast.packedGroup 6 0xe9c0748177245e37fc1538e97006e03ac0468061011214b4085867b205e152c2a2853f087e3f0481981db07be40b421983ab083206947d2809704aa085403f87310e6a1a3434d80a50d4d01fe1c5902d00fe100c263834103e6409c1c7902125620c7212ac0eb006e06947d280970832076c030810b01d21b5436986d10d1a1a549bf80a58eea029416482f51b5e095481041a5834a0f321efd12701110e9e1d3902f01d248bc6ff808907e643bc81443a781d205dc044843f017a4942153c0e900fe4b32044c089205201fc43c408981d248bc9ee8dfe80ff01fc74b8053011240a4153902f07e60e9c6ff42a7811205dc27b80e927660f7c9ef408980fe3a5c0e08fc103763e940ea8053034205dc07480890d260a9c8c68dfe854f14b408580f304221b5436b868d054e3fc42e7902120621fa492842a79a424324158896b2042407c73f8722811303a4044807100fe3a5c0e0852502ed01fe0bb807f20520a9c250852500fe40a40bb90310ad64942349c4f707bf10fc1ef4525a7e24b4c6e444a1854e06840bb81b51f4a128494c8f5a8943118c34e902f1bfe03ac349935d205a449c6e442a780fe40a407484a0840740d4168902080ff01fc07580ed0a4a37fa03fc17701d240c403f8f5b245e010c1e581a10a5a042c0748dff07e640bc2a58fc103ae216c9ef843f08da20bc153902080ff40c40748123242e40cc03f82031bfd1a7636193548d33113c6d7417782ee12fc818468b8b1203fe30480fe82ef05dc81844a180b6444a0bbc177205e1284814867b81d20fcc9178dfe860b462c117c3f31bfd074e4cd836112f105de0748177252e4ecc9ef4177894617b2044c0891bfd042e818810b1f8203a421a902f0a9605dc020822682ef042c7e08435205e152c23481a102ee3a5c1178dff006e03ac030808d086a40bc0858fc10bd60084304903520420b4415380a10d261a6433d83050716476c38f81d3289a40ca153c29d054e16bc7f8468993661312292d1d91f8105de292810b1f8205dc0e28435205e17b694a84688a4b042c7e0843508c640ba0bbc435205e042c7e080e902ee089c231c54b206105de8c58dff02163f040f58f5b02ee1bd4787443581d210d4814808908a210ee8778dc88873048c534443581d20fcc92d8dfe874f03a4889410b82160b2e1178dfe8553462c74b422f81d2496a101c12314d240a401b807127be0fcc893902f22024d1c816828d1f4a06841e6410b80e207f40bd8f0f269610d207fc56f197103a6154936b0552034c81a80e90a4a40a2074c22f2066042c817842f01d20fcc6ff810901fe041c8108e971f8217b420d82030a5e118a117c10b205e10bc15480e901a6033c9699127205240b41f283f301261054017801d1bfe08bc08480ff02de3f048108e971eb6080c168806303ae4732154c10b205e372481583ed282240a2101c83b23ca3fc2085c111021640846ff84390552173c7f882030ade4f7a101c20326d640d2154c203206a042c0878fc1020a3a5c088902101a60344344868b0d1a1c6434a843b20620aa4787875520660b2c1db90290bfa502c89385e3074e40b42c58419086610121dbc4a1076e4142165cdff00c202349ef8e7f1f9a0b2c813901f0ade3fc434e926e8eab40c429f85fd08d110ee21d90308d3b06941a98fa485531a2c34a82a90fed10ee0ed81d920661d548134439821637fc0878fc1019e1a72101c10b08724f7c10192a12065080e0878fc103b6041474b810b1bfe10ec074811120420b4421c902900c24f7c1019101224e40b4972829d231d1a7621a817b0d391bee1a9901e88734af4815843902224084168810b020a3a5c0878fc101d227842b782028d3b469c7874203811a37fc030869d0df61a7c34a8037204232e47f882031fb527860878fc103aa075c48bcfa5268e3d6a479d2010ac1091e1a48246913f27d455f813b12991606566857d86d2280a237ca7d07c22a5a1e3c5870029047e08f8f7e852333d46248291078d0c26082887485230a44184837f00290c265e28b410523312414883c6826316cc14a929b18a204c444f84490bce443c7bf42918b02366c5e2857d01a20394148830906b647c40cc8d1f08de362c6bd845d11e606d40db89e1268e49d415f8d97081e0ffc7c392691e8205dc72248f38b022f142be8309074515f62c08d9b178a23cc071819106b235cc1ad861f1b1621a414a845f0bc619a45e2858103220d6c14a82791ae6362c1ac8625194a367c2be904d217a0cd47c781f9122243c42808d7a91e716045e2891711e6365c2d99311052a188c00248f3922e23cc52b8d9f0b02366c6c586131af6414c0cc86251d09295e2c08f4a922f23cc2c08bc5123638c40698b551cc2198c6bd8d6308fa295c3ae874700de245a479c581178a0ff46288c4d1b2e35ec1ff8d1e8b03366c5e28ca506da0dec1bf8d9f0c6e36546cb858111e61f0c3408d9915322f142dc919f1ec6362a6ccc369189136562dc82951c212f165e28c489ae731246b98bc586ce2f126b9d1f1044213dc0e682bb0ca933b607991ac976713f421990e8975f4dac2a6855302ce1fcc9a2855309ee194c06384e10ade0b1c50d89ea946b28d45d78074946b28d45d7c55324d215bc9b5909e946b161c51a8bb31a6e153427b86530aa617fc5d784e102a24a0c1638ced1436)))) (q (q (ReplayFast.packedGroup 6 0x13cc99040a785fa0bec55d40a39ada022628b8c2705e219aa040cab700ff0d9c566407d8eda38ac41a8b8c80cf0e946eb83a080970fdc79540458b8216fc595403f9cae2bfc1328c78807310d4817803900fa3f042e69030807301f47e08e5b006f40ac03e8fc101d23d6c0108037096240cc81892790342462c74b91e301fd00de010807f006e3c3c7ad8117009640b481583ad0862019c03e8fc1012600e4359872f0d2a1c5420284c70b16011481984c91f4a02040d081b71d2e00fc05180ef014e19cc810829d04620a2c8e5901e810301f47e081e90dee067a022d02b009640b41d684311eb601fc04083e300721acc39784050ab2162c38a84c70d721c4c34a807d1f8203a40f78045001e407c04480b10176409c0628fa51542067a062c38b0b76012c81684cb250e18ec198924c8177113c33292328113068405d80891f4902ee0d0807d1f8200dc7878097036e369474b9021007e03bc051408982161ff2022d02b009640b41d684311eb601fc04083e300721acc39784050ab2162c38a86b90e261aac01080371e1e045c0338093021603a481a93db0b8a15e42de85c3238a3fc40228673046208dc0448fa503ba132c05d80b103424afa05dc79d0e1201f47e080e901760db46c882e90676110414d837f0f9232ba05dc38b06ea409a058c07d1f8207bc07480ba8113019c025902d012600dc7878117075a0114339807d1f8207bc0748353204e078c04480b1017708ac2a09030816300dc78780450d561a5403e8fc1021606840db81471d2e0944053408987160dd201cc04b205a40ac7ad807f075a10c401080371e1e045c0338093021603a4062811d1a1240cc7d29027238a3fc40228039080a1cc433a82350df500e607480971ad2012c01c4081806e3c3c08b804b205a0eb4218810b01d21c74390872f22561014062811d1a1240cc7d29027012e35a401cc35327b5008604480371e1e37fc01c807f1eb6045c025902d20560eb4218806700fa3f04049810b1b9240c40109035010240cc0f280c50cee1acc35d82310e5e1c9420283e30b164f6c2e291b901ea03ac8108e97055e472a044c07f1eb6012c816902b086201f47e084b1206640c40f785411b920f8488b911d0e7617ac2638657004202ec38a903502921cca040c07d1f8203a4058407f809640b4044902f00fe40a420c8e9727be01f40408fc080ff3d6c044902f205603b403f8e968163150c6f1407f80fa3f04058903101d600dc7878117009640b4218807d1f82024c08580e90a9611a46f1807f2066079405d91b881db0224817807d1f8219740e290310a9617b2044c04b205a1054044902881634a0c6ff408988a205b403ec07d01123a5c058806114d502c6076807d205e14bc07d804b205a10cc0ed8093006e3c3c08580b1035a46b2058c12b205203dc944903505a202c481040f780fa03da058c07d01123a5c095902900ae0b5c058412b80fa022474b8305205d046605e925e80fb0b2c038807d1e024f7a05dc6090bfa080a03ec0ed03b600dc787810b0256068c7ad811924621ad489586d50d1e075416480bb041e0e2c8c68dff031a01f20eac0ed03463d6c08c80371e1e045c025902d0866076c049810b23720ed4079902125aa37fa08cc4b10231068e095804b205a03b421981db012600dc787810b231a37fc030803901e6068c7d281f103aa3f6c676852d0d1608462c3846883ab025c07482c91b5e110c81a82dd05ae1bec81341a39bfe03cc01b8f0f00c204ac025902d01da10cc0ed80930216132424b86ef0d921b0c06486d10592083c1c5818d85ee48ac810412b806e3c3c0d081ab0cba3a5a076c0ed2061046695e902a81db40cc95080ed01ef02241548dc881db40cc07492e881634dec80f4089806e3c3c0d580fe8097449c0588e9701123f0401b8f0f035603fc0259030816304640448fc1206203a421e804b077e4434a0e818d252d02268188089205e03b4814822f055200dc0768f0f01ee3e940d380ff23c602c207bc08d206200dc787810b02563d6c08b80f72066079408c8dbd0592449c8158e7f096246e407580ef1bfe4974810411981da40a481783ed023103b601b8f0f03463a5c89380ed01fe06ac0b6cfc125063722095c12b02d903b6818912701d9068e02b80e9015e4e441dc806f07ad06364898ecc8233449c81540ff81fe10eca0880ffa05e00dc787803f021603a481483f3048a37fc34b86ad01fe47140a3832d1fe103fe01b8f0f022e046448b40ed887a012c2858fc0816337fc81483f3205e40c4044c43d0a1501fe07492971bc64ab2025d02b087a03a403f80ed1bfe4bbc236846b2066022474b804b0162036c28140ed806e3c3c03880f301da1a3c36b80ff034206ac74b865d27bd03fe21e80e908d6042c296853f0422076c81940ed806e3c3c038843d01d201f49ef80ff08d901fe0fe80371e1e3e9408c81a303aa01fc10a86d30d8a063407693de842b07f403f8dff01e600dc7878fa503aa068c21e810b01d20844296846a80ff3e9421e803701d211ac2a2807f1d2e012c0e580ae81db131c88140a581f24962044c52d0112118c7e04089811a10dc03380371e1e042c07481db01da06ac8d6821105921b5472486b503e23d6c25892a680ff00dc787852d021640c42a58fc124fe167a01bd031011200dc1db9028806f) (ReplayFast.packedGroup 6 0x3eec78a8f82807f00fc71f806b21ad00fe4df89b1007e25641e88e3b20ee0a04860856f2025032e2c3824481330fdc1f089b4812f0f84540407d92820da44c2406b80d601ec60f406b80f62cd201fd05713c900b6148803f0071009e010805d00a216d48c5858723c6497492d913723ca5044042855127e2417c068801b00ea13d4163829b00f90086010853927790086013851b00a230f42da816b0b0e009c28d8051187a4a8401084fd045e0a4403583e121c5009e0138ff5005a48fc3e485b5013208bc2c380151f85009e01680270b6a146427187e30c16369c3328a2d0b6a014402e80210b0e182c33284fd04160d1414880cb0caa14e44e6402d8b0e00b404b8bfc819733e46718cd705b632ea04ccff5247e182a016c0210b6a0264065802d03f648fc30583950caa14e4857402d8b0e014404c85b5002a01741d18655061a1d7c0fa819f03d600b48e540cb81323fd40288c3c813316d401382250131025e01393bd01aa032c112809681ab014410540cb80a208ac0fc8c3d1fe9026632a809780ba01442da853b074602ec305402781b203540658099012e01442958027275a283482e40278b0e005c0148027062e09740c54027a76e036406d802b07ca005c04c85b50caa44247c08539046900862c380fb01ae00a406c80d50a5609cc01585bb07ca032c00b9113004e026404b805103da48241bf834504162284010891b04ca211a0c5c0d7005209cc01580d907ca032c00b911300ea246c475847b108d03ee128820f045e062c2c385b5046e0a440288b872542095428c851b09c603ec2bd8f07007103ee2dd85b50522017402885eb0a5a42647ea9097085240fc8cf809301f6393475d84171a46231c53385c503fe19f212ad2a104a2083c11785870522014427e806b07c24ef429c909a84a3062c2c3834c846f083c29d92b08317161c2da91090315080e4b683671309062e95080510b76083c1128311061a062c0fa8202831716d432a84f506220c34028823703d61d7c0c58db8846f16d418a8311061a014432a839509ea14e4320858d053634548898f730032188c3084235a4ce3742117c05104560c44105422b80ea463c87592670c1215bc9de8539018d089628c851b1a49083e2dd81f98b6a05ae3f1860a80d701ac6b3405d82d6161c1a6805c83d70d5c1ad832927950176028858700ba15bc93493bd09ee13bc27a85490a8e04042da853d146a182c0b5810d1cb208940a9840f03d6395c65e820b136105ae9de85490b6a151c29e8a350c16017427a856900a2086c3e4830d073208ac9e5875e80bb161c02e41138ab234642bf406b8ab201ac6b78d070b864fba035c6330c7235ba02ec06b241a0174035816b140e04340898ce5044a07bc33685b50caa24042a389a682d701ac107811305ca15d48ad4113822608842da86551202151c03a81510eda3caa089c06b073201742da8ecd0622088408680510ae2186c2af85ff1202441c33784110ce201d40a9876d1c5626ec695406b8b6a0174305820f277901762da910a80af154c5f1855080a315740fc805100ba161c035804f00aa1c6c1f5943700ae05ac2fe8113057208bc11a416b83f201ac2ae801d0e361f9c594840a80af16d488585b50aba07e40288587009e01ac38d83eb286e182c4c4823680a309440fc8587003601ac2ae871b07d616d403a857102d6014402b83d504aa409400a84c10b0509562ae85b50ae22ca485b425183f201ac2ae85b504b61c442b841f9a26e161c0fc824597c64ef211bc56f046b0d3428741f980d616d40fc93bd0a9214f451a860a83f34ef403585b509de08d40fc87e7163615742c3806b0e360fac94641f989de13dc2c3806b0aba1c6c1f594370b6a17442fe909f146a15bc29b877d217e14ac0fc8075058e09e46b48db2846b161c035823186920e92035c9090aba16d411883110762161c2ff806b046a4b9c00c86551652123404d837f069e325211ac90906220ec42ae85b5046a240418542358bfe4b9c291920e846324242ae85ff112e0a5c594855d0b6a102ca0283b10a4615c2117c37d074508ae00c802f1a6a0c2a10ac2970e35083e2a3853d1469080e0fd875e83e30a441f08b1883db30441af41e5988a0d720eec90522e21d020eacc6b190a320c6a48c7c838b115c750414d829a507a0d7c12f1ce106b609e813b17b1068e5ed8be90a122f720c9c1cd075e04660828118831b07ec203416da316377a0a4d2730309051e1a480fe82670dfc099410b8216306c605864b0f521d1490a8c2882570f4422b8ba51a51045e0cc81931d0901962ae806504b2096ca1d84090065042e0858c3f1816045c095864b0f621dc487284fd0f521ce42398457146606bc21083fd0d9a3bfc14a929e8257274c08bc425022d047627c92cb264a16c450a411789f2042c9928a14821701d427a929281ff099401c40f7a2da1e5207ac2ff128d03be6578ca70b7a32aa022c045248503ae78f8b950b723204582900d136e01ec479827501d603b68f2837881d733fc07585871a8211a422c8e0481d73c7c5ca8d4319fe320460a80eb1a8a18c432387af06d21a0453680251a7e005449a8d4081d7305478f8b9501d6009446b40eb9a86082c69f8c151e3e2e54075861f108234f4144883f1a823e2446b40eb9a86082c074c349082503160f693ea8163)) (q (ReplayFast.packedGroup 6 0x33411bc33300710896120820f98760894620820f008e37545628bdf04ca00e432785eb180a11a422c9048844b08943d7917e844b3014107804704561a0411293ce841f08dc60280eb041e1ddc1e887452282308a11bcc05045616e4a2d8c2f07fe08da107c20f17bd08de5ef8c3b20362b12107c20f158908be61d8bf3046e310c1178c411b6a1e9c87c8bdf1e7616ec1158727041508de11b822f845e09062c38c3e846f08bc61f8c410416092c11b422f84562fcc6028459045e0094150422f8456011c2ac85bd1d4a0ffc61785331b8d08ae115855d045e2b1211dc9c11ed508be61d822b045e310411d80830482193c5ef8dd500ae5044132807b1c0d09061158dd50072091461d423b845616c4120825524ce08ec740822b231e38e461d8bdf04ca15bc5fb4255969608ec61f82fb18762f7c02b91e504ca01ec6fe42519b7637ca122c26517bd08ee1178587188108be11788be846f2f7c562834501fd08be1178c3f046b16bc03a422f80ea093c61d862d0c8e1ebc3768b4b17be2da4562422b829622fa112c5bb0e4d083e63a8c3a83ff50e462681991fba16841ad41f980ca17e20f6c95f129101169218045114d07ae788939883533ca43278f428317193c707416b84ca052601c81478db21f72094d34b1c25028e46084bb1d7902269d78517014636fc0948089028e18fc44890e702d617ec3008467168a07cc0a4416b828e028c28b8dbf09de04a49978e6c828f02240518dbf0bfa1622044c517049a19b4613861d269a0d4c27784e5014636fc094808915c24b9c0d484c08253145c277843d08861f52044c16b0112120c0a940898112168c67d81290c7e189a094c4ef0316022428b84e50b3a05ac05185a30252051c255814e8317145c0448c270cda18749a6835325cd02260b584ef0a2e04a40518dbf0316309c22180891799062e6df851709de1874272828d1ffd022605185170cd6022461381f314be178a0b5c6630332028c6df8c270886022428b84ef09d20524348859d233d05265948bcc81474ebc28b84ef02d6052410f81b5269a13a430e808904da028a0a4c4ef0a2e07ac30e84e5269a062c2a68dbd070a19b40a486150e7d062e277851703d61874272912702d6062c09491d9081a152c1a38a690a1d07ae0b5876702a5062e619815282d70084206851709de05ac27484e50c3a19ac0448c2706a6066494f8e590bc505ae28b816b0cda309c30e934d03160e146de41a5836e0fe20c5c51702d619b42068c270c3a4d341a992e7034a062c0d4d0dd159106960cc8e588317145c0b5824d09de3d4a0b5c02109de11240b5932882f30dc4511416b89de4c9428b90e70bba10341058bfc828f1304570412b94ee314a089c5db194103ee5c78b7881eb0da44a040db86ce25b206bc0cb127103561b3805681970da402b409d86fe052c79f93a480af015c4c1897f0b0e261403a86b10139015e02b898512ea251c4bf80cb04ca25c2065c0730196458c2dd8bf908b225fc4a3863f0bd60354261897112ba0bec2fa87930ee608ec4bc40d580e60d0c7638038819725fc4a3807306fe25c41a18ec701fd02764a3814712e1015e4ba805712ee25e487b87a90e8a4852039c0d5130601cc04e80571309027604e80d50196260a04ec98712f201cc06a8983013a25f448e897e819711644ba4073930e032c4bf897501aa260c22c89870c6601cc0d48fc7083a24bc1b684fd12e647c4457872c81ab161c06a8987002a036c49840d592ea03544c385b52596035c2c3898481af18ac8f989310726439428080d681b72614010897712fa45d44ba87a90f621ce43b8812a81af1abc4bd40d5804225f2065c0cb12ee25e44be84b50f62161c8ba89848197195c9be897d1306117c298897e813b12ec4bf89790c6a13d42f58fc709fa34342c88483084501ce22c863312de3f1c3c887990e721dc42dc80731d9a3432039c5b912fa14044bd853328b624c4095897680d71a1c63a405780ae25d44bc864308b243dc3d786810bee0bcc07a8973015a25e487b87b10ee224bc7ae8dec80bb1c9c023405792ea01743d7868100ae4f3a02ed0f712f1015e4ba84590bee03d44b98057008e16f44bf405783421f841c5809f12fa0146537864a807f396c9a183a2804f44641268da9175d00862da8ecd00ba01442e58027007e339401087d310da027402387d310da0da49838a85153a2a54538836d148e11e487d85731dcd008601f8ce50042015c1b583690c961ebc3bd807300d62cfa039c051007e161c105805d19ed01ae7e5838313d5008601f802100ba0144105881306fe17fc3364057807e009c2e58ce513e201ac5328a4507a218c48c1805680d700fc03a8ce50b96009c2b789f100a2082c6d586b10ab201ac4f68a2b144a28841ff83d104ca40f2035c02707c200fc672862d0c8a29e43d487450f4e11e4901867907a228ea02bd203150500fe2c38291004e0f8401f8a7f09ee0aca01fc5870522009c1f08369185500f631985c30225009e02e8021004e00f4304858700ad00f69b585b51e02182a013c5cb0b0e009c010805d00a214b406585530a9e41842fe860909ee00fc03a856f1e1201ac71f90d720e6024c40e806121863b3c8708feb21c600f420c81db17660b447ed91a505f2356a035ce3f21ae20740398def21863b3c87081a502f2) (q (ReplayFast.packedGroup 6 0x117c234852121d905de1648347028e0f2c0ea80792232161c2b782e702ee0cde89f846902e232f44d58f4282ef0cdc29081e702ed0cde299815085cf2c8c08e845f16610b260ea807922320b24992417782ee402413e8e22859313c4251852103ce3cb20eac6510c3a07549dc815883ab073c0948079066e0da453283d11e56054484841298592075460b84f50ca218742678be1184a2b1c778812900ad0b266129119189608942828c070b0e311c22b84b7253a2e720eacc250ca2187403c911918962f840ea8a2f17c2123c02b815302ca200c77284fd0a0a14249a38255216230c20eac47700f2073c112850526161d0c3a7914b00ad01e603c81d507ee0de403c81d5182e446462582e7039e08941648c0686f3075403c83791a0205044d6437983aa01e41fb81cf05ce44642c3838313c6277c4ea88db06f10e0e0a08d4b1a8e03ac22e83798a0a429c42290ac86eb26e44f182c913a907562c381d486bf015c1b4893a83ab01e488c81370ca21874267933d094e194c254906f0c36075462582251862301c6238ba9008e144c4458fca83ab04dc328861d095201e488c84cf267a079c253865320de0b9c0ea861b06be04ec4e789e313be27544d68ba913ba0dac289888b12d10d7e5468a6515062a5c49d845d08fa2e62173c0790ca204dc30e8c2505ce34c4837835d86d229ea173c079184a09060a089c680f3161c09b86510c3a075403c824105ce12a487784cf08d234541a3d2d525060e92173c16b1601090617381d50ca204dc30e8347099e051c01c826506ba161c08e82a704810d760ea81470072099488c8e9505cd0d1e173807903aa051c01c8265064f0da455f42e7828e0c9c173807903aa194409b861d223200e413289f5099e4cf49bc852119ce42b2173c07903aa194409b861d039e41bc0758505028e00e4132894d17aa0b9a193c07903aa194409b861d22320c9c837816b16190c9e0ea911902d6281203cc34700f244640ea816b159d01e60ea8079064e0d1c1ae805702ca03fc9bb8f6e86bb073c4f6813d00a10d1e0ea814102d60142193c079039e0c9c0a1814112710c9e03c81cf14520c0e09e805680f3161c0ea832700f22b041328c29044a123c328861d22320c0c29884fd133e0d1c5a3836b122228a21a3c46911e609d482440798282050c19381d500f227dc1328587007229f49a28fde80f3075488c8079078e2722193c1d5064e05041f0805104ca00e484d934506664a8487e432783aa0894282805702ca0b9e73390ac80f30144132807900720db40f2c279064e09d20eac1d505ce07940a18141126507960ea81e50e560b9a0eac1e50b0e0d740e7834703aa03aa1a3c1cf0b0e0d7c173835d0282263c1a3899286bf07941738c83028226520f2c2e7026e194430e906f07f6194430e8137267a133c83782e70b0e0d7431481e514920cf41538c6c867b170422e8ae922910b9e2c3835d0ca204dc314861d22322f845f285c105ce133c99e822517ae212c99f42e7867a0b9a1aed11917d2293488c8651026e2fa430e906f1bca321a1a3c141054e265a173d11914422fa45f081cf0b0e2f942e082e6867b06b4065433b901220c219ccd7919b10cc62a39324865b1f2c07d84cb17810c7628d8e9320710c5e1728eea862706d40a9430b91fe387a182c26518e10bde7e78f6502ea3c820d4ce47010a06a217ac36704a907961208a42823f15745a78e110bce047a0dbc19903c906960d281b71cb10bc623c8b5907a213f424985f30ccd0b7644f813d028227b216dccb900a10b5e02d814f0ace049a150c18f0295014602b805106d20d9c49686c71289014602882a1097d02ce2d880b280a3014416b858702390b5e2f589531d6e253c0288955123a256c631846907c2436a153c45f1239014602882a180ae0d9c1b4894500de24b2028c95312960a8408e89590fb6015c1b4836100a10a864ac894b129a16d402b895506d218b449686490f521d14a1c91c312a104765658ee9078a0b5c08e8acb10860dfc15382a11e660d9c5a68ab500b20252150c2a7159613e415042a785b60b5c421863f023a0a9c0a58c0f0c460ca403785b926ae324c2b842db96720b5c08e8acb06ce0d8455a8aed00ea0dfc3f69325061e037c0de835a85af2b2c8668b3b15962b7c1928637004a2ccc2dc82a715fa2c9429992cb165a2c7458485590a0211e41ff92c2823b0a9c16b811d1de90b5e56f8b0905ae2ce458b86310c921ea43a2921515f90b5e5848b17054e2c9416b8b3b05922bf216bcb1716120a9c565863f15be255c62c84bf258907e6a1b81f8834b07a40d240a583b20292165c60711550b261e88b82825b04b40b842b98c5e1ba2159c10b18a50876110821c855312ec2a7855525424e5c71f8feb06723ee2153cacb06ce0da455a86c714010a8699090cc852f185c825428b888a4b2a0f0c479277e0782139d25d2022496a136c4db193d0806100858704aa0da45488f89078d09762b792ed0dc109061b482548403190c1888255069203341b683330482092c992825d164632e4936856f098a127c344820084bb097481d895284bb18b412e8ad90c8a1e9c3838b11067909763218cb904ca15bc03d926d098a127c3448dc10276290a12ac22b045e083c61f8225158a2f7c1a48c3b04ca0902125d1e5062509161998e068483) (ReplayFast.packedGroup 6 0x54ca0f87430e0e0da44f78165064a459c772836d035900fe0b88e5b007e39aa079ce6b0032033c05740a1864e27d2034c29306ad00ee0288079007613e47fb834b25964ef42d8811d00d2059456d8add07c237dc56c8221055101a66ed8b491f060fbc2b58f7c8077014403c81c100762ae45638abf02ca0f445a483e121863e0c89f8170807701140348137014203cc01d8b0315a60c9403c805101ee0db41bf867f161903de1d181ad24ba1afa079c045007601445ea838b072e0e6c72d81510ff502860ff8397288101a601d8b0700f201445ea80688077070403c80a100a20e2c0a0803b064a2b6c034807900a207041c580a100760c940a081290d8e14cc0128b1115ae12cc56e40a18c7218f456d403b8282507c3a68705065e0d9c3a584770342186411c8587023a00ec0b280f7264a2a9201dc3670282507c3a68705065e1b043a4873d029a05fc0c080f30076095c36e86db0dae1a5c10980a1251507060288079157a2b4457d8af30282052207bc4f309f213dc56b8ad315b213fc07b915e835b4d1c096835882a30a740d08f771eca0b3c0a88f5924d2376c0d688591ce106b615e83bc82a30b3c0d08051239239c48c581c1077a0ad46ed878b1071027669c827680f301e45608051013a2c0456a8af5035a2c540a88367004a2ab20d6cb130c760c942ac814107a207841b48b0f13ee0d9c2998aac813b01e40e781ad09f220cc96593250b62027441b814a839f06b427c8079158215d41b38aac835b01e40a88ac0832f403c1cd8a1a807f05c40cb803e834750ac0d68a3d028228820cbc019285d03b61b48e4081af38ac73a407980f203b406b412586d224e2076c0ed00f201ec092819704ca068ca08925b0092478c06882771bf5068e12281e51c0d065e5ed813b147d04960768079008a065c371828d07d205a413a81a304ca04945ed41a39a9e193416b4197a4ba496c04291e5256e0344083827705ee3c5c13d8f0c81db30941ae807980f203b461289c700f60d9c5d1824b08c234144e38c251a6205041e88dcd20da38da0c6c367174503b607680ef89ee088436f860f0ba61954734819307460dfc0c640ed80f211a46128d61138e341403d845906ce391c5d185b901d901e6022858700f2193429985b901de4b2c076919f00f623cc13a819681df01e42c385b9259603b48cf88f308d209d47238e0704ca0714644407980f213dc1108ef10caa39a40d180df8ada286a03cc58700f2037c03d846906ce2d744de826501dd068e1998fe6832f11a40cb8265132e26344c5899113262d6c1788998832f354c8778d9281df4124723833304e5037e1b3896480f301e4043c279049211c203cc58717b609946148c0108b201e4329856b0696353c7808d9280f3467c2349048808b161c043804501be446403c8bdb17d2170455c82a7041e03bc7378bbf0f821f0c02387530d02514c5478bd913022cfa077c04517b644645f480df054e083c1f08ab9034613bc1e080571de242ea03cc04500ae4464328861f00f2037c0228087029230b40778ac08293059403440ef96ee03fc1b6858e810f011406f808717c901a61f08b491f064d2c79e40458b0e03bc02280df00f2194430f861d223204740a48265195e3234795819702a6073c64e8505215a01a4892419782b2234c0cb415186d227da094c367154904961b48a3e81df161c02280df00f20494646856b21de0d1c07781cf1202054ca1a40efa1de03ba092c04501be021e0b5811c808b021c02290ef1f7e037a043c0452822021c8778d150bd6037c1b481470072099423481cf13ed021e03c80df008a43bc04381cf0a5a0da40948a3f0b7224041f081511e79021e04380450bd6037c03c856b28220da432a812509f244fc6498336824b28fc1538a4281df11a468a4087808a037c88c90ef010e03bc7df8d5c81df17ac043845f08d2429a043c079039e021c79593b302a647641474087839e011487780870bd601e4328861d22323cac02d934b029e049484d89cb01723dbc7da822302ca34542a19415216242b485184c91aad021e2f580df223203bc6484045808a44640438c910bd6037c077c3e121364dac6f080ef215d021e02280df03aa021c153812883ab037c2e080450ca218a430e911903aa31f40ac84a511a613e4644833d18d907562f58c6d08b20f4484a908f0bce21ca094c3671916073c5b040878ca2011430d808701be0a9c2f586510c3e44641b4812906da0dec0ee8d951936073c5234129873e0ab41ab404581be17ac0b58044822f0fa41f580311ff9011606f80790ca2186c88c82e7022e499c08480870106444c9598045009a3cba08bd11901be0b9c08b92690749045e0418045018242ba06fc6510c3604a40ea811701be0b9c164810702120e92173d1fd1e023712164d1c506ce021c5db40dfa23201e40ea81170b0e0b2406f8d610a0a3cac8568b81254248bc8fe40dfa23201e409481d5022e161c16486510c52186c30f845f05ce037c2888d5f1bc2020c8fe918b24ce0d9c43a8ba281bf0db41ab839f07420b7c086831b01be021a173c45f223201e40ea81170b0e0b2425b8b7106da16ec853884521f90b266c68d9d08be429c7958f01276647f20bbc4f306b9045e2c3817703aa04a4378817703aa04a4328861d22320da41b38a1717862e8c5e381170a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x205204ac26500ab0b74028400f80aa247c0a6882309e6242c007814b012a15d4491409592560524464405590fe0534411808b091206641b3885d052a025499b86cb00aa05820a8c36710b90526049808d01224c3c980400f82920dfc240814d104606648be8663122237e41ad8669001e08742d29192829b0da443f41498292015c3729439101618fc89e945b10c213f4435880310dd05262ca943906d2516c40688150fb218fc89e84fd22a6205a09fc369103504b60968b42827702c465a8139977243cc0c383fd1e3504b60588c0282530dec79a40f786ca202a079cd8904ca3272078c5b7062238bca2340df908e03fc450402d868a00b206bcbc91e6e3bbc30140c58b521eb42d640a395de280c1048b2680f31db477c4077841a3d9a038d065210a0e3c7ea404598ba052a021c39f018a0e9201dc1ef0d31004e022808500f20114051804923c65044763803b00e24adc8c5801300ee04a40018ee51e863c5c79c8f3d04be02340b1816502be03c420d804308560ea4639826104c646ba03bc045014601dc06b81670c7e462ca0c81c903ea394206bd169014701e403b8071008a004c95b9137010a496c8f2925d02ce012400d8b8105ee03cc13a80df04f62a4c8234071808a01dc1c59411226e47948f18049003609d46fd80710b0e26aa038c16723c649748c5807103523b6480c907d1fda06ac8f04045807601dc0098079008a161c326846901ae03dc07580a31356264c09d89d4814705043718f3320a2028a07bc04500f2004c03b803b0b0e193406b846901ee04e409f83691c262a049a3812d1cb6283c23785f1258d04fe23489ab0276277a09cc0f7008a01e400980770076161c3268469027226ac09d89b9135a0dd43b59214827709941f09049022e436a09cc469172503de00980770b0e11a407b8ca31726265207bc07708d200ec03c813901ee321463b81c516ad04e64d583e1027103de5c9801281af11a402b825501ae04ec07b8bd717ca117c5ab413b9726311a07bc09700ad035e02b8bd9182e2ffc60d816504ca11747c59303209100ee01d80f701ae01dc041820681ef215401d40d7807615b4965403b8076479401d856f1caa03da01dc03b027612b4254865301ad04ee042828d007603de03b80a387d2161c119403b82761b64a0880f701461eec01d84a328f100ee03b803a8277021ca088a1b002503de051916881bf38347ac84b1202d028e051865300ee13c41e491070a42204c03b80a309e2449402283c90a420e548b192b30bfe3c2c1e740d78c4215c2051c0770146035c31284832272148206bc045014601dc00984a51cfa129c0a780d70f7e4c8469a80df08aa375450d40dfa64213ac1ca865510ae167477b91631df9035e25384a500ee449416b40a38fca39f47c284a680ef01dc27a80ef01ee028c06f80d70fca0d0425340df808a01dc27a80130a9a3a2c2a78655073613d422a802108da039413b80de81ef011403b84f508aa004c07b83970736195406f824906b103de03b84f5264a01dc27a85550ba6008423680d108aa03bc734801304ee286c69a92290ade239a06bc07709ea2234010939680ef03bc03b81731cb64e3c06780e30aa60084236407782a6004c03c80770092449c1f5811721de0fa478080d3003a02bc07b813b00ae364c132942701ad04ee0a986e31c26068a07bc15307ee1b8c1af407782a6004c03c80f707ee0d7c3718ee523163bc48f2925d02ca194c7868be1058e01da07bc04502a6004c03c80f708a2478c09f813b02920f841e5920102720fd413a8265126e3c4c7018e990ade077c0d5839b1f8904ee07b91e302a6403c885856d008a054c07b91e30276004a0a4d1e308a2004c03c83e1027209940438d4e827f01148f1845102a6004c03c8f09020a1974057801b04ea065c1f08d4f04ca04e64c58b85131903de00980f72316031c8c5920125da09d4081856f143503de0228153002601e409c913f2822480413a813f07c2354c2b784651c820e6c734893f01ee154a09fc0452822004c2b781968277021c0cb4139818e3bc40b3925b24ba13bc2a983a306fe42fa094c1a307ee09940b28f5e81ef07d49e540f39e923e440ba8fee8143396c9c7854e80ef094c4b18f21050209ec6e6870f1e2d00fe13c86d9058100ee0098079008a286c1cd8ba11386079c80783e100f6056c5a48e3e802700ec07b80f3026e004c0288079007e04e41b48165158609541028b790bc205fa01fc0a11eba03da01dc013007600fc050933d01ee0a74009803b008a014403c838b027e05940948ee5072e0e6c09d8f771eca20944138ac3059e059c6ed80770292069c0c48e712332138421388e7238e1e7a0a4c1651e9e1f2c0f4822513ce133a09fc01302730da455c41299dca04ec7aa900f040a06ac8c581af044903de01d89ea802700ec028807913de004c09b814913f903ce01d80a109e2165c46993210339004e022803b13da27bc192807900a2028499e89f901e604fc09c801313f604bc27a84cf11ce18942439059201e0e5c10d847e8027059431e8807100a2de419680fb0eae0ecc3429167067e0b6411f8013234209ac2bb8a8081e74cf44fc805113de0594772938f025e3d2427f89fa8143014401d82dd02a601e40508ab913da0594772817102e6396c07940a180f200ec050805105ba) (ReplayFast.packedGroup 6 0x1ea43ad802101360804046808f012621c4269847d10dd023639c8093011a0da49918810813703ec2ae80010c86032c2da8655011e02340488c4f02260ec404d80c509ba39da04dc1130002190c0658c4f0b6a19542d28279224e047c1a984dd0135047e047808d1cf637d474141138002190c0658c4f0aba16d42d3929f121a0d4c2ff87ec81f703ec0008643019616d40108113023e01d489d8d2f262a0e8c07282eb238e182a08fc5b50126023404890d51d4d044e1d88ee081f7000432180cb0b6a1954010837f031e4174000807510be0b3469a88ed06aa090c52a84d914b1032e01082a10029030643e870b0b72024c04683691042467c4629323120d02fe6978129262902de04780930195000e3d4800f016e03ec00181330eb61ce4049808d018223d404480be8183023c04984d308fa238a001c7a90e72000c99688668007000c05b829d0f5203ec379873901260234060919f004a02fe05f8902818316ec3d7868106d217bc22c881080bb030414a811e8007000c05b829d0f5203ec379811300b9000e3d480fb0f5e1dec2ab855d113213540018c551079044e089919f027d044e3d48739012602340899301029104fe1b4813e8293225c461413f8e4e207a089c727120502de3d480b701f71dfc37340b7816e1bcc07d8851109a024c04787a90eb64bdc4278739262e240442940fb8f521ce442693171d9a214a05bc3670f52209c37c8001016e093c03a40cb90d64bdc43840bfa602230a05bc08d01220aaa007c8650f1a0004105802506d2203a005c0750001002627f90f308fa0dca000c001001e0024407836910c90026000836101ed0006000887f001e00041b088b68003003c065800100120d8c3c68848801300043c68864800717042de89208003002405f8001004a44ca000c0bf016e0024000808d0122044c07d800b027e3aac001840f21a621d2001c001011a000c048843d28123aa40e88e890a5e13e407587f90282089209fc353052a0724a04840e81f7000400480bf0226443404680b70006009482a840f027e11240cb814909aa09e407d89c3138a05044254149811a02447568eab0cb23a8a089c08f011a02445c3815d052a39da05fc001011a02dc004809301223a9c486835303223b1472180bf2812074474781970226220476a41138126023432c8ed708863b4c297838d115902fe000808d012624340488ea706a63b140c882950012022c29380bf1daa15d4271819703723ad4747838f1152140445640bf811a024c0488ea70bca149c76b8ed50cb205fa05bc0b7000224340de814c816f002400080b7017e44a401284110226073427c8f32822700240de857502e206040af40bf804a103a05bc08f011a024419194091cee0a542074009800213cc0cc80b1039a5024037808b1fba066448685951e66481c2798199039a3f7426884e726ae1894163880906b100060a48151015202ac14e80b70012000405f808b011e024c048811302c644cc7d482b505620abc1de8fa31f5e3e7413c8fa704f6095c36d86ff07220c020b1c0a9015613cc0cd94390f8e0ad428e835b070a36ba089d337052a0ca41ad8387022505262c3814902c605fe487819d1195058e0a8814902c602a4055817f115a0d84112417f8116023c048817f266e16cc78d82950c460ca437e85ab1f560d6c6328d691f2e14bc7d6417f8126062445e86131185058e0478093120e22d449488f7123214043b087c50fe222720a4c15102c6052445a88c51252115c0bf836f113905fe279817f015202ac047809301223ef47d58fb705d21f1c22381fb0b910526055814882ff1bf443487bc829302c43e384fd02fe228c4598149117105fe0bf80930122069c46188890c6e0dbc6d641a7a62e052439b8dcb1131058e0498091115a241c48780b102c6240a0cec08f0126023449488fd11de4c0498f9204830306040cbc17f117106060c4818111690626049808d2602052439b87590f09060604788f7113a197c472417f86c2220a0b8c093012222b44818907121e058e99a87830f862d94449415f8126231446588c30c26066445e4151837e05362ca8654827f4f145648485082103ee74f8edb0af63b42007c00f0196003c07d813f0dca015c4058655027a13bc48a8870827f1654766813f0fb23f843fa413f828224541b4881881f7003c07d801309763f8c43540fb81f6053441140fb90fe003c27b932502a1032e2ca919e801f003c06580fb1002032c00780fb11f221fc2ca813f11aa057c10292cb1045057e00780cb01f623e4049826911d104fe0a0891481f704fc2ca815f02c603ec3f792cb06d21f6207dc15f02c616541b480fb119e4b2c40b40fb8026024c07d84bf259620320b1c08f10de11f427f92050eba1d4c8bc84d482bf057c4338093011e479a0afc093011e4bdc3ae87471bd2457c1e887ea827f236443887f5027e23441b488190b2a4b2a09fc093011a0504a0f87490e9a1cf4360888f02ca454c0bf8b971179032e007890b11e22374047813f112618fc89e84fd019504fe487889311ba023c28480cba1961fe2007c00f027e032c2ca94390fb104fe047808d02be1654a1c813f02c6081409e81b30d9e1d1c995836907a2219a0b1c093011a202c408814108ae0f4424c921d083d04fe09f822482bf057c2ca945a82bf21ac2ca83692872)) (q (ReplayFast.packedGroup 6 0x9946348209149500b62dc8021015600b44d180a881574d1413b86d919f902a601680750b0e008401c826d015602a435481448153008403a8587005a00e413680a9015700e414882650d1631e422b830a815301d42c380bb1c0100b62c380bb00ea3f0c016918b0b0e01d4148856104ea02ec776855f068a037c30d86230106488c00a80a9277a02ac51c81bf038e00cc09a8da70cce43ac09f402d8b72158404182c70c123bb42af827500ea161c05d8ee1005902ee05d8115078e16e432a80cd0f92161c010831109f603ac0878cf681d70d243d140cd8b0e0d242dc8311022a03ac07885fd078e0334a238353069e3c6c1bb8e0b089a0974287926923161b82078c2eb1b8617a2075c1150b0e0f1c07540bb8a6616e432a8115062202ec9da8a0d01e207e47ba40bb8a6616e40af814d288e057405d86e10c4213842b8415d82be4e6c12d8259091602ee08a815d06a616e418880bb09da370c2d29232817707e405d415f8b0e33dc01087c9008216e42998dce82bb03340a6c587069104562c3837f168103c6188905b0e0103ae1a480f081930084781408f811e33441b08c24811f3094064808f031a30948fb835c811f032461280eb011e2e8c99084f906b903ae612818d0192309499081772642009427d40c9822a3c0c6ac8d5f01d603246b285b9029a516c6a885871a0a2ea46b0414d9a6235646af8c25264a34141b48a7b09e6487c6a84115984a0d9c5d185b906d2467c53d40eb81d630941b38ba30b720da49658a7a81d730941488d31057201d412782410e050326612858706ce15945d140279986316c013826515c5009e6588cc3029a331c0138ccb12de1e4c3b98c5b0c76170408a8cbe804f05346638cb108b205246648cc318b62fb45718ec704ca0d9c07f8b6d0c9e032407581eb272e32fc63183e1004e146455184650ade353a013c24d004e0c2483a40eb829233246618cbf18c62cda064c14d198e330c5f68c5b15c60d9c5b680eb00d6032466241518c4a23820a4c149041505362c38c5b15c6330c66483450416375407f4149a36a032601288b081170d1404540a583b20b3c05286d7019105165858b1915fe3dec0f88b848183082c016404b8096002c060413f852204fc8019097214a38740f8857b050200e436c9066827f0a446838e2707c2400470d827d050200e436c9064809716d4965804b0b0e15bc03a85de809716d4a2d85b50042002c09f8db90096175c420861f1cc5012e00585b5004204fc6dc837f1c9d002e010818f0016012c75890ce8097002c95483b10d6e15747768215241e1a0c205400b8aba012c77685af0a0e002a025d2a907624144005c04b0042063c005404b8b0e008425e400b8ba2161c1a286b704f200e495491270096002c148404b846a1adc13c92a9224e174432183450072426c857857b009504fe07080e5070217645d54139a3ca50442b84001800220b2064c001019104ce000869e8117022c148403f8d6200fa098c2ed05c20e72035c06b146104a628085091911047e3278412822707cc0fa889081ef193c28740f584ca193c01c40db8976004a065c01313fd030601087a0816f0a4458f834501fe325a03cc37f00f204c2058cb210162361c32588fb193218c405b8c3906ce0d841b48bb5151616e400a919f1b0a34446bb84690e1a29bc23984fd00f607f48f28349172102de05880751b0d02c691a80130c9e35f4590816b193102b60c58e1481372ec415182a51ff1024e1988012812318fc148861f068a12bc07f408d8c7e3b2a040c63f0bbd01f631f834900db1e6c30e83a1073e04340368081061a0b3403e866d09da175c46f407d8a3a3602036c39f00da1e6c1d0821b1ca608840a3810d0c7e187c0468291012201f418d82df06ad024607f8580811b01b41cf879b0742086c7298e5b028e01d4934808d066229cc03e408d821a0c6c8ef918f05ca0f94336911d0a82345203ec22106624c9427a815303463caa036c07d00d9020631f858880db01b41cf84fd0cda0e8408692b280db18fc03e806d010218fc0a3803900da0e840fe807d011a02441328f0480db0e840fe807d011a0a141d081fd028e01f40468091012600e4132806c81270e840fe807d011a0a1412a83a100fa07f404682851561024631f8291012208ac63d8c30812318fc14886f118f61f5a046c147011a2e8c047c3671849023601c808d155a0d9c560408d84ca2d741b38bda8117323c07f8b1880fb18fc066858880ef01dc02b836706d225b4037894080ef080c4df807d00ee276404589e50a662cf44e84077840616e403b80568117015c07a8057004a036a03cc37f13e60a5439f929b01520d6c0fa85da80ef0da48cf8940801f0d340a9822900ee01e2005cbd12135000e00a8a368003000400187a922fe1352001c00f011a002c3ad808f00060e2c000808b045e03dc058886f027221c2045c981011d01960fc83888017003c005800306c21d6c047808b00ca02da047c08f0ec6000a047c001011e3acc3c0408f89aa024c04887cc811b0d84001400f80060d8c1b0884880070004325800f00061ea439c80010c86030404d8311011e0234056808f03f2000403a85b5019606c47848f74819716d432a81f901f6032c48640fb89ae0612065c5b506220b0c000864306a62d02047c001062200843218144811b) (q (ReplayFast.packedGroup 6 0x12fc27c9325217101be07a80e700ca004c058850508ae03ac25f803f06ce2d4401f8065002603ac25f84f90a423fdc2348f8d00de037a07ac03f00ca004c07584bf09f20d9c9928b9e81e3264402880650026193c0b589ce81d700fc27b80eb00ae0d9c992896681d7019401f84f700263fdc25d822102da03c463f8b0301d634b2078c0e707a203c40a0882b0e9a0d9c36080f50d8e00fa07acaaf01be2fd2078c065007e13dc0098ff7097608840b68bdd15863084075c07b02ca193c6e940e780ca004c3278c6f1a1605ac57b40a38146333204bc3611842025c609847700ae2f740b2863d00ca161c61a8c3101020f8405884b9225e1f4204bc06506c2161c61a80e7041e308402b8bdd02ca12ec0978f6f012e30c2073c36117ba0e2c02b8065007e14b407389ff097e01bc83840e781620dbc1b08c2110960a5c73240818c7e2e2c1f080970101037e5af896702ca2e7a032c03f01be039c03280b081cf195c2c48015007d037e7a2803f004a00246c18d7f01be343c2dc919f1aea1174905878f21f23e646aa40df9e8a16e401f8f4d233e35d40048d8301624b2c1bf803b001e0e8c334913d05e616ec27e8b88816f0124a0891e3165d029e007841281470a9c058403f814e0da41b28bf10b0a02ec61a803f186e028c058862b0c8e1ebc34080b7008e1c9c2dd93cf180502de05383690b0a0d945f8803f186e028c05880bb105230d201fc5b900262f745618c31007e03d2053ca2b1c6a029c5448013148227e4541864f02d5029e52085850c62002454380a7150a1c9c2dd8c0914c5029e2c28009150e28ac71a80a30162290431886470f5e1a0449a8a628123088425f408d8c9e4dac24e408182ca08ea03cc4bf0025002e046864300161622032c0a300ca190c1a2808d1baa00e43ef821704ca2a9a032c0250119003e03c800f0b62467c04080a300f2187c0328a0a8103003c03c85b10c3e467c032808080f301e4046c0a3041501e603c863f001e008415990790c7e008415986c7011901e603c800f0c7e02440238bcb0d8e3b22048c63f001e022403c8d33052218a40488be7186e30348118acc8123156404480df16ce1b1c78e4079801e022431f8d330522008430f829d06ce30dc09580470ab23034216818722722ff2007c00f01460524314800f0146024432487a90e8a187c073916b00f23d5c0a180f1014e3e8451340a78f4e1d3c105836701f60d8405b810a80f318a4051864904160954053807881cf18a400780a30122192407580e704a901e61058beb06c601e45a140e78416029c5f5876906c604b2053c7b10ee21e5477981db08ba1ebc34087a90e8a1ce416a87b90b764d8c16880f901ce1f9c4318bef07fa04cc9859301014e22ea075c00f0c52028c04886490f4e1c1c3d4875b0e8a082c30f80eb092a33a40a180f106c20d9c195810101f64d84537810b80ca2dca080ccb7149e04ec5b540fb86c222145378c6081e329d41b08cb3114a29ba075c075049e11dc381849114ea0d8408d8cb28123003c051820b01d6024423b800b03ed03ae051820b0016042a048c00f01220d84051822d0e8a12540a180a30416002c670866314b90246051820b0c7e18a400580750566093c324870306d21e9c3a7836119d6335405b8c6680f3186c30f807880fb00ec8e7400f8c7e003c60e863f185609541488e73181901e69888661112d003e31f800f193e0244593400f801e18fc03c8369143a18fc33190c717fa17ac31f8ba70c3e44e40c3836704de36c203cc63f00f2003c31f82910c52187c03286631a6601f46b38b351a4635fc22e84ff1b622e740c382ff227233e203ec5bd0ab201f406fc3250ef21e743c0877727ca31d460f407d991e325c2668c7880f33c74048857c801f18fc00780791a99002e2e88727001501e631f800919e1003e31f82910c52187c007811d195a35ac192847700f236842ac87790f3a18643c087090e96459424a836d124e0d5c33182891b064e9c69340798c7e32b4492811d0522375407f834500f241e2007c0090016052c03e863f001d024603e809080db4224177403b86fe1e6c06f80890442088c036913d0cd2196c01d406d81ae0dfc03640df81ae0dfc06f806d2279037e06b837f01be0874334806d80da1fb206fc37f27f2091a06bc0130c7e047a060c05113562984834409b9762026c14f8eae816f31ec5dc8b791a764f42055c04701921ed459f407d86fe01f2036c39b00d902a66ec830f0a3638b2051c37f0f36190c1a4807d0801022e02b8a25027a2ffa016c3611341002605d80210b72161c016856f015615d43588345041600e4004853301f6516c05184bd1fb23b0c08080c08013161c055802d0d6202ec1a2820b052200e405480d7004209b405b808b0ab2002419287fe801331e41ff800881af2cd407f8ca8819b00b42b78259078e221c0558587017600841a2820b0072028c06686a3231649a40608fd71fa6449c1f68fd4819b161c01680ab0176082c2b78259078e221c1a280390042028c06b82b702023f240668de681af161c1a2802101ae3b0c06091270a1d035e2c3820b05220d1401c80df0042028c6f380cd01ae3f22066c27f1c0102ae01680bb004a07e4393851f2876158c2ea81b1019e11d2054cbe704ca2b32051c0a9014500b62c380bb068a00b2054c29104da) (ReplayFast.packedGroup 6 0x1ec0c18459015a056c11e87f31c95035617d828700f60352049c0c300ce024c05f40778042019c06180bf0346015413880070f2e004c1fb8b7706da193c1d04067826e088427b81cb0042099c0339347231601dc1a48d8e80cf088413384f700ce193c07740c38042042205dc0bb0185019e1d2865502060aec033410981b61622080cf6d02ea3f5a07ed0a909923eca015c0d9005503ee03580d9094d03e60f783dc81ef131c295403f89ce00fa07ac4e9007d03c6275803e81d7145401f40e7833200fa06fc4f3007d0366278803e800303f4000403b807639b2000c42f00010336329819281571ca405540a186de2b5201dc587001200ec1c580b08077161c01d80a100120d9c044403b8076008405d82a08077002450580090042063c1bf905d00fa00ec40985ff0c0a1954334866d09b2187c0fa87872165032e7ea864f1fd50316062809681930ca460c407f8e2e00fa001c00300fd03160018ede80ef000c03b40c38006177a05fc0030ed902c60018bfc8157000c61540a980062e32052c0031819028e0018a9e8143000c5fd409780062e6a047c003179d02360018bbc8113000c5bd408380062f4a040c00318ad01d60018b6680df000c5a9406d80062f3c5e585bf17a501ae241803e80cb03e4052405f80be2f0c17f8b7480bf0be417d8cf280832b2401f4037a87200fa015c4e5007d0096229803e802f510401f401186c2002a006d093211a13247d84007800e003401280cb00224a8407b400d800e146428d91ed001a0c5ca48400d8196462c012800d0c9e4794024801724b644dc04d80d10036020c14d40178196193c065918b004a001c2a080110976003489b8085165e00644b180170391009606580070a7251e2003c63f227a022406584bb0c7e01b401590ef28220934008800d0686001c2b7856b0ace32e4012849d233e0152015c0cb002218fc0158b8b01ed00ae2c3925b23ca034c0418e6c804b3ccc093940b19264db407b4011804a022400880cb09763ccc88f81530a7e0934221863f0cd615142a5919f03260d44313859b1cd90046065853f049a004401585fb233d00ae065854b002201049714025819614fc12685450bf61952008c0cb0a7e093431f85450a9612ec006864f1d3a4dac01291e30022346c22d8bba804b18fc065853f0a96193c33584bb231a00ac2b783d70196193c29f824d0c7e19ac2a584bb003600640129209004500ae8c6824d0c7e00c41dd856f0eca363c012c0111a6e0b6a00bc08902264f2c1ed400d819600348f280170a8a4c9200bcc63001a15bc07b400d98c6005c012800d0976040c088810d0212033c07b9201227e29a436387a502de03dc327849d04a200dc011944b01323c6200bc025001a0c3c4ff400d804a0c5c006801328c10036012863f001a14e43358017289e0b4c78840178ca60b1418b83871b5d003600b80d90a32003200bc4bb00be005c01591ed07ca0f5c07b853f08da1804126405f862e18fc6d7833b015240e4704831e801b439c126863f0cd619540068daf00be02f481c400d849a18fc33580e3140e0032025ce91001500960128e5f2649009601280ca808f004c1a14025804a13d427b85390a8e151412690e702a6140c044863f1716030c07b92ed227e033c0b7864f011a008c65c944a804b161c01286c7231612ec31f8041063a011c0259201227e39740b7864f00460b6a025cc6301ed011e06b876e808314fc0828e9b08d9009636387ab011218fc352851b0a32196c6b889db1b5d002e00585870b3201040128a528083294c6598cd50082333c22e8cd3011e156451885bd206e1e44752803f0efe0ff42c98289036d010636385988017335c001d2710c860104004800b002a05f432287af0ef6012c02380c91f26000c1b58a9b0155000e00a800314b62882025c9eb001605f432287af0ef60d9c50c8369143e285c52d8a08808301d42b780750082002c06686430042012c262920f009e463c71c834923f9012e03a855d0082002c066918f1c7216d4010864325ce04e44a140418b6a190c004804b002a01042ae8075231e34d471c806527ee053a032c56f231e15742da8ac9018a483c027806f0bfa0f4c3f340418042190c004804b002a082c03a80bf0b6a082c01080090c86012c00a807528b619542b786b11a6a463c03291c500d600fc78a819f03ea038c020837d07ca26bc5fb8cc102420c1c19a812880d7082c004864300ea15bc8c78065238a0d6c1be806b0c120fa4037c3490a1d01ae00480650c86012c00a8021044e190c118820a80cb082c004804b0c8616d418a8e0b0c16043c118403f80de025c66e8c5f010200fc66f8dd501fe2b9a01fc06f012e337401f8cdb00ca161c6708c5f00d62b9a040c0810c9e0192040c06f068601bc04b8cdd007e336c032858719c24464051403f816201bc04b803f00ca161c67080a109ee153427e80df01010286058806f012e337401f84f7133a317c6668f01014237c2058c06f012e019466e8c5f0c76267425d8ccd004e226c0b283e109721d443a292151969020604b806f133a019462f8cdd01ce02c40408ccc81cf01bc04b80650b0e33845bf8c5e81bf116465a406f80ca035c01f80f100ca004c07584bf09f23fdc07380b10a4201bc5ee8225184238f40b284571f1a2d44234406f80de03ac01f80650026)))) (q (q (ReplayFast.packedGroup 6 0x15ac03792cb2401027e07b804782d203ea002c005008d001e00281788007001c001405f800a017a04ec0052591025e00287b28127001453a4091800a0692047c00503d5023600282ca807700ec0014089800a3bea042c00506e101fe26f8002803f001400f407d800a43fa03cc00501b901de8b1800280eb18fc001400b800a002a013c005004d01be002822880db00144d4406b800a0c62034c00515d5019e328800280af12ec0014011800a0042025c005009500fe073835a806b039c058402d800a13dc01280e70aa200fc10c8150804b001477d90ff09ee07ec2a0887b004a03243064025800a3bec5724019800a2a9a007d0a7004a006400780810069009625f8019800a006484c800f00ae00941f0802c804b001400781d28033000c89384bb001e4a846318fe92151003e00c8067047a429c012912702aa003a012c003004a3f5c0338019047a429c0e1806909761504189809301e901a600280251fae019c00c823d214e070c25f82292812126c03b81b501f203c2033c0251cb63f5a012c0191c3e05ec74690a71e5210e4091850f242e449c9a391a70126038c0128f3307c900660b38085226e496c7948019019e05bc080403580d2019c794806b006a41a2035c003000a001c18f93690db205cc86990ab1cf2265c4cc85c1132901a600281ed0d41019e3638152806b0014028852d134a00d470f8a6100ce0a04072938d200900d68c58167226e496c75f8fd7003200d406781ab10b605bc0eb8f6c80cf387c5308281200a15bc927850e804300f4234806714220082033c00500ce43b401084ff0671019e22f89e8804300140108e3280b3058403440558006193c0658b6f07de3f4a010c05500b2008496540598006036425d91f701ce01d202ac00516f9010e0028af08043001427c806b01ce01fc0788021017e111c4b080c2807b0014677402f800a282a009c343000b000c0218005005e004c1fb805500ce068c02c80fe802701b40098005005e054c01e80b71b82017479383e11d810166002809d00b101768778f011e4a0fcc794401380060174017800502a600f400984bf00ce02dc6e0807b024901b6002802f02a600f405b8dc100f6051c076803880bb001401e8ec100ba020408e405d800a00bc02a815300fa00f42f5836913d628142dc805d0b823cba02cc13104ed00160018059000a0e9495c806d005e055a036c003005e01e2002c003005e004c00286c7097d00161d083a505c602048c4800301020e841d28f9505c600bc009806d02aa4b8c0e881c90ca60d4c053814b0ace0012036c3a5010222bc8ef83a11f2a00bc03785710ca60744799806c80df0e9404091df115e157c036c3e50a1d01660178091002500f600180130c9e000c017805902a6004c25f806700ae01b4792803d00f6370402491e31e4e0fb4794406d800600bc02c8153002612fc03380572822370403d8ac721de50d456040598006015c0178013097e1b1c11084f7069601648e8931d0caa01b49f881fb00de143c0aa832080df00bc22590eb07ce3ccc6c7406da56222ba02cc0030087193c00940419b820fc4793403d9a2e00be00180131bba000c009802f24ba193c02c80db008500be001806d0082004c327805901b60224508803d0a1e449c1f583e901c600bc9d8806e807b00f4001408981ae000a036c0030026193c02c828d07d2143c24f929500d900f606d803c8103161c001406d8006036c234405989f2195400180db0165014e22f8af8809b43bc780908307e6421a023c2cb24a10026023800309ea00f42c3801309f208a432986510c3a186c09c804d001212a406383192696045c05c80c0809b000c32986510c3604e427a803d21de3452023c047000500260ac8009007b084400140098006014c25484a501b2194ca09804d0026021406383d915564dac2b485a70012318c1f580d31e2202bc9da82891c6621b401e8a5080a7014c30d89d680a712a404280c7078612a402694130c464f02026ce7d09ea00741ea84a9009a0fa402d805900a6031c72f860908d100ae035802a804303848bb4003a236000c06a80bb00d9000e001802100db0354159836906ce01b40514003800602b40a54077893606d4049802a80df024c00683f3142500de01b8e1907e2422a01bc3ed07e6386a00ad08307de4212007d08f1c3e0fbc84c40038b6201bc001801500de01dc037800f06ce0292007c089001e467c01b92cb018a11e4037808d0f221e3c3ad90f906ce020412a93e721b202aa046c06f05f6467c3dc82f4802b003c00a4089815a4702041c54f0ba603da03ac06b004a03c40ac80eb21b901be056806f00db022404f80890442225404480ad0152023403a808f06da0dfc041806d0c6e0d248e882f308b2171a046cce5011302b4046808908ae02a2044c0ad015202b4074800f0106037c0448097011a14041e88aa881d302b422240df815a052c2d88036811302b4145406f81120d8403740c5815a0312058cff3007d003e05680b12596003c07440d5815a02c2061c2b5274502fe141835a815b00242c4409381fa4282045c0e701be03d203bc3670565019e03380c300ee0084138407780ce030c03b80bf0026151c32a80670186015403b809312c60bec05f80070f2e004c2a5816703fa04dc2d8893d0b7e2a3c3c986bd0dd6035412980570116) (ReplayFast.packedGroup 5 0x54c0018005016e370402e80030012015c000800502a63b7405b8f270082003c29f854b1e5a363c258801100e500163cb81a306de02140038303004d000627b834b000215ac8cf400180120014007850f0032449c00585410432022c00a83eb0a1e449c007852d01ca113403c800d1c32374c7078e1d1c4a018c0f18415000100360048541001e14b403083f31ed2418c006909503c6024472b8000802b000c1f580891c2e0fcc841400b89ee000c9f880170396112c0fa80f6800b467c002800909ee068402b80030a7e152c046801b00160054044801d00fa02f45b1878926a232e200ec003011200242a5919f09ee07440828db6802b005470b401ba20210fc00e8f3302320742005c36d0012000c02a93d7003601ec00f9065213a01c4032800b0a1a01b200fc3ef20c6424c21b80648037374c7118e0f1c360e3c258800a8033002402b8f33004a05540044005800a006c0074005800a00240288003008614fc2a5855b1ee2006432c919f0a1214d4045803f088617ec2ce85e480370014001800900ae007c00d8b631e66368c02d802587d200da00dc00500120144001804309ee363c43b8541119a006428480348033028400540058006010c004805100ae0094044807d000a003c01693f11b22032400c88cd0a12012a00cc00900ae3ccc64983e5006d0016001919f00fa02240048057004a0144021854b000a02f47b880cd1b1e065407381bb06a64d5c284809b1559002601480090032006c835802b07c2020402f8ab300d20bf408e402b8052020404b401b80123c0484d40198c1201aa004c0290032003c014801b001202040154009a38a4e848c78d35009e0024019402b805201ac83587b7012e017c08b8fbe805300a4033861b0b7204e2014c0810036003c047801b001e3c048fe80290d8e19742b7856b058d00a6234801b001d00860298469001d006e00d8d0321de426a00dd09107e63882004c529003616c401780090ca9006e04080310052006c01d802f0012058401080d3019e03442f18077005601141ac808301cd00ae00d80290076034c06885e300ee00c402c802f001200ac01080cf007a020c023403b805e01f406980cf00ea000c01d946d175900f60a58469016900be04080d300620f940109201018e0414234802f16c64b8a017d2010ac200ba015c0d300620f940888103018e02042b7856b1bd601aa010c03101a60f940878107018e4804087806f01a6033c010807f043e027a010c081021e041c063806f01a603444b08021012600f401590dd05323a1a049d45d21d900f601e8501012500f627f8509007901be001810f020e034c01883e5018e)) (q (ReplayFast.packedGroup 2 0x3404c9085012a08da006c00900ae00040a98003004621dc03e809c8017002402b8001000e068c1fb800b012a00e2005d18b04f247943e7809b057e258a003c00900ae00040a980b70012015c0008153000a3c8c001807d013a02241f58f271dba01046c7800f00e614fc79684b10021001600480570002) (q (ReplayFast.packedGroup 1 0x8422f83051a25001608e8d1d04ca31da001c45708b203cc08e4001800a000c000804907d602240268e168003002402b8001000e068c1fb80050016) (ReplayFast.packedGroup 0 0x4c7fd8001010211a40078003010e00e2001c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33459 : (runProg 6 (evenMask 217) (s33459,get4 s33459 0) p33459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h91 h93 h100 h102 h107 h114 h115 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33459 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4043 u76 76),(R Z7524 u28 28),(R u1 Z4 1)⟩,⟨Z762,(R Z4918 u84 84),Z762,Z762⟩,⟨Z1883,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1883,Z1883⟩,⟨Z2914,Z6810,Z2914,Z2914⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4310 u90 90),(R Z7727 u44 44),(R (R Z189 u76 76) u100 100)⟩,⟨Z982,(R Z5028 u107 107),Z982,Z982⟩,⟨(R u57 Z2099 57),(R Z5466 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3335,(R Z6928 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),(R Z4655 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R (R Z5148 u84 84) u107 107),Z1203,Z1203⟩,⟨Z2404,(R (R Z5712 u102 102) u115 115),Z2404,Z2404⟩,⟨Z3550,(R Z7078 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4795 u76 76) u90 90),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1588,(R (R Z5259 u102 102) u107 107),Z1588,Z1588⟩,⟨(R Z2635 u52 52),Z5834,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3805,Z7273,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4111,(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨Z800,(R (R Z4937 u90 90) u91 91),Z800,Z800⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5382 u90 90) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R (R Z6844 u28 28) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R Z4364 u91 91),(R Z7754 u28 28),Z268⟩,⟨(R u30 Z1078 30),Z5056,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2177,(R Z5493 u91 91),Z2177,Z2177⟩,⟨Z3385,(R Z6972 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z402 1),Z4719,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1234 u84 84),(R Z5171 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2448 u107 107),(R Z5747 u102 102),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3647,(R Z7124 u44 44),Z3647,Z3647⟩⟩,⟨⟨Z652,(R (R Z4833 u76 76) u115 115),Z652,Z652⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5278 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2755,Z5869,Z2755,Z2755⟩,⟨Z3839,(R Z7303 u44 44),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4178 u84 84),(R Z7608 u44 44),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z4958 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),(R Z5401 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u115 115),Z6866,(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4535 u102 102) u115 115),Z7797,(R u7 Z310 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5609,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3439,(R (R Z6997 u28 28) u44 44),Z3439,Z3439⟩⟩,⟨⟨Z456,(R Z4749 u76 76),Z456,Z456⟩,⟨(R Z1366 u28 28),(R Z5195 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2487,Z5771,Z2487,Z2487⟩,⟨Z3696,Z7158,Z3696,Z3696⟩⟩,⟨⟨Z689,(R Z4867 u76 76),Z689,Z689⟩,⟨(R u65 Z1700 65),(R Z5303 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2830,(R Z6738 u28 28),Z2830,Z2830⟩,⟨Z3883,(R Z7413 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4255 u90 90) u91 91),Z7668,(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4990,Z921,Z921⟩,⟨(R u36 Z2049 36),(R Z5436 u91 91),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3255,Z6893,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4603 u107 107) u115 115),(R Z7827 u44 44),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z5116 u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,Z5629,Z2336,Z2336⟩,⟨Z3500,Z7046,Z3500,Z3500⟩⟩,⟨⟨Z499,(R (R Z4773 u76 76) u102 102),Z499,Z499⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5215 u91 91),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z5808 u107 107) u115 115),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3739,(R Z7234 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4896 u76 76) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1773 36),(R (R (R Z5322 u90 90) u91 91) u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2873 u115 115),Z6771,(R Z2873 u115 115),(R Z2873 u115 115)⟩,⟨(R (R Z3985 u76 76) u90 90),Z7461,(R (R Z3985 u76 76) u90 90),(R (R Z3985 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4058 u90 90),(R Z7528 u28 28),(R u1 Z13 1)⟩,⟨Z774,(R Z4922 u91 91),Z774,Z774⟩,⟨Z1914,(R (R Z5369 u90 90) u102 102),Z1914,Z1914⟩,⟨(R u116 Z2923 116),Z6821,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4327 u91 91) u102 102),(R (R Z7737 u28 28) u44 44),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1023,Z5034,Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R (R Z5474 u91 91) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),Z4666,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R Z5154 u84 84),Z1210,Z1210⟩,⟨Z2413,(R Z5725 u102 102),Z2413,Z2413⟩,⟨Z3574,Z7088,Z3574,Z3574⟩⟩,⟨⟨Z603,(R (R Z4800 u76 76) u91 91),Z603,Z603⟩,⟨(R Z1604 u91 91),(R Z5264 u102 102),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116),(R Z5844 u115 115),(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116),(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116)⟩,⟨Z3823,(R Z7279 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4129 u84 84) u91 91),(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨(R Z807 u76 76),(R (R Z4943 u90 90) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1981 7),(R (R Z5387 u90 90) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6849,Z3018,Z3018⟩⟩,⟨⟨Z287,Z4439,(R Z7760 u28 28),Z287⟩,⟨(R u30 Z1090 30),(R (R Z5062 u84 84) u102 102),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2186 u122 122),(R Z5504 u91 91),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3412,Z6977,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z422 65),Z4727,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5177 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2452 u107 107),(R Z5751 u102 102),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3654,(R Z7132 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u30 Z658 30),(R Z4837 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1663 1),(R Z5284 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2767 u125 125),Z6715,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3859,Z7337,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4191 u90 90),(R Z7623 u44 44),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R Z4963 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2019 71),(R (R Z5410 u90 90) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6875,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4547 u102 102),(R Z7808 u44 44),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z5084 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2310,Z5615,Z2310,Z2310⟩,⟨Z3446,Z7009,Z3446,Z3446⟩⟩,⟨⟨Z462,(R (R Z4755 u76 76) u84 84),Z462,Z462⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5200 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2495,(R Z5781 u115 115),Z2495,Z2495⟩,⟨Z3712,(R Z7167 u44 44),Z3712,Z3712⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4873 u76 76) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,Z5307,Z1706,Z1706⟩,⟨Z2848,Z6742,Z2848,Z2848⟩,⟨Z3899,(R Z7434 u28 28),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4274 u90 90),(R Z7692 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,(R Z5011 u102 102),Z938,Z938⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5441 u91 91),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6897 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z334,(R Z4615 u107 107),(R Z7837 u44 44),Z334⟩,⟨(R u71 Z1169 71),(R Z5120 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2345 u125 125),Z5634,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3506,Z7054,Z3506,Z3506⟩⟩,⟨⟨Z515,(R (R Z4779 u76 76) u115 115),Z515,Z515⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5221 u91 91),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 (R u114 Z2590 114) 116),(R Z5813 u107 107),(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,⟨Z3758,(R Z7249 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z733 71),(R Z4901 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R Z5326 u90 90) u91 91),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R Z2877 u115 115),Z6785,(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨(R (R Z4006 u76 76) u102 102),Z7469,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4079 u102 102),Z7541,(R u1 Z17 1)⟩,⟨Z780,(R Z4928 u107 107),Z780,Z780⟩,⟨(R Z1922 u102 102),(R (R Z5373 u90 90) u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2941 57),Z6832,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4342 u91 91),(R (R Z7744 u28 28) u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),Z5040,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2145,(R (R Z5480 u91 91) u107 107),Z2145,Z2145⟩,⟨Z3357,Z6941,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),(R Z4695 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,(R (R Z5158 u84 84) u107 107),Z1223,Z1223⟩,⟨Z2426,(R Z5731 u102 102),Z2426,Z2426⟩,⟨Z3610,Z7099,Z3610,Z3610⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4805 u76 76) u91 91),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u30 Z1620 30),(R Z5268 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5849,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3827,(R Z7287 u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4154 u84 84) u107 107),(R (R Z7593 u28 28) u44 44),(R u65 Z33 65)⟩,⟨Z811,(R Z4948 u90 90),Z811,Z811⟩,⟨(R u7 Z1990 7),(R (R Z5392 u90 90) u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6856,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4451 u115 115),Z7769,(R Z296 u102 102)⟩,⟨Z1108,(R Z5066 u84 84),Z1108,Z1108⟩,⟨Z2207,(R Z5598 u102 102),Z2207,Z2207⟩,⟨Z3422,Z6984,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4735 u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1353,(R (R Z5186 u84 84) u115 115),Z1353,Z1353⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5756 u107 107) u115 115),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3665,Z7140,Z3665,Z3665⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4857 u76 76) u102 102),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u1 Z1675 1),Z5289,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6726,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,⟨Z3863,(R Z7354 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4223,(R Z7633 u28 28),(R u65 Z65 65)⟩,⟨Z869,Z4981,Z869,Z869⟩,⟨Z2030,(R Z5414 u90 90),Z2030,Z2030⟩,⟨(R (R Z3120 u122 122) u128 128),Z6885,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4559,(R Z7814 u44 44),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5091 u84 84) u91 91) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5620 u107 107) u115 115),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3469,Z7019,Z3469,Z3469⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4760 u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5205 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2504 u128 128),(R (R Z5791 u107 107) u115 115),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3718,(R Z7192 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R Z704 u94 94),(R Z4881 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1723 36),Z5311,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2853,Z6747,Z2853,Z2853⟩,⟨(R Z3939 u107 107),(R Z7444 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4283 u90 90),Z7707,Z141⟩,⟨(R (R Z964 u84 84) u91 91),Z5017,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2081 u100 100),(R (R Z5457 u91 91) u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3317,(R Z6913 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),Z4623,Z7847,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5126 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2380 126),(R Z5643 u115 115),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,Z7063,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4784 u76 76) u90 90) u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1563,Z5239,Z1563,Z1563⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z5818 u115 115),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3762,(R Z7254 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z742 71),(R Z4908 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1825 36),(R Z5344 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6790,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7491 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R Z7557 u44 44),(R u65 Z21 65)⟩,⟨Z788,Z4933,Z788,Z788⟩,⟨Z1931,(R Z5378 u90 90),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6840 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4355 u91 91),(R Z7749 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5049 u115 115),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5487 u91 91),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3378,Z6964,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),(R Z4703 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u84 84),(R (R Z5163 u84 84) u107 107),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2435,(R Z5737 u102 102),Z2435,Z2435⟩,⟨Z3620,Z7107,Z3620,Z3620⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4812 u76 76) u91 91),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1640,Z5274,Z1640,Z1640⟩,⟨(R Z2745 u61 61),(R Z5865 u115 115),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3831,Z7299,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4172 u84 84) u115 115),Z7602,(R u1 Z37 1)⟩,⟨(R u1 Z821 1),(R Z4953 u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1996 7),(R Z5396 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6860,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4467,(R Z7778 u44 44),(R u7 Z304 7)⟩,⟨Z1115,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1115,Z1115⟩,⟨(R Z2213 u44 44),(R Z5605 u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3428,(R Z6993 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z443,(R (R Z4742 u76 76) u107 107),Z443,Z443⟩,⟨(R Z1362 u28 28),(R Z5190 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2481,Z5766,Z2481,Z2481⟩,⟨Z3672,(R Z7148 u44 44),Z3672,Z3672⟩⟩,⟨⟨Z682,(R (R Z4863 u76 76) u115 115),Z682,Z682⟩,⟨(R u65 Z1692 65),Z5294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6733,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3875,Z7378,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4239,(R (R Z7648 u28 28) u44 44),(R u65 Z69 65)⟩,⟨(R u114 Z897 114),(R Z4986 u115 115),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z2042 36),(R (R Z5432 u91 91) u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3231,Z6889,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z326 71),(R Z4591 u107 107),Z7822,(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R Z5095 u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2325,(R Z5624 u107 107),Z2325,Z2325⟩,⟨Z3489,(R Z7027 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4766 u76 76) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5211 u91 91) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R (R Z5797 u107 107) u115 115),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3733,(R Z7211 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z713 7),(R Z4887 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R (R Z5317 u90 90) u91 91),Z1765,Z1765⟩,⟨Z2860,Z6759,Z2860,Z2860⟩,⟨(R Z3975 u76 76),(R (R Z7449 u28 28) u44 44),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4299 u90 90),Z7713,(R u36 Z160 36)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z5021 u107 107),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u57 Z2089 57),(R (R Z5462 u91 91) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,Z6924,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z342 7),Z4643,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R (R Z5141 u84 84) u102 102),Z1193,Z1193⟩,⟨(R u126 Z2393 126),Z5648,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,(R Z7072 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z551,(R (R (R Z4790 u76 76) u90 90) u107 107),Z551,Z551⟩,⟨(R Z1579 u29 29),Z5244,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2630,(R Z5829 u115 115),Z2630,Z2630⟩,⟨Z3787,Z7265,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z749 71),(R Z4913 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5349 u90 90),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u116 Z2905 116),Z6801,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R Z4023 u76 76),(R Z7512 u28 28),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4046 u76 76),(R Z7525 u28 28),(R u1 Z5 1)⟩,⟨Z770,(R Z4919 u84 84),Z770,Z770⟩,⟨Z1893,(R (R Z5365 u90 90) u102 102),Z1893,Z1893⟩,⟨(R u116 Z2916 116),Z6811,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4311 u90 90),(R Z7733 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5031 u115 115),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R (R Z5468 u91 91) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,Z6931,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),Z4659,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,(R Z5149 u84 84),Z1205,Z1205⟩,⟨Z2406,(R Z5716 u102 102),Z2406,Z2406⟩,⟨Z3564,Z7079,Z3564,Z3564⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4796 u76 76) u90 90),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1589,(R Z5260 u102 102),Z1589,Z1589⟩,⟨(R Z2637 u52 52),Z5835,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3806,(R Z7274 u44 44),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4115,Z7581,(R u65 Z26 65)⟩,⟨Z804,(R Z4939 u90 90),Z804,Z804⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5383 u90 90) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6845 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z269,(R Z4427 u102 102),(R (R Z7755 u28 28) u44 44),Z269⟩,⟨Z1079,(R (R Z5057 u84 84) u90 90),Z1079,Z1079⟩,⟨Z2180,(R (R Z5500 u91 91) u115 115),Z2180,Z2180⟩,⟨Z3386,Z6973,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),Z4723,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5173 u84 84) u115 115),Z1235,Z1235⟩,⟨(R Z2449 u107 107),(R Z5748 u102 102),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3649,(R Z7128 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z653,(R Z4834 u76 76),Z653,Z653⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5280 u107 107) u115 115),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2757,Z5871,Z2757,Z2757⟩,⟨Z3840,Z7314,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4180 u84 84),Z7609,(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R Z4959 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2013 71),(R Z5402 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,Z6868,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z312 7),(R Z4539 u102 102),(R Z7799 u44 44),(R u7 Z312 7)⟩,⟨(R Z1126 u94 94),(R (R Z5080 u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5612 u115 115),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3441,Z7002,Z3441,Z3441⟩⟩,⟨⟨Z459,(R Z4750 u76 76),Z459,Z459⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5197 u90 90) u102 102),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2489,Z5772,Z2489,Z2489⟩,⟨Z3707,(R Z7163 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z691,(R (R Z4868 u76 76) u107 107),Z691,Z691⟩,⟨(R u65 Z1701 65),(R Z5304 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,Z6739,Z2836,Z2836⟩,⟨Z3884,Z7415,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4261 u90 90),(R Z7689 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,(R Z5004 u102 102),Z924,Z924⟩,⟨Z2054,(R (R Z5438 u91 91) u115 115),Z2054,Z2054⟩,⟨Z3256,Z6894,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z331 71),(R Z4607 u107 107),(R Z7829 u44 44),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5117 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2339,Z5630,Z2339,Z2339⟩,⟨Z3501,Z7048,Z3501,Z3501⟩⟩,⟨⟨Z500,(R Z4774 u76 76),Z500,Z500⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5218 u91 91),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2550 121),(R (R Z5809 u107 107) u115 115),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3754,Z7241,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4897 u76 76) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5323 u90 90) u91 91),Z1791,Z1791⟩,⟨(R Z2874 u115 115),Z6772,(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7463,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4059 u90 90),Z7532,(R u1 Z14 1)⟩,⟨Z776,Z4924,Z776,Z776⟩,⟨(R Z1919 u102 102),(R (R Z5370 u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2928 u128 128),Z6822,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z194,(R (R Z4334 u91 91) u107 107),(R Z7741 u28 28),Z194⟩,⟨Z1030,Z5035,Z1030,Z1030⟩,⟨(R u121 Z2128 121),(R (R (R Z5476 u91 91) u107 107) u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z6938,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),Z4667,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z5155 u84 84),Z1212,Z1212⟩,⟨Z2414,(R (R Z5727 u102 102) u115 115),Z2414,Z2414⟩,⟨Z3575,Z7090,Z3575,Z3575⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4802 u76 76) u91 91) u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1606,(R Z5265 u102 102),Z1606,Z1606⟩,⟨Z2719,(R Z5845 u115 115),Z2719,Z2719⟩,⟨Z3824,(R Z7283 u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4130 u84 84) u91 91),(R Z7590 u28 28),(R u65 Z30 65)⟩,⟨Z808,(R Z4944 u90 90),Z808,Z808⟩,⟨(R u7 Z1984 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),Z6851,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z290,Z4442,(R Z7762 u28 28),Z290⟩,⟨(R Z1099 u54 54),(R Z5063 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2187 u122 122),(R Z5505 u91 91),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3413,Z6979,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z424 65),Z4731,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1294 30),(R (R Z5183 u84 84) u115 115),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2453 u107 107),(R Z5752 u102 102),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3656,(R (R Z7133 u28 28) u44 44),Z3656,Z3656⟩⟩,⟨⟨Z663,(R (R Z4852 u76 76) u102 102),Z663,Z663⟩,⟨(R u1 Z1666 1),Z5285,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2769 u125 125),Z6716,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3860,Z7338,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4203,Z7624,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R Z4964 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2021 71),(R (R Z5411 u90 90) u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6877,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4551 u102 102),Z7809,(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5085 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2313,Z5616,Z2313,Z2313⟩,⟨Z3447,Z7011,Z3447,Z3447⟩⟩,⟨⟨Z473,(R (R (R Z4757 u76 76) u84 84) u102 102),Z473,Z473⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5201 u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2498,(R Z5782 u115 115),Z2498,Z2498⟩,⟨Z3713,(R Z7169 u44 44),Z3713,Z3713⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4875 u76 76) u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1712,Z5308,Z1712,Z1712⟩,⟨Z2849,Z6743,Z2849,Z2849⟩,⟨(R Z3903 u84 84),Z7436,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4275 u90 90),(R (R Z7693 u28 28) u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z5012 u107 107),Z940,Z940⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5454 u91 91) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6898,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4616 u107 107),(R Z7839 u44 44),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5122 u84 84) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2346 u125 125),Z5635,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3510,Z7055,Z3510,Z3510⟩⟩,⟨⟨Z519,(R Z4781 u76 76),Z519,Z519⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5236 u102 102),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u116 (R u114 Z2598 114) 116),(R Z5814 u107 107),(R u116 (R u114 Z2598 114) 116),(R u116 (R u114 Z2598 114) 116)⟩,⟨Z3759,(R Z7250 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z736 71),(R Z4904 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R Z5341 u90 90) u102 102),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2878,Z6786,Z2878,Z2878⟩,⟨(R (R Z4007 u76 76) u102 102),(R Z7470 u44 44),(R (R Z4007 u76 76) u102 102),(R (R Z4007 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4082,Z7546,(R u1 Z18 1)⟩,⟨Z782,Z4929,Z782,Z782⟩,⟨Z1923,(R Z5374 u90 90),Z1923,Z1923⟩,⟨(R u57 Z2945 57),Z6834,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4343 u91 91),(R Z7745 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1054 93),Z5041,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5481 u91 91),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3372,(R Z6942 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z386,(R Z4698 u115 115),Z386,Z386⟩,⟨Z1224,(R (R (R Z5160 u84 84) u107 107) u115 115),Z1224,Z1224⟩,⟨Z2427,(R (R Z5733 u102 102) u115 115),Z2427,Z2427⟩,⟨Z3611,Z7100,Z3611,Z3611⟩⟩,⟨⟨Z629,(R (R Z4806 u76 76) u91 91),Z629,Z629⟩,⟨(R (R Z1631 u28 28) u64 64),Z5269,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5851,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3828,Z7293,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4156 u84 84) u107 107),(R Z7594 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z4949 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z5393 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z6857,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4455,Z7771,(R Z297 u102 102)⟩,⟨Z1109,(R (R Z5068 u84 84) u115 115),Z1109,Z1109⟩,⟨Z2209,(R (R Z5599 u102 102) u107 107),Z2209,Z2209⟩,⟨Z3424,Z6985,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4736 u76 76) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R Z5187 u84 84),Z1355,Z1355⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5759 u107 107),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3668,Z7145,Z3668,Z3668⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4858 u76 76) u102 102),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1678 1),Z5290,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2807 126),(R Z6727 u44 44),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3864,(R Z7357 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4227,Z7636,(R u65 Z66 65)⟩,⟨Z875,(R Z4982 u107 107),Z875,Z875⟩,⟨(R u36 Z2031 36),(R Z5415 u90 90),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u126 Z3207 126),Z6886,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4571 u115 115),Z7816,(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5092 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5621 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3470,Z7022,Z3470,Z3470⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4761 u76 76) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1487 93),(R Z5206 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2505 u128 128),(R Z5793 u107 107),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3719,Z7195,Z3719,Z3719⟩⟩,⟨⟨Z705,(R Z4882 u76 76),Z705,Z705⟩,⟨(R u36 Z1725 36),Z5312,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2854,(R Z6754 u28 28),Z2854,Z2854⟩,⟨Z3947,(R Z7445 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4295 u90 90) u115 115),(R Z7708 u44 44),(R u36 Z156 36)⟩,⟨(R (R Z966 u84 84) u115 115),Z5018,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z5459 u91 91) u102 102) u115 115),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3319,Z6918,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4631 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R (R Z5138 u84 84) u102 102),Z1182,Z1182⟩,⟨(R u126 Z2384 126),(R Z5644 u115 115),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,(R Z7064 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4786 u76 76) u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1574 u29 29),Z5240,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2625,Z5820,Z2625,Z2625⟩,⟨Z3763,(R Z7256 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4910 u84 84) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1831 36),(R Z5345 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6796 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4018 u76 76),Z7494,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,Z7558,(R u65 Z22 65)⟩,⟨Z794,Z4934,Z794,Z794⟩,⟨Z1937,(R Z5379 u90 90),Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z6841 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4358 u91 91),(R (R Z7750 u28 28) u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,Z5052,Z1072,Z1072⟩,⟨Z2166,(R Z5490 u91 91),Z2166,Z2166⟩,⟨Z3380,Z6966,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z395 1),(R Z4704 u115 115),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1231 u84 84),(R Z5165 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2437,(R (R Z5743 u102 102) u115 115),Z2437,Z2437⟩,⟨Z3627,(R Z7114 u44 44),Z3627,Z3627⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4829 u76 76) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1649,Z5275,Z1649,Z1649⟩,⟨Z2746,(R Z5866 u115 115),Z2746,Z2746⟩,⟨Z3833,Z7300,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4174 u84 84),Z7605,(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R Z4955 u91 91) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),(R (R Z5398 u90 90) u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6863,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4518 u102 102) u107 107),Z7779,(R u7 Z305 7)⟩,⟨Z1118,(R (R Z5075 u84 84) u90 90),Z1118,Z1118⟩,⟨Z2280,(R Z5606 u102 102),Z2280,Z2280⟩,⟨Z3430,(R Z6994 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z452,(R (R Z4746 u76 76) u115 115),Z452,Z452⟩,⟨(R Z1363 u28 28),(R Z5191 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2482,Z5767,Z2482,Z2482⟩,⟨Z3674,Z7153,Z3674,Z3674⟩⟩,⟨⟨Z683,(R Z4864 u76 76),Z683,Z683⟩,⟨(R u65 Z1694 65),Z5295,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z6734,Z2825,Z2825⟩,⟨Z3880,(R Z7379 u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4243,(R Z7649 u28 28),(R u65 Z70 65)⟩,⟨(R u114 Z909 114),Z4987,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z2043 36),(R Z5433 u91 91),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6890,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4594 u107 107),(R Z7823 u44 44),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5097 u84 84) u91 91) u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2326,Z5625,Z2326,Z2326⟩,⟨Z3491,Z7035,Z3491,Z3491⟩⟩,⟨⟨Z493,(R (R Z4767 u76 76) u84 84),Z493,Z493⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5212 u91 91),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u57 Z2524 57),(R Z5799 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3735,(R Z7217 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z714 7),(R Z4888 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1767 36),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2865,(R Z6760 u44 44),Z2865,Z2865⟩,⟨(R (R Z3977 u76 76) u84 84),(R Z7450 u28 28),(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4300 u90 90),(R Z7714 u44 44),(R u36 Z161 36)⟩,⟨Z971,(R (R Z5024 u107 107) u115 115),Z971,Z971⟩,⟨(R u57 Z2093 57),(R (R Z5463 u91 91) u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),Z4645,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,(R (R (R Z5143 u84 84) u102 102) u115 115),Z1195,Z1195⟩,⟨(R Z2396 u102 102),Z5649,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3545,Z7074,Z3545,Z3545⟩⟩,⟨⟨Z557,(R (R Z4791 u76 76) u90 90),Z557,Z557⟩,⟨(R u93 Z1581 93),Z5245,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2632,(R Z5830 u115 115),Z2632,Z2632⟩,⟨Z3789,Z7267,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z751 71),(R Z4914 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5350 u90 90),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2907,(R Z6802 u44 44),Z2907,Z2907⟩,⟨(R (R Z4030 u76 76) u115 115),Z7515,(R (R Z4030 u76 76) u115 115),(R (R Z4030 u76 76) u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4049 u84 84),(R Z7526 u28 28),(R u1 Z6 1)⟩,⟨Z771,(R Z4920 u84 84),Z771,Z771⟩,⟨Z1894,(R (R Z5366 u90 90) u102 102),Z1894,Z1894⟩,⟨(R u116 Z2917 116),Z6813,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4317 u91 91),(R Z7734 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z995 u28 28) u52 52),Z5032,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),(R Z5470 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,Z6932,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z364 71),Z4662,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,(R Z5150 u84 84),Z1206,Z1206⟩,⟨Z2407,(R (R (R Z5720 u102 102) u107 107) u115 115),Z2407,Z2407⟩,⟨Z3570,Z7083,Z3570,Z3570⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4797 u76 76) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1594 93),(R Z5261 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2638 u52 52),Z5836,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3808,Z7275,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4125 u84 84) u90 90),(R Z7584 u44 44),(R u65 Z27 65)⟩,⟨(R Z805 u76 76),(R (R Z4941 u90 90) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5385 u90 90) u107 107) u115 115),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z6847 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,(R Z4433 u107 107),(R Z7758 u28 28),Z270⟩,⟨Z1082,(R (R Z5058 u84 84) u91 91),Z1082,Z1082⟩,⟨(R Z2183 u122 122),(R (R Z5501 u91 91) u115 115),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3388,Z6975,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),Z4724,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5175 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2450 u107 107),(R Z5749 u102 102),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3651,(R Z7129 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z654,(R Z4835 u76 76),Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5282 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2761,Z5872,Z2761,Z2761⟩,⟨Z3854,(R Z7322 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4182 u84 84),Z7613,(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R Z4961 u91 91) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),(R (R Z5408 u90 90) u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6869,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4543 u102 102),Z7800,(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R (R Z5081 u84 84) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5613,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3443,Z7003,Z3443,Z3443⟩⟩,⟨⟨Z460,(R (R Z4751 u76 76) u84 84),Z460,Z460⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5198 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2491,Z5773,Z2491,Z2491⟩,⟨Z3708,Z7164,Z3708,Z3708⟩⟩,⟨⟨Z693,(R (R Z4869 u76 76) u107 107),Z693,Z693⟩,⟨(R u65 Z1703 65),(R Z5305 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2838,Z6740,Z2838,Z2838⟩,⟨Z3885,Z7416,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4263 u90 90),(R Z7690 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R (R Z5007 u102 102) u115 115),Z926,Z926⟩,⟨Z2064,(R Z5439 u91 91),Z2064,Z2064⟩,⟨Z3257,Z6895,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z332 71),(R Z4611 u107 107),Z7831,(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2342 u125 125),Z5631,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3503,(R Z7049 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z503,(R (R Z4775 u76 76) u107 107),Z503,Z503⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5219 u91 91),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2551 121),(R (R Z5810 u107 107) u115 115),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3756,(R Z7244 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z723 7),(R Z4899 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5324 u90 90) u91 91),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2875,Z6774,Z2875,Z2875⟩,⟨(R (R Z3990 u76 76) u91 91),(R Z7464 u44 44),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4063 u91 91),Z7534,(R u1 Z15 1)⟩,⟨Z777,(R Z4926 u102 102),Z777,Z777⟩,⟨(R Z1920 u102 102),(R (R Z5371 u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2939 57),(R Z6825 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4338 u91 91),(R Z7742 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5037 u115 115),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2131 u107 107),(R (R Z5478 u91 91) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3353,Z6939,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z368 71),Z4669,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,(R Z5156 u84 84),Z1217,Z1217⟩,⟨Z2418,(R Z5729 u102 102),Z2418,Z2418⟩,⟨Z3579,(R Z7091 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z621,(R (R Z4803 u76 76) u91 91),Z621,Z621⟩,⟨(R u30 Z1609 30),(R Z5266 u102 102),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2732,(R Z5846 u115 115),Z2732,Z2732⟩,⟨Z3825,Z7284,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4131 u84 84) u91 91),(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨(R Z809 u76 76),(R Z4945 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1986 7),(R (R Z5389 u90 90) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z6852 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,Z4443,(R (R Z7763 u28 28) u44 44),Z294⟩,⟨Z1103,(R (R Z5064 u84 84) u107 107),Z1103,Z1103⟩,⟨(R Z2188 u122 122),(R Z5506 u91 91),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3415,Z6981,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4733 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1305 30),(R (R Z5184 u84 84) u115 115),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2454,(R Z5753 u107 107),Z2454,Z2454⟩,⟨Z3661,(R Z7134 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4854 u76 76) u102 102) u115 115),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1672 1),(R Z5287 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2770 u125 125),Z6723,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3861,Z7340,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4211 u102 102),Z7626,(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z4965 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),(R Z5412 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3106 116),(R Z6878 u44 44),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4554 u107 107),Z7811,(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5617 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3449,Z7017,Z3449,Z3449⟩⟩,⟨⟨Z484,(R (R Z4758 u76 76) u84 84),Z484,Z484⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5203 u90 90) u115 115),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2501 u128 128),Z5786,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3715,Z7181,Z3715,Z3715⟩⟩,⟨⟨(R Z702 u94 94),(R Z4876 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1713 36),Z5309,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2850,(R Z6744 u44 44),Z2850,Z2850⟩,⟨(R Z3915 u91 91),Z7437,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4278 u90 90) u107 107),Z7698,(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z5014,Z942,Z942⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5455 u91 91) u102 102) u107 107),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6900,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4618 u107 107),(R Z7843 u44 44),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5124 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2347 u125 125),Z5636,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3512,Z7060,Z3512,Z3512⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4782 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1553,Z5237,Z1553,Z1553⟩,⟨(R u116 (R u114 Z2599 114) 116),(R Z5815 u107 107),(R u116 (R u114 Z2599 114) 116),(R u116 (R u114 Z2599 114) 116)⟩,⟨Z3760,(R Z7252 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4905 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1819 36),(R Z5342 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2888,Z6788,Z2888,Z2888⟩,⟨(R Z4010 u76 76),(R Z7479 u44 44),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4083,Z7547,(R u65 Z19 65)⟩,⟨Z783,Z4930,Z783,Z783⟩,⟨Z1925,(R Z5375 u90 90),Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R Z6835 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4350 u91 91) u115 115),(R Z7747 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5047 u115 115),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5485 u91 91),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3373,(R Z6949 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z387,(R Z4699 u115 115),Z387,Z387⟩,⟨Z1228,(R (R Z5161 u84 84) u107 107),Z1228,Z1228⟩,⟨Z2429,(R Z5735 u102 102),Z2429,Z2429⟩,⟨Z3613,Z7102,Z3613,Z3613⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4808 u76 76) u91 91) u115 115),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1637,Z5270,Z1637,Z1637⟩,⟨(R (R Z2743 u54 54) u61 61),Z5852,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3829,Z7294,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,(R Z4158 u84 84),(R Z7596 u28 28),Z35⟩,⟨(R u1 Z817 1),(R Z4950 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z5394 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),Z6858,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4459,Z7773,(R Z298 u102 102)⟩,⟨Z1112,(R Z5070 u84 84),Z1112,Z1112⟩,⟨(R Z2210 u44 44),(R Z5600 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3425,Z6986,Z3425,Z3425⟩⟩,⟨⟨Z436,(R Z4738 u76 76),Z436,Z436⟩,⟨Z1358,(R Z5188 u84 84),Z1358,Z1358⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5760 u107 107),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3670,Z7146,Z3670,Z3670⟩⟩,⟨⟨Z679,(R (R Z4859 u76 76) u107 107),Z679,Z679⟩,⟨Z1680,Z5291,Z1680,Z1680⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6731,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,⟨Z3866,(R (R Z7358 u28 28) u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4228,(R Z7644 u28 28),(R u65 Z67 65)⟩,⟨Z885,Z4983,Z885,Z885⟩,⟨(R u36 Z2036 36),(R Z5416 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6887,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4583,Z7818,(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2321 u61 61),(R Z5622 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3471,Z7024,Z3471,Z3471⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4763 u76 76) u84 84) u115 115),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R Z5207 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2506 u128 128),(R Z5794 u107 107),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3722,(R Z7198 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4884 u76 76) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1758 114),(R (R Z5314 u90 90) u91 91),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2855,Z6756,Z2855,Z2855⟩,⟨(R Z3955 u115 115),(R Z7446 u28 28),(R Z3955 u115 115),(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4297 u90 90),Z7709,(R u36 Z157 36)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),Z5019,(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z2083,(R (R Z5460 u91 91) u102 102),Z2083,Z2083⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),Z4635,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1183,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1183,Z1183⟩,⟨(R u126 Z2386 126),(R Z5645 u115 115),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,Z7068,Z3524,Z3524⟩⟩,⟨⟨Z547,(R (R (R Z4788 u76 76) u90 90) u102 102),Z547,Z547⟩,⟨(R Z1577 u29 29),(R Z5242 u115 115),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2626,Z5821,Z2626,Z2626⟩,⟨Z3784,Z7258,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z746 71),(R Z4911 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z5347 u90 90) u115 115),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6798,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨(R Z4019 u76 76),(R Z7497 u44 44),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4103 u115 115),(R Z7561 u44 44),(R u65 Z23 65)⟩,⟨Z798,Z4935,Z798,Z798⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5380 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z6842 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,(R Z4359 u91 91),(R Z7751 u28 28),Z247⟩,⟨Z1076,Z5053,Z1076,Z1076⟩,⟨Z2173,(R Z5491 u91 91),Z2173,Z2173⟩,⟨Z3382,(R Z6967 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R Z4707 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R Z5169 u84 84),Z1232,Z1232⟩,⟨Z2441,(R (R Z5744 u102 102) u115 115),Z2441,Z2441⟩,⟨Z3644,Z7120,Z3644,Z3644⟩⟩,⟨⟨(R u93 Z644 93),(R Z4830 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1653 u94 94),Z5276,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2748,(R Z5867 u115 115),Z2748,Z2748⟩,⟨Z3835,Z7301,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4175 u84 84),Z7606,(R u1 Z39 1)⟩,⟨(R u1 Z825 1),(R Z4956 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2007 71),(R Z5399 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),Z6864,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4523 u102 102),Z7790,(R u7 Z306 7)⟩,⟨Z1121,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1121,Z1121⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5607 u102 102),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3434,(R Z6995 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z453,(R Z4747 u76 76),Z453,Z453⟩,⟨(R Z1364 u28 28),(R Z5192 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2484,(R Z5769 u115 115),Z2484,Z2484⟩,⟨Z3675,(R Z7154 u44 44),Z3675,Z3675⟩⟩,⟨⟨Z685,(R Z4865 u76 76),Z685,Z685⟩,⟨(R u65 Z1695 65),Z5296,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,Z6735,Z2826,Z2826⟩,⟨Z3881,Z7383,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,Z7660,(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4988,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2044,(R (R Z5434 u91 91) u107 107),Z2044,Z2044⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6891 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4595 u107 107),Z7824,(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5098 u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2330,(R Z5627 u115 115),Z2330,Z2330⟩,⟨Z3493,(R Z7043 u28 28),Z3493,Z3493⟩⟩,⟨⟨Z496,(R (R Z4768 u76 76) u90 90),Z496,Z496⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5213 u91 91) u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z5801 u107 107),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3737,Z7220,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4894 u76 76) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1770 36),(R (R Z5319 u90 90) u91 91),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2866,Z6764,Z2866,Z2866⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7452 u28 28),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z162,(R Z4303 u90 90),(R Z7723 u44 44),Z162⟩,⟨Z973,(R Z5026 u107 107),Z973,Z973⟩,⟨(R u57 Z2095 57),(R (R Z5464 u91 91) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,Z6926,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),Z4647,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R (R Z5145 u84 84) u102 102),Z1197,Z1197⟩,⟨Z2401,Z5652,Z2401,Z2401⟩,⟨Z3546,Z7075,Z3546,Z3546⟩⟩,⟨⟨(R Z568 u44 44),(R (R Z4792 u76 76) u90 90),(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R u93 Z1582 93),Z5246,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2633,(R Z5831 u115 115),Z2633,Z2633⟩,⟨Z3801,(R Z7268 u44 44),Z3801,Z3801⟩⟩,⟨⟨Z758,(R (R Z4916 u84 84) u115 115),Z758,Z758⟩,⟨Z1871,(R Z5351 u90 90),Z1871,Z1871⟩,⟨(R u116 Z2910 116),Z6807,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4038 u76 76),(R Z7518 u44 44),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4051 u84 84),(R (R Z7527 u28 28) u44 44),(R u1 Z12 1)⟩,⟨Z773,(R Z4921 u90 90),Z773,Z773⟩,⟨Z1897,(R (R (R Z5368 u90 90) u102 102) u115 115),Z1897,Z1897⟩,⟨Z2920,(R Z6814 u44 44),Z2920,Z2920⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4326 u91 91) u102 102),(R Z7736 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R Z996 u28 28) u52 52),Z5033,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),(R Z5472 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z6933,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z365 71),Z4663,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1207,(R (R Z5152 u84 84) u115 115),Z1207,Z1207⟩,⟨Z2412,(R (R Z5723 u102 102) u107 107),Z2412,Z2412⟩,⟨Z3572,Z7084,Z3572,Z3572⟩⟩,⟨⟨Z599,(R (R Z4798 u76 76) u90 90),Z599,Z599⟩,⟨(R u93 Z1595 93),(R (R Z5263 u102 102) u115 115),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 (R u114 Z2703 114) 116),Z5837,(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,⟨Z3818,Z7278,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4127 u84 84) u90 90),(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨(R Z806 u76 76),(R Z4942 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1977,(R (R Z5386 u90 90) u107 107),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6848,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z272,(R Z4434 u107 107),(R (R Z7759 u28 28) u44 44),Z272⟩,⟨Z1088,(R Z5060 u84 84),Z1088,Z1088⟩,⟨(R Z2185 u122 122),(R (R Z5502 u91 91) u115 115),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),Z4726,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5176 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2451,(R Z5750 u102 102),Z2451,Z2451⟩,⟨Z3653,(R Z7130 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z657,(R Z4836 u76 76),Z657,Z657⟩,⟨Z1659,(R Z5283 u107 107),Z1659,Z1659⟩,⟨(R Z2766 u125 125),Z6713,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3858,Z7326,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4184 u84 84),(R Z7614 u44 44),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R Z4962 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),(R (R Z5409 u90 90) u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6874 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4545 u102 102),Z7802,(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5083 u84 84) u90 90) u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2295,Z5614,Z2295,Z2295⟩,⟨Z3445,(R Z7005 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z461,(R (R (R Z4752 u76 76) u84 84) u90 90),Z461,Z461⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5199 u90 90) u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2493,(R Z5780 u115 115),Z2493,Z2493⟩,⟨Z3710,Z7166,Z3710,Z3710⟩⟩,⟨⟨Z696,(R (R (R Z4871 u76 76) u107 107) u115 115),Z696,Z696⟩,⟨(R u65 Z1704 65),(R Z5306 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,Z6741,Z2842,Z2842⟩,⟨(R Z3895 u76 76),Z7427,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4271 u90 90) u102 102),(R Z7691 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z5010 u102 102),Z928,Z928⟩,⟨Z2076,(R Z5440 u91 91),Z2076,Z2076⟩,⟨(R (R Z3258 u125 125) u128 128),Z6896,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4614 u107 107),Z7834,(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5119 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2344 u125 125),(R Z5633 u115 115),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3505,Z7050,Z3505,Z3505⟩⟩,⟨⟨Z514,(R Z4776 u76 76),Z514,Z514⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5220 u91 91),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 (R u114 Z2589 114) 116),(R Z5812 u107 107),(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,⟨Z3757,(R Z7248 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z725 7),(R Z4900 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5325 u90 90) u91 91),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R Z2876 u115 115),(R Z6783 u28 28),(R Z2876 u115 115),(R Z2876 u115 115)⟩,⟨(R Z3998 u76 76),Z7465,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4071,Z7536,(R u1 Z16 1)⟩,⟨Z779,Z4927,Z779,Z779⟩,⟨(R Z1921 u102 102),(R (R Z5372 u90 90) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2940 57),(R Z6829 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4339 u91 91),(R Z7743 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5038,Z1046,Z1046⟩,⟨Z2136,(R (R Z5479 u91 91) u107 107),Z2136,Z2136⟩,⟨Z3355,Z6940,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z369 71),Z4671,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R (R Z5157 u84 84) u107 107),Z1222,Z1222⟩,⟨Z2425,(R Z5730 u102 102),Z2425,Z2425⟩,⟨Z3606,(R Z7097 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4804 u76 76) u91 91) u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1614,(R Z5267 u102 102),Z1614,Z1614⟩,⟨Z2735,Z5848,Z2735,Z2735⟩,⟨Z3826,Z7286,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4146 u84 84) u102 102),(R Z7592 u28 28),(R u65 Z32 65)⟩,⟨(R Z810 u76 76),(R (R Z4947 u90 90) u115 115),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1987 7),(R Z5390 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z6853,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4450 u115 115),(R (R Z7765 u28 28) u44 44),(R Z295 u102 102)⟩,⟨Z1105,(R Z5065 u84 84),Z1105,Z1105⟩,⟨Z2204,(R Z5507 u91 91),Z2204,Z2204⟩,⟨Z3417,(R Z6982 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z428 65),(R Z4734 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5185 u84 84) u115 115),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2463,(R Z5754 u107 107),Z2463,Z2463⟩,⟨Z3663,(R Z7136 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4856 u76 76) u102 102),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u1 Z1674 1),Z5288,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2800 126),Z6724,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3862,Z7347,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4215,(R Z7627 u44 44),(R u65 Z64 65)⟩,⟨Z864,(R Z4980 u102 102),Z864,Z864⟩,⟨(R u71 Z2023 71),(R Z5413 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z3117 116),Z6884,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4555 u107 107),(R Z7812 u44 44),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5618 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3454,(R Z7018 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1484 93),(R Z5204 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2503 u128 128),Z5788,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3716,(R Z7184 u44 44),Z3716,Z3716⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4878 u76 76) u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1714 36),Z5310,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2851,Z6745,Z2851,Z2851⟩,⟨(R Z3931 u102 102),(R Z7440 u44 44),(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4279 u90 90) u107 107),Z7705,(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z5016 u115 115),Z943,Z943⟩,⟨(R Z2080 u102 102),(R (R Z5456 u91 91) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z3263 u125 125),Z6910,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4619 u107 107),(R Z7845 u44 44),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5125 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2377 126),Z5637,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,Z7061,Z3517,Z3517⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4783 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1560,(R Z5238 u107 107),Z1560,Z1560⟩,⟨(R u116 (R u114 Z2602 114) 116),(R Z5816 u107 107),(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,⟨Z3761,(R (R Z7253 u28 28) u44 44),Z3761,Z3761⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4906 u84 84) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1822 36),(R (R Z5343 u90 90) u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6789 u44 44),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4011 u76 76),(R Z7483 u44 44),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4087 u107 107),(R Z7548 u44 44),(R u65 Z20 65)⟩,⟨Z787,(R Z4932 u115 115),Z787,Z787⟩,⟨Z1928,(R (R Z5377 u90 90) u115 115),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z6839 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4351 u91 91) u115 115),(R Z7748 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5048 u115 115),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5486 u91 91),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,(R Z6961 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),(R Z4702 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R (R Z5162 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2430,(R Z5736 u102 102),Z2430,Z2430⟩,⟨Z3616,(R Z7103 u44 44),Z3616,Z3616⟩⟩,⟨⟨Z632,(R (R Z4810 u76 76) u91 91),Z632,Z632⟩,⟨Z1638,Z5273,Z1638,Z1638⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5864 u115 115),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,Z7295,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u84 84),Z7598,(R u1 Z36 1)⟩,⟨(R u1 Z819 1),(R Z4951 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1995 7),(R Z5395 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),(R Z6859 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4463,Z7777,(R u7 Z302 7)⟩,⟨Z1114,(R Z5071 u84 84),Z1114,Z1114⟩,⟨(R Z2212 u44 44),(R Z5601 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3427,(R Z6988 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z440,(R Z4741 u76 76),Z440,Z440⟩,⟨Z1361,(R Z5189 u84 84),Z1361,Z1361⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5761,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3671,Z7147,Z3671,Z3671⟩⟩,⟨⟨Z680,(R Z4861 u76 76),Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5293 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2813 126),Z6732,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3868,Z7365,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4235 u115 115),(R Z7647 u28 28),(R u65 Z68 65)⟩,⟨(R Z887 u50 50),Z4984,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u36 Z2041 36),(R Z5417 u90 90),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3211,Z6888,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z325 71),(R Z4590 u107 107),(R Z7819 u44 44),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5094 u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2323,(R Z5623 u107 107),Z2323,Z2323⟩,⟨Z3472,Z7026,Z3472,Z3472⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4765 u76 76) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5209 u91 91),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2507,(R Z5795 u107 107),Z2507,Z2507⟩,⟨Z3724,Z7208,Z3724,Z3724⟩⟩,⟨⟨(R u7 Z710 7),(R Z4886 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5316 u90 90) u91 91) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2859,Z6757,Z2859,Z2859⟩,⟨(R Z3974 u76 76),(R Z7448 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4298 u90 90),Z7712,(R u36 Z159 36)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),Z5020,(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨(R u57 Z2086 57),(R (R Z5461 u91 91) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,Z6920,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z341 7),Z4639,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1187,(R (R Z5140 u84 84) u102 102),Z1187,Z1187⟩,⟨(R u126 Z2390 126),(R Z5646 u115 115),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3525,Z7069,Z3525,Z3525⟩⟩,⟨⟨Z548,(R (R Z4789 u76 76) u90 90),Z548,Z548⟩,⟨Z1578,Z5243,Z1578,Z1578⟩,⟨Z2629,Z5822,Z2629,Z2629⟩,⟨Z3786,(R Z7261 u44 44),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4912 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5348 u90 90),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6799,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4022 u76 76),(R Z7502 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4107,(R Z7568 u28 28),(R u65 Z24 65)⟩,⟨Z799,Z4936,Z799,Z799⟩,⟨(R Z1946 u46 46),(R Z5381 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2957 121),(R Z6843 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R Z4362 u91 91),(R Z7753 u28 28),Z267⟩,⟨Z1077,Z5054,Z1077,Z1077⟩,⟨Z2175,(R Z5492 u91 91),Z2175,Z2175⟩,⟨Z3384,Z6968,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z401 1),Z4715,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1233 u84 84),(R Z5170 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2443,(R (R Z5745 u102 102) u115 115),Z2443,Z2443⟩,⟨Z3645,Z7121,Z3645,Z3645⟩⟩,⟨⟨Z647,(R Z4831 u76 76),Z647,Z647⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5277 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2749,(R Z5868 u115 115),Z2749,Z2749⟩,⟨Z3837,Z7302,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u84 84),Z7607,(R u1 Z40 1)⟩,⟨(R u1 Z827 1),(R (R Z4957 u91 91) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2010 71),(R Z5400 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3045 121),(R Z6865 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4526 u102 102),Z7795,(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),(R (R Z5078 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5608 u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3437,(R Z6996 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z454,(R Z4748 u76 76),Z454,Z454⟩,⟨(R Z1365 u28 28),(R (R Z5193 u90 90) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2485,Z5770,Z2485,Z2485⟩,⟨Z3677,Z7155,Z3677,Z3677⟩⟩,⟨⟨Z687,(R Z4866 u76 76),Z687,Z687⟩,⟨(R u65 Z1698 65),Z5297,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2827,Z6737,Z2827,Z2827⟩,⟨Z3882,Z7404,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z88,Z4251,Z7662,Z88⟩,⟨Z919,Z4989,Z919,Z919⟩,⟨(R u36 Z2047 36),(R Z5435 u91 91),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6892,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4602 u107 107) u115 115),Z7826,(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R Z5099 u84 84) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,Z5628,Z2334,Z2334⟩,⟨Z3498,Z7045,Z3498,Z3498⟩⟩,⟨⟨Z497,(R Z4771 u76 76),Z497,Z497⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5214 u91 91),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z5807 u107 107) u115 115),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3738,(R Z7223 u44 44),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4895 u76 76) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1771 36),(R (R Z5320 u90 90) u91 91),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2872 u115 115),(R Z6769 u28 28),(R Z2872 u115 115),(R Z2872 u115 115)⟩,⟨(R Z3982 u76 76),Z7454,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4307 u90 90),Z7726,(R (R Z188 u76 76) u84 84)⟩,⟨Z976,(R Z5027 u107 107),Z976,Z976⟩,⟨(R u57 Z2097 57),(R Z5465 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3333,Z6927,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z361 71),(R Z4654 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1200,(R (R Z5146 u84 84) u102 102),Z1200,Z1200⟩,⟨Z2402,(R Z5710 u102 102),Z2402,Z2402⟩,⟨Z3547,Z7077,Z3547,Z3547⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4794 u76 76) u90 90) u115 115),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u93 Z1583 93),(R Z5258 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2634 u52 52),Z5833,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3803,Z7269,Z3803,Z3803⟩⟩,⟨⟨Z761,(R Z4917 u84 84),Z761,Z761⟩,⟨Z1879,(R (R Z5363 u90 90) u102 102),Z1879,Z1879⟩,⟨(R u116 Z2911 116),(R Z6808 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z4042 u76 76),(R Z7523 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33459 ok33459)
