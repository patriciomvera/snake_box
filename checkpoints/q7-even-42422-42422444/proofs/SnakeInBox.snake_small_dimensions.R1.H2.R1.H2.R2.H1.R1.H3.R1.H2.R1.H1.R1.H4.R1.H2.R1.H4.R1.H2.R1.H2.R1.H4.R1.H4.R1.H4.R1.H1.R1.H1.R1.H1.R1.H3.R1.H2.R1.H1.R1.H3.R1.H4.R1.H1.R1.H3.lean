import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s20824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008906378532306998) (lf 57349) (lf 57349)) (node (lf 483357) (lf 7674476113383164837896) (lf 483357) (lf 483357)) (lf 199018785882154) (lf 16107044875)) (node (node (lf 112161730035853) (lf 137997836304392) (lf 112161730035853) (lf 112161730035853)) (node (lf 14564237449) (lf 972858889278242836) (lf 14564237449) (lf 14564237449)) (lf 16577781943) (lf 117654858416152)) (node (node (lf 11208532131) (lf 16844832790) (lf 11208532131) (lf 11208532131)) (node (lf 14295916739) (lf 972878685722574886) (lf 14295916739) (lf 14295916739)) (lf 3309863) (lf 1117009263874179112)) (node (node (lf 130304007577741) (lf 1130512369530224682) (lf 130304007577741) (lf 130304007577741)) (lf 14832803997) (lf 3375461) (lf 123158187999296))) (node (node (node (lf 106663500726404) (lf 7896161332227578953792) (lf 106663500726404) (lf 106663500726404)) (node (lf 1597507) (lf 74770951618568) (lf 1597507) (lf 1597507)) (lf 202317723467824) (lf 131948912263179)) (node (node (lf 115460667506835) (lf 1103496267042521096) (lf 115460667506835) (lf 115460667506835)) (node (lf 1663170) (lf 972878684514615316) (lf 1663170) (lf 1663170)) (lf 1941725) (lf 112160655638556)) (node (node (lf 125905692565667) (lf 16844832794) (lf 125905692565667) (lf 125905692565667)) (node (lf 9003002017000365523092) (lf 108863999950918) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244351) (lf 126455380754476)) (node (node (lf 62125695672361) (lf 1130522265537675312) (lf 62125695672361) (lf 62125695672361)) (lf 15101305049) (lf 3375473) (lf 14227816532))) (node (node (node (lf 11074117765) (lf 8265105231896812109908) (lf 11074117765) (lf 11074117765)) (node (lf 14295867589) (lf 101164197330952) (lf 14295867589) (lf 14295867589)) (lf 2007267) (lf 12214255640)) (node (node (lf 10256632912558071889926) (lf 137998105034764) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 121510062301325) (lf 114361557975062) (lf 121510062301325) (lf 121510062301325)) (lf 3260681) (lf 8486340029205837201436)) (node (node (lf 12215181474) (lf 137999715647524) (lf 12215181474) (lf 12215181474)) (lf 53332287348821) (lf 3375437) (lf 8412679162496524402732)) (node (node (lf 12282388643) (lf 16846274744) (lf 12282388643) (lf 12282388643)) (lf 195719848542276) (lf 3219847) (lf 15435874394))) (node (node (node (lf 106507) (lf 9150611998930776129622) (lf 106507) (lf 106507)) (node (lf 98531217821735768159698950) (lf 7674512144379207122956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007253) (lf 102261695397912)) (node (node (lf 1946329101) (lf 134702523645972) (lf 1946329101) (lf 1946329101)) (node (lf 1712209) (lf 7674638258362913259556) (lf 1712209) (lf 1712209)) (lf 3227925) (lf 15435874344)) (node (node (lf 102266125508770) (lf 1103489671985922086) (lf 102266125508770) (lf 102266125508770)) (lf 15101272279) (lf 3277145) (lf 136351656640566)) (node (node (lf 136902151184567) (lf 134706147934278) (lf 136902151184567) (lf 136902151184567)) (lf 135805726941383) (lf 11543085067) (lf 16107044970)))) (node (node (node (node (lf 548869) (lf 7896071256936496496698) (lf 548869) (lf 548869)) (node (lf 35738356244535) (lf 6124985639985762959368) (lf 35738356244535) (lf 35738356244535)) (lf 16175177901) (lf 1026922976333217799)) (node (node (lf 1140957193) (lf 1103475376321282056) (lf 1140957193) (lf 1140957193)) (node (lf 1712265) (lf 6125057704176870785044) (lf 1712265) (lf 1712265)) (lf 206716307161176) (lf 1026943867054456856)) (node (node (lf 11476983971) (lf 138002265882646) (lf 11476983971) (lf 11476983971)) (node (lf 48933972254741) (lf 972868785286086694) (lf 48933972254741) (lf 48933972254741)) (lf 3522857) (lf 1117010363385823272)) (node (node (lf 1062944631225090188) (lf 138004682588202) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332690034767) (lf 3506533) (lf 131954281152576))) (node (node (node (lf 2483101701) (lf 8855401031261475225664) (lf 2483101701) (lf 2483101701)) (node (lf 13624713411) (lf 972852292208508936) (lf 13624713411) (lf 13624713411)) (lf 16175194289) (lf 94560953106456)) (node (node (lf 46731190509573) (lf 137997836861448) (lf 46731190509573) (lf 46731190509573)) (node (lf 42336231399437) (lf 1071975468502810644) (lf 42336231399437) (lf 42336231399437)) (lf 210014640521278) (lf 123155772080156)) (node (node (lf 125355399856260) (lf 138002668584986) (lf 125355399856260) (lf 125355399856260)) (node (lf 52232775720983) (lf 118759604600920) (lf 52232775720983) (lf 52232775720983)) (lf 3547567) (lf 7527109346167288709164)) (node (node (lf 91880723694654925561987088) (lf 16443179070) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1859683) (lf 3482023) (lf 14227947604))) (node (node (node (lf 13221798021) (lf 8412724220483030745172) (lf 13221798021) (lf 13221798021)) (node (lf 14295801989) (lf 1071975467697504264) (lf 14295801989) (lf 14295801989)) (lf 2023651) (lf 14227767320)) (node (node (lf 13745439023113) (lf 1103496267310956556) (lf 13745439023113) (lf 13745439023113)) (node (lf 8707854109071898132676) (lf 118753161887766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195149) (lf 864785690750451752)) (node (node (lf 126456052375714) (lf 1103496268921569316) (lf 126456052375714) (lf 126456052375714)) (lf 53332287348761) (lf 3211601) (lf 8855473077860397006892)) (node (node (lf 1499191) (lf 138002668585022) (lf 1499191) (lf 1499191)) (lf 130307497435301) (lf 3408255) (lf 125359358771296))) (node (node (node (lf 1155085) (lf 123152416637018) (lf 1155085) (lf 1155085)) (node (lf 14564253893) (lf 909804095509053452) (lf 14564253893) (lf 14564253893)) (lf 8121147479) (lf 1080969471201902616)) (node (node (lf 121506572181645) (lf 1103500665894404116) (lf 121506572181645) (lf 121506572181645)) (node (lf 12396716465226540220432) (lf 972878685588357156) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293463) (lf 837769590141796392)) (node (node (lf 3288703019) (lf 1130514568285077542) (lf 3288703019) (lf 3288703019)) (lf 16711885013) (lf 3440987) (lf 117660227125306)) (node (node (lf 136352328261814) (lf 134706147967050) (lf 136352328261814) (lf 136352328261814)) (lf 16711999717) (lf 12885426187) (lf 7896044233139708969014)))) (node (node (node (node (lf 548899) (lf 918836585679126586) (lf 548899) (lf 548899)) (node (lf 4228341815) (lf 7969660047360073564168) (lf 4228341815) (lf 4228341815)) (lf 16108085478) (lf 1080969471201902603)) (node (node (lf 5435957257) (lf 134702523547656) (lf 5435957257) (lf 5435957257)) (node (lf 58829979623499) (lf 7231871355800711905300) (lf 58829979623499) (lf 58829979623499)) (lf 16712130745) (lf 10469310492)) (node (node (lf 15235113123) (lf 16845094934) (lf 15235113123) (lf 15235113123)) (node (lf 119311307530389) (lf 972874282844225584) (lf 119311307530389) (lf 119311307530389)) (lf 3178801) (lf 102266124582956)) (node (node (lf 4228259887) (lf 1130511270421233712) (lf 4228259887) (lf 4228259887)) (lf 6376087639) (lf 3424615) (lf 13690945612))) (node (node (node (lf 4630618117) (lf 1035933474257322048) (lf 4630618117) (lf 4630618117)) (node (lf 1613893) (lf 828753600028393480) (lf 1613893) (lf 1613893)) (lf 1085498367919390896) (lf 11543085080)) (node (node (lf 117108525670533) (lf 137998104739852) (lf 117108525670533) (lf 117108525670533)) (node (lf 114912724082885) (lf 90166262005782) (lf 114912724082885) (lf 114912724082885)) (lf 3318163) (lf 131951865233436)) (node (node (lf 56628003282983) (lf 1103473179177041956) (lf 56628003282983) (lf 56628003282983)) (node (lf 103367511432038939215151126) (lf 130855037812804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3342661) (lf 864785692495446060)) (node (node (lf 132504104607917) (lf 134703731900490) (lf 132504104607917) (lf 132504104607917)) (lf 6913024067) (lf 3252619) (lf 123159664394326))) (node (node (node (lf 319495) (lf 1026938369496268886) (lf 319495) (lf 319495)) (node (lf 125907840311429) (lf 6051198665889813790732) (lf 125907840311429) (lf 125907840311429)) (lf 2056403) (lf 15301640216)) (node (node (lf 50031738724379) (lf 134700106694676) (lf 50031738724379) (lf 50031738724379)) (node (lf 8707854107422429315212) (lf 118753564753942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3162383) (lf 12482723880)) (node (node (lf 26940786647049) (lf 138004682539044) (lf 26940786647049) (lf 26940786647049)) (lf 66526426865689) (lf 3391829) (lf 116560447045686)) (node (node (lf 11437512784544503578646) (lf 1103490773510832196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1612353544697692198) (lf 3539327) (lf 136354475212896))) (node (node (node (lf 81000834017446539126980612) (lf 131948912394330) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1712327) (lf 882806691430170636) (lf 1712327) (lf 1712327)) (lf 974903) (lf 1026937269984591896)) (node (node (lf 1843393) (lf 16844537878) (lf 1843393) (lf 1843393)) (node (lf 132506252353741) (lf 828755801064947750) (lf 132506252353741) (lf 132506252353741)) (lf 3244315) (lf 1008906378532012072)) (node (node (lf 3288703013) (lf 134706147672102) (lf 3288703013) (lf 3288703013)) (lf 52232909840411) (lf 3318163) (lf 126456320278586)) (node (node (lf 4228341787) (lf 138004682899536) (lf 4228341787) (lf 4228341787)) (lf 2040039) (lf 14362001419) (lf 7822284278442500816950)))) (node (node (node (node (lf 1597573) (lf 8412679170193105797178) (lf 1597573) (lf 1597573)) (node (lf 1581121) (lf 738665108095549448) (lf 1581121) (lf 1581121)) (lf 1958118) (lf 112157300195339)) (node (node (lf 1812111379) (lf 1103490769484300296) (lf 1812111379) (lf 1812111379)) (node (lf 13691871426) (lf 1071947980711706644) (lf 13691871426) (lf 13691871426)) (lf 2056429) (lf 8412490002516081475612)) (node (node (lf 55528357437477) (lf 138000118136858) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311307415701) (lf 15973417022) (lf 119311307415701) (lf 119311307415701)) (lf 3359031) (lf 117659287601196)) (node (node (lf 1450033) (lf 1130514568956166192) (lf 1450033) (lf 1450033)) (lf 1585320401457315920) (lf 3441003) (lf 13691076684))) (node (node (node (lf 10000343173) (lf 8855473088855513284672) (lf 10000343173) (lf 10000343173)) (node (lf 11953940561512599404548) (lf 7969786148149640167432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 811059) (lf 94564040146968)) (node (node (lf 116558232961156) (lf 1130496974353940492) (lf 116558232961156) (lf 116558232961156)) (node (lf 112713566560397) (lf 972870983906312214) (lf 112713566560397) (lf 112713566560397)) (lf 3383707) (lf 7896026204447548293148)) (node (node (lf 88859811120682653817520134) (lf 1130500274499485732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1108004270019068102) (lf 130855172030534) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3260743) (lf 7896161321232462676012)) (node (node (lf 131954281685164) (lf 138003206307928) (lf 131954281685164) (lf 131954281685164)) (lf 15504007363) (lf 3449251) (lf 131955757547606))) (node (node (node (lf 9739988966106397196292) (lf 8412724221582542372950) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12027664488512300269574) (lf 828743704692031500) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1728691) (lf 16643981336)) (node (node (lf 10404369013426299748362) (lf 1103473178103300116) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 6376005711) (lf 114361557975066) (lf 6376005711) (lf 6376005711)) (lf 3293455) (lf 14362001448)) (node (node (lf 90067113590792198824411146) (lf 1130500274633703462) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12691900407449987498008) (lf 3359063) (lf 125356540198966)) (node (node (lf 135252279746738) (lf 1130517868967493702) (lf 135252279746738) (lf 135252279746738)) (lf 16040911047) (lf 327687) (lf 136354743648356))) (node (node (node (lf 112711552966797) (lf 1103463281693196296) (lf 112711552966797) (lf 112711552966797)) (node (lf 1630345) (lf 738671705165316116) (lf 1630345) (lf 1630345)) (lf 16712130791) (lf 1117009263874179096)) (node (node (lf 2617548835) (lf 138000118136854) (lf 2617548835) (lf 2617548835)) (node (lf 5839167571) (lf 882806693175001126) (lf 5839167571) (lf 5839167571)) (lf 3309861) (lf 112156226453544)) (node (node (lf 130304007577771) (lf 134702523826218) (lf 130304007577771) (lf 130304007577771)) (lf 15101305045) (lf 3440993) (lf 112163071557696)) (node (node (lf 16778748074) (lf 138004682965080) (lf 16778748074) (lf 16778748074)) (lf 2040049) (lf 15301640203) (lf 8412580088802280210486))))) (node (node (node (node (node (lf 90117) (lf 8412724203990356328502) (lf 90117) (lf 90117)) (node (lf 532525) (lf 666607513118081032) (lf 532525) (lf 532525)) (lf 1630361895557480490) (lf 16643981323)) (node (node (lf 918828892453707908) (lf 1103472077786349576) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1613961) (lf 130851815997460) (lf 1613961) (lf 1613961)) (lf 16577650871) (lf 1080981565829988376)) (node (node (lf 11476967587) (lf 134703328296982) (lf 11476967587) (lf 11476967587)) (node (lf 14295916691) (lf 101166210596902) (lf 14295916691) (lf 14295916691)) (lf 3326247) (lf 117653784674344)) (node (node (lf 792728653582860428) (lf 1130514568553513002) (lf 792728653582860428) (lf 792728653582860428)) (lf 14832738461) (lf 3391845) (lf 125357211287616))) (node (node (node (lf 1089541) (lf 9150539929242110165056) (lf 1089541) (lf 1089541)) (node (lf 4765294659) (lf 972852292208476168) (lf 4765294659) (lf 4765294659)) (lf 202317723467824) (lf 1080987063388209163)) (node (node (lf 1220629) (lf 1130517864806744072) (lf 1220629) (lf 1220629)) (node (lf 1679437) (lf 101165002637332) (lf 1679437) (lf 1679437)) (lf 137455329968348) (lf 116558702215196)) (node (node (lf 125905692565637) (lf 138001863180314) (lf 125905692565637) (lf 125905692565637)) (node (lf 9003002018649834291348) (lf 936859785516154954) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277119) (lf 11543593004)) (node (node (lf 62126769446957) (lf 138000521216048) (lf 62126769446957) (lf 62126769446957)) (lf 15101305041) (lf 3408241) (lf 123159530176596))) (node (node (node (lf 13221601413) (lf 8486466160781729382484) (lf 13221601413) (lf 13221601413)) (node (lf 15369609413) (lf 130854232850440) (lf 15369609413) (lf 15369609413)) (lf 2007251) (lf 12482723864)) (node (node (lf 10256777027746147745798) (lf 1130511268005314572) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 130306155323533) (lf 118759604551702) (lf 130306155323533) (lf 130306155323533)) (lf 3293449) (lf 8412679153700431380508)) (node (node (lf 15436406946) (lf 1103489671851704356) (lf 15436406946) (lf 15436406946)) (lf 66526426882133) (lf 3457357) (lf 8855401020266358947884)) (node (node (lf 12282388627) (lf 138001863180350) (lf 12282388627) (lf 12282388627)) (lf 195719848542244) (lf 3416479) (lf 868442))) (node (node (node (lf 221195) (lf 9150621006130030886998) (lf 221195) (lf 221195)) (node (lf 15503909063) (lf 7969660049559096819724) (lf 15503909063) (lf 15503909063)) (lf 2023543) (lf 954868679756480536)) (node (node (lf 10537312397) (lf 138001058529300) (lf 10537312397) (lf 10537312397)) (node (lf 62128917192781) (lf 7969786163542802956324) (lf 62128917192781) (lf 62128917192781)) (lf 3162391) (lf 868392)) (node (node (lf 12483649698) (lf 1103490771497566246) (lf 12483649698) (lf 12483649698)) (lf 16711885015) (lf 3342681) (lf 105565599039546)) (node (node (lf 12886417590) (lf 138004682817606) (lf 12886417590) (lf 12886417590)) (lf 131407143297191) (lf 837764092583575559) (lf 16643981418)))) (node (node (node (node (lf 286727) (lf 864793389076840506) (lf 286727) (lf 286727)) (node (lf 4362592315) (lf 6272559592575707807752) (lf 4362592315) (lf 4362592315)) (lf 15906676941) (lf 1080966172666970123)) (node (node (lf 3288473613) (lf 1130496974085505032) (lf 3288473613) (lf 3288473613)) (node (lf 1777801) (lf 6493992585651732906004) (lf 1777801) (lf 1777801)) (lf 25233924214) (lf 123152416636952)) (node (node (lf 12013854883) (lf 138002668584982) (lf 12013854883) (lf 12013854883)) (node (lf 1531272257522516036) (lf 130853024546854) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195179) (lf 123151745499176)) (node (node (lf 1062946280693858444) (lf 134702523875376) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510338139) (lf 3539301) (lf 136352327729216))) (node (node (node (lf 4630585349) (lf 9150548936441364922432) (lf 4630585349) (lf 4630585349)) (node (lf 13624729795) (lf 828752500516749320) (lf 13624729795) (lf 13624729795)) (lf 132507191877809) (lf 327704)) (node (node (lf 10182728842672787832836) (lf 134706147426312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 44535388872717) (lf 130851816587284) (lf 44535388872717) (lf 44535388872717)) (lf 3162371) (lf 125354795368476)) (node (node (lf 1026915284114751620) (lf 138003205521434) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 65426915254343) (lf 130856380727384) (lf 65426915254343) (lf 65426915254343)) (lf 3178821) (lf 837764094731173932)) (node (node (lf 91882494582086001678942224) (lf 16845832254) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6913040483) (lf 3359091) (lf 131955623329876))) (node (node (node (lf 7231862348606289805445) (lf 8486511196778003169364) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369543813) (lf 130851011280904) (lf 15369543813) (lf 15369543813)) (lf 2023635) (lf 14362001432)) (node (node (lf 48929945346069) (lf 137998105296908) (lf 48929945346069) (lf 48929945346069)) (node (lf 8117504253868195217548) (lf 972885277557686294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3244301) (lf 963864884028997672)) (node (node (lf 26940786663461) (lf 1103500666968145956) (lf 26940786663461) (lf 26940786663461)) (lf 66526426882073) (lf 3244369) (lf 102266795671606)) (node (node (lf 34638307680295) (lf 138003205521470) (lf 34638307680295) (lf 34638307680295)) (lf 9003074083391570215076) (lf 3441023) (lf 126458870415456))) (node (node (node (lf 42334217805837) (lf 1080987063388209242) (lf 42334217805837) (lf 42334217805837)) (node (lf 1630405) (lf 738667311011233804) (lf 1630405) (lf 1630405)) (lf 8121147447) (lf 1116998268757737496)) (node (node (lf 120956816359564) (lf 134700107284500) (lf 120956816359564) (lf 120956816359564)) (node (lf 12396716473473078771728) (lf 101166076379172) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3326231) (lf 864791188308672552)) (node (node (lf 26941055131661) (lf 1103496269055787046) (lf 26941055131661) (lf 26941055131661)) (lf 16711950553) (lf 3473755) (lf 12482986042)) (node (node (lf 16644571321) (lf 138004682850378) (lf 16644571321) (lf 16644571321)) (lf 1892581) (lf 13690830855) (lf 837769592289312822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896161328929044070458) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228341807) (lf 666607517949919240) (lf 4228341807) (lf 4228341807)) (lf 16108085478) (lf 112156226453515)) (node (node (lf 5436219409) (lf 138001058430984) (lf 5436219409) (lf 5436219409)) (node (lf 58829979639883) (lf 7305658332095684329492) (lf 58829979639883) (lf 58829979639883)) (lf 16711884985) (lf 94568469331996)) (node (node (lf 8338730055520019054755) (lf 16846274582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510330785989) (lf 1071975470381858864) (lf 121510330785989) (lf 121510330785989)) (lf 3211569) (lf 105564659515436)) (node (node (lf 3154468903) (lf 1103490772168654896) (lf 3154468903) (lf 3154468903)) (lf 12913153249393756520526) (lf 3457383) (lf 123158993305676))) (node (node (node (lf 4630683653) (lf 105560230543424) (lf 4630683653) (lf 4630683653)) (node (lf 55531042086981) (lf 7969741112153366380552) (lf 55531042086981) (lf 55531042086981)) (lf 974947) (lf 864785690750451736)) (node (node (lf 85771907383428) (lf 1130493675819008012) (lf 85771907383428) (lf 85771907383428)) (node (lf 121510062301387) (lf 792724797103849494) (lf 121510062301387) (lf 121510062301387)) (lf 3449251) (lf 136349911810076)) (node (node (lf 56628540153895) (lf 1130494776941264932) (lf 56628540153895) (lf 56628540153895)) (node (lf 1108004270019068102) (lf 7674755370644922777670) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162439) (lf 8486367059599694495788)) (node (node (lf 12886352044) (lf 134704134553680) (lf 12886352044) (lf 12886352044)) (lf 6913024035) (lf 3375481) (lf 125358687682646))) (node (node (node (lf 581639) (lf 1035945568885227606) (lf 581639) (lf 581639)) (node (lf 125908377182341) (lf 6124985642184786214924) (lf 125908377182341) (lf 125908377182341)) (lf 2056371) (lf 15435874328)) (node (node (lf 10404224881745549475850) (lf 137998641578004) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8707854109071898083468) (lf 130856379940886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3211535) (lf 12885426216)) (node (node (lf 1333091880732508196) (lf 1103475378334548006) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 66526963769369) (lf 3424597) (lf 117659958689846)) (node (node (lf 101717107957927) (lf 1103500669115629636) (lf 101717107957927) (lf 101717107957927)) (lf 16040911075) (lf 196615) (lf 126459138850916))) (node (node (node (lf 95118293049477) (lf 8855464099248444571744) (lf 95118293049477) (lf 95118293049477)) (node (lf 14027382921) (lf 909828289194442764) (lf 14027382921) (lf 14027382921)) (lf 7986798679) (lf 1035944469373550616)) (node (node (lf 15101075613) (lf 137999715434518) (lf 15101075613) (lf 15101075613)) (node (lf 16175079633) (lf 828759099599880230) (lf 16175079633) (lf 16175079633)) (lf 3293467) (lf 102260621656104)) (node (node (lf 26941055082509) (lf 138004682555430) (lf 26941055082509) (lf 26941055082509)) (lf 1558297154224275530) (lf 3342687) (lf 12483117114)) (node (node (lf 34638576115755) (lf 134704670687320) (lf 34638576115755) (lf 34638576115755)) (lf 16712081637) (lf 737291) (lf 7896071254737473241142)))) (node (node (node (node (lf 1335443) (lf 1008908577555562554) (lf 1335443) (lf 1335443)) (node (lf 4362592305) (lf 747672307484508168) (lf 4362592305) (lf 4362592305)) (lf 1974385) (lf 116555346771979)) (node (node (lf 1812127763) (lf 1130512367248523272) (lf 1812127763) (lf 1812127763)) (node (lf 13691871426) (lf 7969759133148945661972) (lf 13691871426) (lf 13691871426)) (lf 2056413) (lf 100066027552796)) (node (node (lf 10773096719422698307588) (lf 138000520839194) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9003002018649834406084) (lf 909834889216999492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3424567) (lf 11543461932)) (node (node (lf 62125695688745) (lf 1103496269726875696) (lf 62125695688745) (lf 62125695688745)) (lf 193520556818520) (lf 3457387) (lf 131955086458956))) (node (node (node (lf 11074084997) (lf 8412679180088710447180) (lf 11074084997) (lf 11074084997)) (node (lf 14295802051) (lf 101164197068808) (lf 14295802051) (lf 14295802051)) (lf 1666396739890462770) (lf 1008900880973791256)) (node (node (lf 954848892909928580) (lf 1103478675124649996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 121509793849485) (lf 972874282441244694) (lf 121509793849485) (lf 121509793849485)) (lf 3178761) (lf 8264961085922410414108)) (node (node (lf 88859811120685952419553286) (lf 134702523777060) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 135254427492550) (lf 936859779476357194) (lf 135254427492550) (lf 135254427492550)) (lf 3293511) (lf 8265096202707324796972)) (node (node (lf 1466419) (lf 16443179102) (lf 1466419) (lf 1466419)) (lf 15504007331) (lf 3473785) (lf 136353804124246))) (node (node (node (lf 9740061023700435124228) (lf 8486511197877514797142) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12027736546106338197510) (lf 666609714825691148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9224480056518695862450) (lf 954865381221548056)) (node (node (lf 1286173) (lf 1130496974890811412) (lf 1286173) (lf 1286173)) (node (lf 5302214727) (lf 828753601907441700) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 737320)) (node (node (lf 102815948431523) (lf 134702523793446) (lf 102815948431523) (lf 102815948431523)) (lf 123709622509781) (lf 3408215) (lf 126456051843126)) (node (node (lf 1107986675685277862) (lf 1103500669249847366) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16040911015) (lf 327691) (lf 15435907174))) (node (node (node (lf 94568470126724) (lf 1130484879457419272) (lf 94568470126724) (lf 94568470126724)) (node (lf 1712325) (lf 747678904554274836) (lf 1712325) (lf 1712325)) (lf 16712130775) (lf 117653784674328)) (node (node (lf 2885984291) (lf 138000520839190) (lf 2885984291) (lf 2885984291)) (node (lf 6107603027) (lf 891813892429758502) (lf 6107603027) (lf 6107603027)) (lf 3162407) (lf 1026932871938015272)) (node (node (lf 95119232770189) (lf 138001058709546) (lf 95119232770189) (lf 95119232770189)) (lf 15101305037) (lf 3473761) (lf 116561118134336)) (node (node (lf 137451504287914) (lf 16846274654) (lf 137451504287914) (lf 137451504287914)) (lf 136355549855972) (lf 15435874315) (lf 8265105215404137693238))))) (node (node (node (node (node (lf 155653) (lf 8486511180285328752694) (lf 155653) (lf 155653)) (node (lf 532509) (lf 666607513386516488) (lf 532509) (lf 532509)) (lf 16175177957) (lf 864791188308672523)) (node (node (lf 647215) (lf 1103473177297993736) (lf 647215) (lf 647215)) (node (lf 1777873) (lf 747678904554307604) (lf 1777873) (lf 1777873)) (lf 1117028512710705334) (lf 1117010363385823256)) (node (node (lf 12013838499) (lf 134703462531094) (lf 12013838499) (lf 12013838499)) (node (lf 963886882651390098) (lf 130854233096230) (lf 963886882651390098) (lf 963886882651390098)) (lf 3408169) (lf 1008923970718318632)) (node (node (lf 1062946280693907620) (lf 1130517867088445482) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1008927826794610844) (lf 3424613) (lf 126456722931776))) (node (node (node (lf 872488965) (lf 8412679173491640680512) (lf 872488965) (lf 872488965)) (node (lf 5033730115) (lf 130851010691080) (lf 5033730115) (lf 5033730115)) (lf 132507192107185) (lf 10469212184)) (node (node (lf 46731190509587) (lf 1103500665089097736) (lf 46731190509587) (lf 46731190509587)) (node (lf 44535388921925) (lf 972858889278570516) (lf 44535388921925) (lf 44535388921925)) (lf 25636552798) (lf 117658213859356)) (node (node (lf 94569074278532) (lf 138001997414426) (lf 94569074278532) (lf 94569074278532)) (node (lf 1761367) (lf 972891881070067792) (lf 1761367) (lf 1761367)) (lf 3309887) (lf 131952938975276)) (node (node (lf 62126769446953) (lf 134706147754032) (lf 62126769446953) (lf 62126769446953)) (lf 15101272273) (lf 3441009) (lf 125358553464916))) (node (node (node (lf 11074183301) (lf 8855401042256591503444) (lf 11074183301) (lf 11074183301)) (node (lf 13758931077) (lf 972852292208803848) (lf 13758931077) (lf 13758931077)) (lf 2007219) (lf 12885426200)) (node (node (lf 10256777044238889312262) (lf 1103490769752735756) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 121509793800333) (lf 12348801046) (lf 121509793800333) (lf 121509793800333)) (lf 3326217) (lf 11543085096)) (node (node (lf 126456052375714) (lf 1103490771363348516) (lf 126456052375714) (lf 126456052375714)) (lf 48934106603545) (lf 3490125) (lf 9150548925446248644652)) (node (node (lf 12550824099) (lf 138001997414462) (lf 12550824099) (lf 12550824099)) (lf 195719848296484) (lf 3359103) (lf 16107044954))) (node (node (node (lf 352267) (lf 1026943867054456922) (lf 352267) (lf 352267)) (node (lf 126458200121538) (lf 666609716973174796) (lf 126458200121538) (lf 126458200121538)) (lf 991351) (lf 963875879145439256)) (node (node (lf 14832345237) (lf 137998641905684) (lf 14832345237) (lf 14832345237)) (node (lf 62127843418129) (lf 792723700679311396) (lf 62127843418129) (lf 62127843418129)) (lf 3227927) (lf 16107044904)) (node (node (lf 1417261) (lf 1130512369261789222) (lf 1417261) (lf 1417261)) (lf 15101272277) (lf 3359067) (lf 112162668904506)) (node (node (lf 136352328261814) (lf 1103496271471706186) (lf 136352328261814) (lf 136352328261814)) (lf 9076870067985174806694) (lf 12482723851) (lf 136355548954736)))) (node (node (node (node (lf 286739) (lf 8265006138411358617658) (lf 286739) (lf 286739)) (node (lf 4362592311) (lf 6493920521460625080328) (lf 4362592311) (lf 4362592311)) (lf 15906676909) (lf 105559156588551)) (node (node (lf 5435957261) (lf 1103478674856214536) (lf 5435957261) (lf 5435957261)) (node (lf 972891882010476680) (lf 6494001592850987663380) (lf 972891882010476680) (lf 972891882010476680)) (lf 206716307161176) (lf 1080987063388209176)) (node (node (lf 15235080355) (lf 134704670638102) (lf 15235080355) (lf 15235080355)) (node (lf 1531272257522515988) (lf 936849889374634032) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260715) (lf 1117015860944044072)) (node (node (lf 3288719403) (lf 138000520953904) (lf 3288719403) (lf 3288719403)) (lf 6510338135) (lf 3359079) (lf 116561923440716))) (node (node (node (lf 1409392645) (lf 1008911876090445888) (lf 1409392645) (lf 1409392645)) (node (lf 14161633475) (lf 7969732104954111623176) (lf 14161633475) (lf 14161633475)) (lf 16175177937) (lf 105557411561496)) (node (node (lf 83418980732527781374738436) (lf 138004682309640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1495239061920104460) (lf 747687700647411734) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3187075) (lf 126454307012636)) (node (node (lf 125355869642884) (lf 16845094938) (lf 125355869642884) (lf 125355869642884)) (node (lf 48934106488855) (lf 15973417054) (lf 48934106488855) (lf 48934106488855)) (lf 3195205) (lf 837764095804915756)) (node (node (lf 91882494649641645491191824) (lf 134703329247300) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7181475939) (lf 3391859) (lf 136353669906516))) (node (node (node (lf 73735) (lf 8855446078252865290324) (lf 73735) (lf 73735)) (node (lf 125908377247941) (lf 666609712141336588) (lf 125908377247941) (lf 125908377247941)) (lf 2023603) (lf 737304)) (node (node (lf 48929945346057) (lf 134706147459084) (lf 48929945346057) (lf 48929945346057)) (node (lf 8707800064226900869260) (lf 972888576092618774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3293453) (lf 94564040146984)) (node (node (lf 22542605918217) (lf 134701181026340) (lf 22542605918217) (lf 22542605918217)) (lf 66526963769429) (lf 3342673) (lf 105565330604086)) (node (node (lf 34638307581975) (lf 16845094974) (lf 34638307581975) (lf 34638307581975)) (lf 1892455) (lf 3473791) (lf 15033253984))) (node (node (node (lf 80999653353768227677749252) (lf 1117015860944044122) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 13356277897) (lf 828753600296828940) (lf 13356277897) (lf 13356277897)) (lf 974951) (lf 963886874261880856)) (node (node (lf 1581213) (lf 134706147524628) (lf 1581213) (lf 1581213)) (node (lf 15101206733) (lf 882795693226885156) (lf 15101206733) (lf 15101206733)) (lf 3162395) (lf 918834384642424872)) (node (node (lf 3020251173) (lf 1103500667102363686) (lf 3020251173) (lf 3020251173)) (lf 1117015867454570708) (lf 3490139) (lf 123157785346106)) (node (node (lf 1531963) (lf 138002668699728) (lf 1531963) (lf 1531963)) (lf 16712081639) (lf 13690830859) (lf 8264979114614571089974)))) (node (node (node (node (lf 1204357) (lf 954865381624414266) (lf 1204357) (lf 1204357)) (node (lf 4228309039) (lf 1071938084301602824) (lf 4228309039) (lf 4228309039)) (lf 1966319) (lf 1008918473160097803)) (node (node (lf 1204243) (lf 137997836599304) (lf 1204243) (lf 1204243)) (node (lf 58829979607107) (lf 7674593213570546450452) (lf 58829979607107) (lf 58829979607107)) (lf 1121531563521802424) (lf 7527046286976412385308)) (node (node (lf 1351717) (lf 137999715434522) (lf 1351717) (lf 1351717)) (node (lf 117112149942421) (lf 130853695635504) (lf 117112149942421) (lf 117112149942421)) (lf 3244337) (lf 112161729380396)) (node (node (lf 4228243499) (lf 1130512369932877872) (lf 4228243499) (lf 4228243499)) (lf 1843297) (lf 3359083) (lf 125358016593996))) (node (node (node (lf 4630814725) (lf 1080969471202115648) (lf 4630814725) (lf 4630814725)) (node (lf 55531042021381) (lf 7969759126551875895304) (lf 55531042021381) (lf 55531042021381)) (lf 974931) (lf 954857684640038936)) (node (node (lf 954848892909928580) (lf 1103473177566429196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 130306155323595) (lf 101166210138134) (lf 130306155323595) (lf 130306155323595)) (lf 3482023) (lf 7084369465202851627036)) (node (node (lf 88858040197222780681601030) (lf 1130496975964553252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118761685926086) (lf 909835982688829510) (lf 118761685926086) (lf 118761685926086)) (lf 3211591) (lf 918828888023990316)) (node (node (lf 16107577516) (lf 138002669437008) (lf 16107577516) (lf 16107577516)) (lf 15369789635) (lf 3408249) (lf 126458199326806))) (node (node (node (lf 1122313) (lf 1080981565830021206) (lf 1122313) (lf 1122313)) (node (lf 8412670172895966150788) (lf 6272559594774731063308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859795) (lf 868376)) (node (node (lf 10404368996933625331722) (lf 137998641610772) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5436465227) (lf 15972679702) (lf 5436465227) (lf 5436465227)) (lf 3244303) (lf 13690830888)) (node (node (lf 1333088032240467976) (lf 1130496976098770982) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 12691792317210438565912) (lf 3473749) (lf 12214550582)) (node (node (lf 101167352135846) (lf 134706147917892) (lf 101167352135846) (lf 101167352135846)) (lf 15504007367) (lf 196619) (lf 15301689444))) (node (node (node (lf 112710479093893) (lf 1103458883646619656) (lf 112710479093893) (lf 112710479093893)) (node (lf 1777863) (lf 936849886958714892) (lf 1777863) (lf 1777863)) (lf 7986798647) (lf 116555346771992)) (node (node (lf 15033958556) (lf 134701314785302) (lf 15033958556) (lf 15033958556)) (node (lf 131956429430988) (lf 7969786164642314584102) (lf 131956429430988) (lf 131956429430988)) (lf 3195173) (lf 963875879145439272)) (node (node (lf 97318390292645) (lf 1103478677137915946) (lf 97318390292645) (lf 97318390292645)) (lf 1558297154224209946) (lf 3375457) (lf 131953878499386)) (node (node (lf 34638576050203) (lf 138003205570648) (lf 34638576050203) (lf 34638576050203)) (lf 1974501) (lf 15033171975) (lf 864791190053584950)))) (node (node (node (node (lf 1597587) (lf 918839883140268096) (lf 1597587) (lf 1597587)) (node (lf 12953526449) (lf 765686706262425608) (lf 12953526449) (lf 12953526449)) (lf 24696987728) (lf 123151745499147)) (node (node (lf 12013707411) (lf 1103492968507588616) (lf 12013707411) (lf 12013707411)) (node (lf 1671371) (lf 7969786154746709934100) (lf 1671371) (lf 1671371)) (lf 2007277) (lf 102265050841116)) (node (node (lf 88255274378863047984037892) (lf 16443179034) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9003002018649834406036) (lf 936856486981271620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522871) (lf 123156845821996)) (node (node (lf 62126769446959) (lf 1130517867491098672) (lf 62126769446959) (lf 62126769446959)) (lf 193520556818512) (lf 3506539) (lf 136353133035596))) (node (node (node (lf 13221568645) (lf 1035940071327088716) (lf 13221568645) (lf 13221568645)) (node (lf 15369543875) (lf 936849886690279432) (lf 15369543875) (lf 15369543875)) (lf 2023669) (lf 1080958476085461016)) (node (node (lf 116558702747780) (lf 1130500272888872972) (lf 116558702747780) (lf 116558702747780)) (node (lf 130306155323589) (lf 12348538902) (lf 130306155323589) (lf 130306155323589)) (lf 3211529) (lf 8412535038512355262492)) (node (node (lf 88859811120685952352403462) (lf 138001058660388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 135254360342726) (lf 130855843119184) (lf 135254360342726) (lf 135254360342726)) (lf 3342663) (lf 9150539918246993887276)) (node (node (lf 3959873587) (lf 16845832286) (lf 3959873587) (lf 3959873587)) (lf 1035953273856082082) (lf 3506553) (lf 15033172058))) (node (node (node (lf 9740061028098481635332) (lf 8855446079352376918102) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12027736550504384708614) (lf 7231790286609372577804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2040053) (lf 963872580610506776)) (node (node (lf 15944730714125) (lf 1103478675661520916) (lf 15944730714125) (lf 15944730714125)) (node (lf 6375989323) (lf 7969741127546529169444) (lf 6375989323) (lf 6375989323)) (lf 3178773) (lf 15033172008)) (node (node (lf 11544125602) (lf 138001058676774) (lf 11544125602) (lf 11544125602)) (lf 14564384981) (lf 3424599) (lf 12214681654)) (node (node (lf 135252279746726) (lf 134703462727750) (lf 135252279746726) (lf 135252279746726)) (lf 15503777959) (lf 105557411561479) (lf 131956831289446))) (node (node (node (lf 112160656171140) (lf 134699301388296) (lf 112160656171140) (lf 112160656171140)) (node (lf 14027366537) (lf 792714901499068436) (lf 14027366537) (lf 14027366537)) (lf 16712130743) (lf 1008923970718318616)) (node (node (lf 2886000675) (lf 16443179030) (lf 2886000675) (lf 2886000675)) (node (lf 6107619411) (lf 909828290939273254) (lf 6107619411) (lf 6107619411)) (lf 3211559) (lf 963886874261880872)) (node (node (lf 97318390243469) (lf 138000118300714) (lf 97318390243469) (lf 97318390243469)) (lf 15101304989) (lf 3490145) (lf 117660629778496)) (node (node (lf 532539) (lf 5460866824533992112136) (lf 532539) (lf 532539)) (lf 199018786078794) (lf 868359) (lf 8486466144289054965814))))) (node (node (node (node (node (lf 286725) (lf 9150620988537844842550) (lf 286725) (lf 286725)) (node (lf 368669) (lf 6051198663690790535176) (lf 368669) (lf 368669)) (lf 16175177933) (lf 1080963973643681803)) (node (node (lf 9961593105863934033926) (lf 1130494775062216712) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 14564335753) (lf 792714901499101204) (lf 14564335753) (lf 14564335753)) (lf 2039929) (lf 123151745499160)) (node (node (lf 15235063971) (lf 138001997414422) (lf 15235063971) (lf 15235063971)) (node (lf 1744981) (lf 1071971071664193574) (lf 1744981) (lf 1744981)) (lf 3457321) (lf 1080981565829988392)) (node (node (lf 1062946280693907596) (lf 138000118562858) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 53332690034775) (lf 3457381) (lf 12885770304))) (node (node (node (lf 1409359877) (lf 8486466149786613104704) (lf 1409359877) (lf 1409359877)) (node (lf 5033746499) (lf 891787497707880456) (lf 5033746499) (lf 5033746499)) (lf 16175194321) (lf 1035913683047514136)) (node (node (lf 46731190542357) (lf 1130522262853320712) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535388921869) (lf 972858889681436692) (lf 44535388921869) (lf 44535388921869)) (lf 25636552766) (lf 10469720092)) (node (node (lf 125355869642914) (lf 138002265882650) (lf 125355869642914) (lf 125355869642914)) (node (lf 52232775721031) (lf 114361558089808) (lf 52232775721031) (lf 52232775721031)) (lf 3350935) (lf 136350985551916)) (node (node (lf 62125695639569) (lf 138004682637360) (lf 62125695639569) (lf 62125695639569)) (lf 123709823844560) (lf 3457393) (lf 126458065109076))) (node (node (node (lf 13221666949) (lf 9150548947436481200212) (lf 13221666949) (lf 13221666949)) (node (lf 15369674949) (lf 972852292611670024) (lf 15369674949) (lf 15369674949)) (lf 2056439) (lf 13690830872)) (node (node (lf 10256777044238822162438) (lf 1130514566540247052) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 130305886822541) (lf 15973416982) (lf 130305886822541) (lf 130305886822541)) (lf 3178765) (lf 837764092583575592)) (node (node (lf 15436529831) (lf 1130514568150859812) (lf 15436529831) (lf 15436529831)) (lf 66526963769431) (lf 3178833) (lf 9150593961442522431532)) (node (node (lf 12550824083) (lf 138002265882686) (lf 12550824083) (lf 12550824083)) (lf 15369543845) (lf 3383707) (lf 16643981402))) (node (node (node (lf 614411) (lf 1035951066443415642) (lf 614411) (lf 614411)) (node (lf 14027382981) (lf 1071938084570038284) (lf 14027382981) (lf 14027382981)) (lf 8121147495) (lf 105560230330392)) (node (node (lf 14832345229) (lf 1103490770289606676) (lf 14832345229) (lf 14832345229)) (node (lf 12396644407632502292496) (lf 936849888569327652) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277079) (lf 16643981352)) (node (node (lf 26941055131685) (lf 1103492970520854566) (lf 26941055131685) (lf 26941055131685)) (lf 136904298930389) (lf 3391835) (lf 116560715481146)) (node (node (lf 16644513974) (lf 138002266046538) (lf 16644513974) (lf 16644513974)) (lf 16175128805) (lf 12885426183) (lf 7084387493895012302902)))) (node (node (node (node (lf 548883) (lf 918836584605384762) (lf 548883) (lf 548883)) (node (lf 4362592303) (lf 666607515802435592) (lf 4362592303) (lf 4362592303)) (lf 15906480301) (lf 1026926274868150279)) (node (node (lf 3288473609) (lf 1130500272620437512) (lf 3288473609) (lf 3288473609)) (node (lf 1663051) (lf 828753600833699860) (lf 1663051) (lf 1663051)) (lf 25233924184) (lf 1117015860944044056)) (node (node (lf 12013887651) (lf 138003205521430) (lf 12013887651) (lf 12013887651)) (node (lf 1531270608053633044) (lf 130854233178160) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309867) (lf 100067101294636)) (node (node (lf 3288719399) (lf 1103489672657010736) (lf 3288719399) (lf 3288719399)) (lf 6510338127) (lf 3408231) (lf 117661435084876))) (node (node (node (lf 2483134469) (lf 1026926274868363328) (lf 2483134469) (lf 2483134469)) (node (lf 15235375299) (lf 738665111987978248) (lf 15235375299) (lf 15235375299)) (lf 16174948529) (lf 131948911853592)) (node (node (lf 117108525670547) (lf 137998104707084) (lf 117108525670547) (lf 117108525670547)) (node (lf 1495237412451287052) (lf 972867685371379734) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3195139) (lf 10469851164)) (node (node (lf 56627600613411) (lf 16846274586) (lf 56627600613411) (lf 56627600613411)) (node (lf 52232641372183) (lf 7969930296323065118788) (lf 52232641372183) (lf 52232641372183)) (lf 3227973) (lf 7896071249239915102252)) (node (node (lf 91882494649641645491159056) (lf 134703463465030) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 7181492323) (lf 3424627) (lf 14362034262))) (node (node (node (lf 188423) (lf 9150593983432754987092) (lf 188423) (lf 188423)) (node (lf 117111747289221) (lf 666609712409772044) (lf 117111747289221) (lf 117111747289221)) (lf 2056419) (lf 15033171992)) (node (node (lf 48929945329673) (lf 138004682342412) (lf 48929945329673) (lf 48929945329673)) (node (lf 8707854109071898132620) (lf 972891874627551254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3326221) (lf 12214255656)) (node (node (lf 26940786663433) (lf 134706147655716) (lf 26940786663433) (lf 26940786663433)) (lf 53332287332377) (lf 3375445) (lf 112162400469046)) (node (node (lf 11437512784544503578662) (lf 16846274622) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1612353544697692230) (lf 3506559) (lf 131956428636256))) (node (node (node (lf 81000833945388945089052676) (lf 126450951569498) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 14564335815) (lf 7674638245168773726220) (lf 14564335815) (lf 14564335815)) (lf 974935) (lf 1008922871206674456)) (node (node (lf 1843357) (lf 138004682407956) (lf 1843357) (lf 1843357)) (node (lf 16174948557) (lf 972867685774458916) (lf 16174948557) (lf 16174948557)) (lf 3195163) (lf 963870381587218472)) (node (node (lf 24741897609229) (lf 137999850127398) (lf 24741897609229) (lf 24741897609229)) (lf 52232909905995) (lf 3277151) (lf 125356808634426)) (node (node (lf 4228341803) (lf 134706148016208) (lf 4228341803) (lf 4228341803)) (lf 1974503) (lf 14227767307) (lf 7527136373262611120182)))) (node (node (node (node (lf 1335429) (lf 963872580879171642) (lf 1335429) (lf 1335429)) (node (lf 11732417495893935570990) (lf 74768535699464) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 16108085478) (lf 1026932871938015243)) (node (node (lf 1543675923) (lf 1103489669972656136) (lf 1543675923) (lf 1543675923)) (node (lf 99739700883462732043010058) (lf 7969741118750436147220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056379) (lf 7822194192156302082076)) (node (node (lf 55528088969251) (lf 137999849668634) (lf 55528088969251) (lf 55528088969251)) (node (lf 121510599237781) (lf 118759604551742) (lf 121510599237781) (lf 121510599237781)) (lf 3309873) (lf 116559775957036)) (node (node (lf 4228243495) (lf 1103492971191943216) (lf 4228243495) (lf 4228243495)) (lf 53332690018385) (lf 3391851) (lf 126457528238156))) (node (node (node (lf 9463472261) (lf 8855464081656258527296) (lf 9463472261) (lf 9463472261)) (node (lf 11953868503918561476612) (lf 828759097586614280) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 811091) (lf 963864884028997656)) (node (node (lf 116558702747794) (lf 1130494775330652172) (lf 116558702747794) (lf 116558702747794)) (node (lf 114912724082829) (lf 972868784883023894) (lf 114912724082829) (lf 114912724082829)) (lf 3514795) (lf 7822239228152575868956)) (node (node (lf 88859811084653856798556166) (lf 1103478676735262756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135254427492562) (lf 1071967775276744774) (lf 135254427492562) (lf 135254427492562)) (lf 3227975) (lf 8265060173910305767468)) (node (node (lf 16107700401) (lf 134704671424600) (lf 16107700401) (lf 16107700401)) (lf 15369789603) (lf 3424633) (lf 14362165334))) (node (node (node (lf 79790579942186610048679940) (lf 1117010363385856086) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1630279) (lf 6493920523659648335884) (lf 1630279) (lf 1630279)) (lf 1859763) (lf 16107044888)) (node (node (lf 10404369013426366930954) (lf 1103472078591655956) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5436465223) (lf 101166210138138) (lf 5436465223) (lf 5436465223)) (lf 3260687) (lf 14227767336)) (node (node (lf 1400875) (lf 1103478676869480486) (lf 1400875) (lf 1400875)) (lf 12691900403601495457816) (lf 3490133) (lf 123157516910646)) (node (node (lf 1107986675685277862) (lf 1130514570432561222) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15504007335) (lf 10469212171) (lf 131956697071716))) (node (node (node (lf 112711552835717) (lf 1130480481410842632) (lf 112711552835717) (lf 112711552835717)) (node (lf 14564253833) (lf 130851279716364) (lf 14564253833) (lf 14564253833)) (lf 7986667575) (lf 1080980466318344216)) (node (node (lf 1335331) (lf 137999849668630) (lf 1335331) (lf 1335331)) (node (lf 1728595) (lf 101166210334758) (lf 1728595) (lf 1728595)) (lf 3227941) (lf 105559156588584)) (node (node (lf 97318390292621) (lf 1130500274902138922) (lf 97318390292621) (lf 97318390292621)) (lf 1558295504352788506) (lf 3408225) (lf 136351925076026)) (node (node (lf 16778748082) (lf 134706148081752) (lf 16778748082) (lf 16778748082)) (lf 2040037) (lf 15033171979) (lf 8265006136212335362102)))) (node (node (node (node (lf 1597603) (lf 918839884214009920) (lf 1597603) (lf 1597603)) (node (lf 12953518256) (lf 792708304429301768) (lf 12953518256) (lf 12953518256)) (lf 24696987696) (lf 7114276875)) (node (node (lf 14161191059) (lf 1130514566271811592) (lf 14161191059) (lf 14161191059)) (node (lf 13691871426) (lf 936849887495585812) (lf 13691871426) (lf 13691871426)) (lf 2007261) (lf 105563585773596)) (node (node (lf 10773348923200854310916) (lf 16845832218) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9002984002601856041108) (lf 936857586492899398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211583) (lf 125355869110316)) (node (node (lf 35737416605737) (lf 1103500667773452336) (lf 35737416605737) (lf 35737416605737)) (lf 193520556769360) (lf 3285391) (lf 117661971955796))) (node (node (node (lf 10000375941) (lf 112157300310092) (lf 10000375941) (lf 10000375941)) (node (lf 117111747289283) (lf 972878683709308936) (lf 117111747289283) (lf 117111747289283)) (lf 2056437) (lf 1116987273641295896)) (node (node (lf 47832447000599) (lf 134702523580428) (lf 47832447000599) (lf 47832447000599)) (node (lf 114912724033677) (lf 111063023042582) (lf 114912724033677) (lf 114912724033677)) (lf 3227913) (lf 8486322014807327686684)) (node (node (lf 127005875298467) (lf 134701180764196) (lf 127005875298467) (lf 127005875298467)) (node (lf 1777753) (lf 130856379990104) (lf 1777753) (lf 1777753)) (lf 3244363) (lf 8265105209906579554348)) (node (node (lf 12550856883) (lf 16443621560) (lf 12550856883) (lf 12550856883)) (lf 1876069) (lf 3187075) (lf 15301640282))) (node (node (node (lf 1122436) (lf 9150593984532266614870) (lf 1122436) (lf 1122436)) (node (lf 12027736550504854511622) (lf 7305577262904345001996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2007269) (lf 102260621656088)) (node (node (lf 1946378261) (lf 1130500273425743892) (lf 1946378261) (lf 1946378261)) (node (lf 6375989319) (lf 828759099465662500) (lf 6375989319) (lf 6375989319)) (lf 3195157) (lf 15301640232)) (node (node (lf 12483657899) (lf 137999849865254) (lf 12483657899) (lf 12483657899)) (lf 136903762043093) (lf 3178841) (lf 131953610063926)) (node (node (lf 135252212596902) (lf 138001997611078) (lf 135252212596902) (lf 135252212596902)) (lf 131407143526599) (lf 11543085063) (lf 136354877866086))) (node (node (node (lf 112161729912964) (lf 137997836271624) (lf 112161729912964) (lf 112161729912964)) (node (lf 1777861) (lf 81368021385236) (lf 1777861) (lf 1777861)) (lf 16577781975) (lf 1035945568885194776)) (node (node (lf 3422904355) (lf 16845832214) (lf 3422904355) (lf 3422904355)) (node (lf 14430150867) (lf 936849888703545382) (lf 14430150867) (lf 14430150867)) (lf 3227943) (lf 1008922871206674472)) (node (node (lf 130304007577765) (lf 1130511270018580522) (lf 130304007577765) (lf 130304007577765)) (lf 14832804045) (lf 3514795) (lf 12885639232)) (node (node (lf 483373) (lf 6124949611188743929864) (lf 483373) (lf 483373)) (lf 199018786078762) (lf 868363) (lf 9150548930943806783542))))))
set_option maxRecDepth 524288 in
private def p20824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268c0db842913f525560e68c2304161fa6223849708a20e2c1c887ed0fd20d8419b41ad88a6111c24b8451122e077c4af896f035a22dc1b8896916d60a844b2833d003e0cbc0b1895503ea2ed610687e8916f083461141ad92de2fac4af8453088e077c48b8063009a125c4b98415083622dc4aa816302be007c0b282a112d20dc449981b112b2023c0c881ac9267125c3fa8211101522de4b7895f122e111c24b845103ea22dc4058371072225a45da8808916f257c0ca8973082a106c4b78beb01da22dc4ac821d12b922de48b8063009a023c0d6816502d6059c45b8be7126530be0fa821697e3125c07b80fd17e130b60268058985706540c6898c98530b6c4ef89fb184f0f8c20c4bcb809a00ac02c4149938e2dac15089c5003e08841978bcb02912e8e0e48ba2984b08640db4bc187b61062002c04d000a15c42808135001a001c5e04005809a130c27480049847125c10587ea9843167c2914c1f885e06d260ec1b70852273a60dc21902ca06ca484c2dd05be24245b58906983326340e688fa89e3022404888b1125208740be842f0371139627284f09787004c0438bc3095d305e26c81590a1f15c428744138852104a60ac49712722f144bb44ff81fa13fc10b81f51827147449744ff8a4214942d8857109fe136409e8087079a10645d34c11982224ba601c103180530460fa89888a5f16c42974c0f825230360818186981710a419d453d8a4e14f2604c49702ee057a5eacbd5010d301e020817b02060492602c4d3010d300e24b817502c12ff6026808900da0164495c4bf0995030604d80c091ab0bec185468b80ca0562340c49703fa1dca33ac499092e19860b181888a3b10a420a443f97fa235421f8bff110110fe2238451087e0cdc21f891f17fa124c3f184650caa1f0c5fc835d0f5110fe3db843f11e224b413a832f124910fe28e891b0dc6054448a8bfd11aa01140a78917020204a41e388f11242126c21f845112560c6c06680bd0cea198434080f306821a2a5ffc03900bd14765ff851d08a6111c10e81d89803153429384ce8cc3125c33044cd8ae213325ffc1b7085224ba333c17d17cd00ee01d805e8cc31984105866697fb2ff4440865511e2032c145892a97fb195406488f08ba319543d480a70d5d141e2d485068a3b1d742e882110a392fee215841497f30bec1a88b9497ef2dcc1cd451d8a3a174624b87728a3b1d740fe851d0f0d17162e485678b86159a28ec5c50fc62fe43e184710a3a14a42e88bf709512fe60de84710dc6073c0998b9387e21f6a2e2c4710f86122c2d985c70b8a2e4c5fbc20107161abc07987cc97eb0e6c5b9848c8b6f16e42db4bf389b2021a2a8c5c30aa12fc60b1897c97bb014424b8bad026a2f7448c4bef88de0e3425444df89be170425e4b5f96be22025f5c2df05ba2faa49ac41907de1052459c935116622e25f6c5b109fd24d60b9816b126912fe2d884be9137227c5b5889a97d725a45b5896497af013c0438bd7018d22ce0b388b2899317042644be9969616025ddc43b177616025f3c04100f52f962e0850a97b701445ed4bd589a216fc26344b1893600dc01c80ea895b13ec28084ad096212ec29d8bd497c713540434bd597aa016a5f0c5b10a6d2f7e028805312c92f7607b816297b703f409b4bd9924a2dac493400580ae001406041ad835a021a289c4c90b82144a272c5b109c92f5e27285b109a906b626c81ad0a2f12c428b4bd58012096a5e9c06300ca24625e8c093011e228a5e7c0e31751138e2df84e2979b125c084816297970f341304bbf977e13ea5e4cbab174e27ea5e3c5bf09f52f1608181628a6716fc2994bc38b82134a5e0c0c100ae138c5dfc5bf09752ef62e084de9777171c2d54bb9856e0a725dbc4b10a012ed65b5833c976700dc02f4bb18b922ebe2e18596825b140404384b109b1049e093801702592eb607e8134975706a404385110b7e13425d4c03f00f52e9e16f82dd174b278c5b589ea974725445d0c1010281169e2e6841f096b12d42d34b9f8032007c0924b9d8936114421f824706352e6e17082c8969f11945a74b9988ca122a25cc5c5097216cc2454b9788c209041bf831a821b042c086845a972b0c3425bc557091a12dc2de4b91972217125c9c46509512e4625c85b309192e3e23e845d03c212525c6c46509192e2e23884a88a33171c28c4b898aa2170c2bb4b8785f60c320e8c0bf03a116be2d7843a8aa716e42a945658b8e15925c2c5650b8e16ca259c4b30a3607425c1c54f0ab3171c2ac4b81892e07dc0fc81c502b92dfe00d801d07792df623b834916f702fc1984b7986fe102c12682c896ef129420e85c50b8e16825bac48907322dce2db85b90af12dc617c830a96df041408181fa96db0274059429984560a625b5c22b05412da6059801b02512d9e27d85bf0a2107ee24b81fa96cb14e4273c59f09cd2d8e082810708b50e761c5839c96c30dec169433b843a06da19ac33b08960cd21d1c3a309452d7e44f83711151099e1338334856308a4158829896bb103c5adc45108862d661c184a296af0a442004b5589160f0c5a9c5b50b07170c2c14b5186f6128a5a7c48b094e2d362d98b4b8b8e17125a4c469069612325a3cb47109a0d0c42e4b47868e0d344224b4588d612325a1c301060600825a0c38705fa0dca0a9c13302a5) (ReplayFast.packedGroup 6 0x125c006c163003e0a82001c00d011e0244001891b12522fec4974003801a024404780030102035c4fd8069092e0524001800d011e024404080d7122627c406c881706520e344fc83a510350366001800d011e024404080d713e203644f141498292000c006808f0122020406b81f5139d0526001800d011e024404080d7179a262206cc44708a209bc19b40d7882a309c4ca842b13b102060018bcd088e125c2288257067a13340348989139e07d440b89fb065e244a034c4cd001a0244044808100d227aa040c8cf177227c2034c4cd00b30dc44fd400d8006003402c8925184e24ba02cc00d0292000c5e68bd3009a13440d68081010e134c2e084ef09b6309c06b80d500b201a206bc0d91226035c4e740d991f2026c10080d889b7241c4c089c501af026c0fa80d880b3035406b809b03ea2402004c04d0012016226ac4db010d134600684d113f60dc45d244d180062f345e9800d035a01340a48081010e13442df8547082a309c20d842b13be27641b882e90fce275a0d6c1ad032a271461389ce835b2f344be8981184e13fa040c081174e277c61481ac81031054613842b13be0b644ec4069813623e2006c00d099a273a006c4fb099a05240018bcd17a6013427f808709a61704277850b0fd2020403484d501a62624006809901360564469816510022f3c479816f115d13560018bcd182102065e98c1101b2026c489406981b6000c5e68bd309f6013426684ff010e1fa430284d30b82142c0a480d1131201a42788501119e02040b284d48103126c24c807b0102006402182a10591140633388ce89e30374477406980062f345e9814909f6133427f804d010e1fa44c485010c0a134c2e0850b0936126440080690dd21bb426a81651752230c35a82ce89ab000c5e68bd302b203ec4a84069800605245e68801093201a40c48003179a2f4c27d804d099a13fc04384d70b3e148c26a85b10a6e052428883cd04be0e44278480188a6111c0808ba10286076410e833b07da07aa3f4c4cd125d1f9e151829c8ddb0a7403e88c706e2232a374c003179a133427f84fb02922f4c023803f1172140446146b584520a82302c003179a13344c484cd125e000c5e68bd309f6013427f808709a6170428581f50d6a05640b286048d6b133449781f500062f345e984fb009a13fc04384d70b3e148c0a480f7179a13fc0a081c9085e309410b4605983e0522288c1470366072410c82168a03013404384d70b3e148c26a85b10a6e134c2e0850b0446096c1e68143028e03dc0e481591836085a27fc195131113ee26682df13f513c6026825b044e13c2279c4bf0a9505260a480031782269a0a4c0031782273c0a48003179a09840018bcd17a601344c48c1113f62e9c04384d109ae16fc2cf85110a46085c5d1815102ce06a20a4c04d00062f34130821b029113c602689e716d60a844ef822104b506b65b589e682932f345e98921139a06b448080870136134c2e084ef02920dc44aa4149835a021c26a85b10a6e271c0a48b6b039227141978bd689b3134404344cd9782000a130cc2b032225f20d7c2dd05be2f620d6c2dd05be271c5b589c48277021c26885bf0976016a001c0031226000c4788911092e06b447c816311ee040c479814d121204ec031804d083210541e681af025a065c480412d825a04da0d6c0031222242447b813b11e2018c02681931226106420a83cd035a04dc280857109b2021c0d7c08f012223ec215890a835b053c28e88fa8277125c07b80fd02c623e2001c453088e06b413084f3039a077c2788003035e0734266809b039a065c02684970dda07d427d813b026a0f3407b841902c6262227dc5010ae213a4063838d072224cc0788800899b125c4de89a3043a24cc26687e6835f06b413084f3039a114c22381df09e2065c026808f035e27ec0268197039a13c404781af0006018c3768497179230440b2815e835f106420a83cd08361ba409d4003832e24b45ee850109f615c42df84d90986144449784150836000c48d808f035d000e20a804d085624a404882d9010e000c02d44f1839a065c026814f029a1ad4496891f1236245410e8c0309e2181427f89188d6b05340a781cd0d6a25944de821d13451ad637681f5182a1fa410e893301a20e2c35a80ef0fed1fa64bd8c0312791bb624b87e90fd513ce0d686ed029e26ac4c6821d09e51bb649081ad17e2114c22381df139a098402686ed139e147460c808f031e106420a83cd083604dc374cb67035d098637489210dd208640d68261029e13ce60e898c84c31ba44e681ad0936114c2238499092e077c3768261031e064c60c897d139e058c6048415003e230421582a113920b3c4e382a706e21be2130cbf1013601344e581370a0215c429d8261138e0dc4279426196d60a844e28221065e0b7c13049cb879a10644e744f380c613cc4aac20501a916b62e185ad08751bb65f8809b00c6013437681350a0215c426c84e90182031c066832f139627145b589c705ba0dc40438091071a27241d288008ddb126c24c8497031e064c4c6897d139e058c6048415003e230421582a113920b3c4e382a70dd91ba610c81ad08a6111c0e681df12aa259437444cd80c6065c026849703ea03444c3816302be302407b8165119604d4044802500da133428046e9892e082c3744965829e)) (q (ReplayFast.packedGroup 6 0x1662156c2e3055921de2b485b70919206e1d68402902f0bec1bb4815808601f2407c29d054208a45b0480b808a04a2400c4c90a691fae0488089011e29ba3f4c25b0fcf136c02d472d89c6131a395c45f02511ca601b807c8de7103c16846ed811a00c415580708dd300a402d43e187c20b6416f8b3287c32cec16b8b3487bf007404e809f04ca0f7c1f0845a885710ac0db4181979e038c01f818100fa02f4366c37f0d93118425146b58702128a33ac025055630b42e3c92b00dd10a621481b48b83101c25145bf86ba0bfc5cb45b9844609622d8c2ab00dd10b61bf831c858310b425140e981d20b0403e45af88ba128a2d5c32f018d16a618480ac8b3f2d8c095459b8446096a073c0e7094507762be839883ab075422681dc8a1b1434610821689ff018427f412d80a204b2256c0530959165604882e68293065c0a4459380c22ff22c8c04516d1036603080d8824b0114092405b809a016a02bc04d00ad0176026805c81a7018c069413580a204d2038c06100e1035603180d484bb014c12e425b80a6096a036c06100d90966029825884bf014c12f413980a204e209ec051027904de0288136818f013c06340c3809e030a062c04f01890a5e033829680df018403745858b7216ba2bfc5b90b2115762dc855c8a3716e428d45298b72161227bc5b109ed13862d884e089b316fc26c44ab8b7e12aa284c5290a1115f62bf857c8adb15fc2b645578afe155a2a2c57f0a8916362d4859a8b0f16a42c945438b52150a2b9c5a90b0d10ee2e3843a8ae3171c2ca456f8b8e1632293c5270ae5158e29385628a9b149c2a645318a4e14c227cc57109f115862cf856e8a5b167c2b040138b82004a27ac5c10a5912be2e084f4887716ac21d4013895e004a255c4ab0025133602884cc8cbf01145b641f7892e07da18ec46106390f2e22f83ca86471184191431f88c20c7a18dc46106350c862308320892b117424a41f9892e07e2001c0031135181600188a88bc7000c45345c38006228a2cbc003113d151e001888e8a6f000c44545258006221a291c00310fd1476001887a8a23000c44044ed80062252269c40f0591030602881cd0181134618b80bc84c315c4292416f85de0b220acc5bf09d9021e001889280b301640438927125e309c492805305b605bc48d8921000622045e68919032a2f4c01d805f122a008c01b803d02ce22c4491808b055213fa043c15900b2021c4c68003112a2f344be89c70936126401d805f1282061401c8037096200f40b388e5118213444e14087800622545e68499010d056602c84d302b209844e08453088e0764278c3db028d098624d805f096203d40f5836b05120e9a0acc4d309e201645e6816f04c2086410f803b00be005c01b85110a3a0724617851f0b82269c4a880fb02b114760f383f10289144626980590a03017c00b84ee89a713c40fa816f00b22f340018499092e223c27d84d30a021bcc405819f0e560614285c10109dd14060018b5e89a701642778017179a134c24c84ef02020614076807a89a7000c4478499030e134a278c059179a05bc001888b130625dc24d84990076017c0c28039006e12c401e88db117222cc4bf84d185a20374154869482df01645e6849909a213ec043c03b010e06d402f801702dd13460d780588827007c12a42938006087444941af87b6104a0d6c101025105be1f7814282c3098c19c40879766062202cc087124e019c02c8921122e06b40b7891b0006220424c84970076058448a8919030a052c0b384f082df246c028892d035e000c4408219007624540a58293176622c2043c059010e271c4af89cd06e226340018895007625040a58161131a250424c897d030a059c3664087926a27ac043893502dd058624b803b02c2017a0b7c453088e27ec1b881df09a1021e49a8059035a018c0018219010e227c4b4899913ce00ec0288ba7128e052c1498bb3118d021e02c893502de021a149c17301162eaa0b7c16f043206b40318003115a27ec01d8ba705262ecc467429392a2022c0b9829282df000c24b888f007605bc0b0c017006e19d40b0416f8006017c4474087926a021c5d984fa810f01640b78935010e26220b7c003111e25dc0b78510852725cc4a8805102962eaa0acc1f500c6142c0ac816b119d021e0fa8059035a018c24c8497030e134c280816b01161cac2f1872d06e20a4c4b7808701fa305a269c003092e2d7c269887682df07d40018499092e114444789a306e200ec0c289390e5605bc45e803700fe2f3c13e8287172e237c4c889a10612205226bc4d7010d14465d9849b0932125c0c382cf0a2207d4280851d133a27b40b583710e55140624c8187092e22f446583710a021caa28ec497054e1ca4407816b06e2268a288c499030e25dc45c8987130a0dc415387350a0300ec45940599826147402c827909f5016628e89cf0a3a27ac28e849700b213ec4c48163002e017a27fcbd500e101660fa8453088e077c228833d00b2125c26887eb102e087432f80bf11fd13ee00188ac89e31b2410586c689df0f6c0a14261985609844bb433b885e0cea26dc5330975134e0b5872a89a322dc49944cd83262eb20a4c06302910e962cb85c30b921292002c1cd000906b60c8819712b1052604d81cd17ad0366012807081af0b54026822704b502061f7841880d3) (q (ReplayFast.packedGroup 6 0x305e02482d2982b1ac4102878898270944091c12307951016202859898231aa4102878091bf237c1e14c0988ca2d52601c78317fb08143554bf78d4608143bd4bf18d5e08143c344318eea0804358441988620f9c20c466d868e19b25f5c76d17cf08043544bdd8d4608043b34bdb810210c25ecc76f04021aaa4b2cb8b12c92f561a683410f752e2e10281fd0d392d060f289b6939b1dcc10086ae93571acc100877692ff1e2c3c3878310f72e341d6887b0805259634f82010ec5256624b89cc927312744ac492788da0f3a004c09100110a5e11282968fcf014449c42c781221f9a017c02f058d246623089aa823700a408d45b1811a16c2443c2f912c919d604686748b2700942c947e986f225fa300c3830fd111061068b8a81b3022406c406980c6019c493806500d224621ebc3d7088103a601f80e88bff101c14e45f1875e100a2f6c2e3073110162db848a86ef06fc0eb426780ca17cc44385ed04ce15ac2c685fe84cf17cc20285f70c0217bc1b284a100c6019c1bb82f705fa02f42f88267074d221e20285f70be618042f78365094221de17683a68c03018c03388170ad6163443b806300ce205c2b5858d00ca17fe5ab85fe880b17cc0318067080a15ac1ba4405880a18042a1858d110e21de2f6840b0bf222042ff454590ee2d02202c4a100c6019c0308407080a17fc2f685f9110216742a2856d055e08c411985ef17aa17dc2f9837716820bdc2f88bd786ba0c6a5eac06300ce08c411985ef06ca0c6c17b83770be52f4e0338065179b10042cc85b717312f2608c890097870464282c1551202160c2824bad803600540944ba9820205125d3c4231247248c2474007811e001a256c22304b9001e00384ac827b03f409e4ba5840e1c9a34cc3790639015e01280568d2f264420f413581f2065c09a46958d2a1a64119869697070eec0104ad388ca2e0a0aec10902b9015e044891700ad146e348869302321aaa21cc37d15a5073e25385cb0a3615fc0e7843907a123e61d588f9120111062248441089e11540868142914f0aac018808d05ae088c45385b90a6a2f8427a854b046e0d3c17348a7855600c40468345069208dc45382e69747018c04d8bc2909f0d141a4834b109d270e23383ab1386122a5c8c37f06412e0e5c884a4825b03e409644fd89fa04d24a0c68b0a1e25025b6c32f01852da610281a88b830dec2e04b6788aa0c825afc92308390b1e0b98070858b0b141634b3b81f204d259ac20d12652cce226833c95c311a4246419383262f6a569c409094504b60a5812c955b11542248338800b065c00242c7858e128a551c46509491fa6207807905a500465fb848e800f004400387e895070eac1e04a6f881a128a531c14b029a28e2520c14f019e2a2a50fca1f019628324fdc0cd155927e627a823693e30fdc09449ed94822b140648aa2921324242ba41dd83ba173a4f5c14f029a2b7a4f3c01702810026260853900120962096c18f025912b6256813693c7058c4efc1bf03ed276605c80b313af0e0418d408584b6021409b453f8032007c5a1831e852f0b541528297046e14bc29f49cf84520a6a4e6c07b16b201fa063c09b018d272e117845a9393005c059413d832604f24e3c58d0ad5271632886ab014e1e924e1c5b50b060f024e0c497094526f6233848893570bfc241845a934f0da45cb4911875a0f021d2c38b122210dc21a83a507f924461c589111341268e241833291cb0eb447283fc93430e2c1b9499d875a16042b883fc93330ebc1fe4995881e01e40c349918a5216924c6c0a712d1262608c83c4930f0d8c4a849859696129a185c5570615260e1c182ce930308cc185497f86ca0c6a4bec4a1030d058623f816092f704644bbc3ad078525ce14883fc92df25bc06681cd152d25be50780cd1549074623b81d092d30be41a2830c92cb11dc05f8345014e0cc45c1830c92bf0a4420149598e560622259c4b30b9525560128c2d125603624a8c47b0929251e2c285ca822304240a1410f821e044422d48ef96820d1c1c388ee928301940c68bf2927b04040a14939832e2f8a08dc14d01f2046a49ac08f01222b82499c46d094d24be1d68b54925b2d4c245492990f60ffa492c41f124712d42dd4921924203240678ad292432aa40668a82923f298c0668a4c8fcf0b5c3f3825e81a7026406480d29237011405c4917925601b22d4c0330b51137e18484df1859139604b809b149d137e26f80ac85870b0c03f840905e9034e06984e50185144e1dc848108b5020e1e5840b081a020a0d5c513035524561ff891382ae07ea488c56d0b9e15ac2c683fd08661292485c1bf03f524265a584a4920f0b8c5bb490187560f0a47dc2f906820c3247cc3d111ef15bc2c048f386f2128a05ec379063502de05e8015016d23c6120832291df159c2bb839a91cb0f0446fc5290b31236e2a182ae91a70e2c1cd48cf8b6a2e32465c5510b060f0421b830a918f0be42a8830a9187117c25148a991521002460c247117b0bfc18f48b9871a0d1c1cd48b7848e0c8a459c58d080522c612683ca915f0cfc1d348ad869a2e32454c5710a810dd61c58374914f13d42a448a38b6a123244fc0b10641226e1db83b500412256170839891270d941d3488f836210c2445c10302b9221e0338061055922060338065103521fe244887b8b6e) (ReplayFast.packedGroup 6 0x31322b4c017003602e22a9c5690aa62352647c38d13e132361c58c8b88e2129225cc46509722a8a644c1a31871321e1f587c0990b0d3c31f44ab895614ac11c44b788d612dc46a4c8385c61072494c929091509461c1840b003201d412882d09903068461c4c7f838a07ea63ec471039d31ee38b82030ef531e61c587c298ef080c3874c75875e0ffa639c71904061df2638c38d07161eba637c1b5043d31b636982030d8931a6634864f06961ec2635c72504061e22634c353068e192a633c2e3073d316622c81f698ab18fc1a4874498a707dc0e3c1c5038e0082168c2a105a12f5e17f838117ad314614883a496bf2d7c5c64c4d875e2452624c15703f1310e17f8bd685ef0bdc18d4c39924a2e62617c2ff06be0c6a2fec38d068e2b4a246c2ff0bf90e6624685bd0afa0e2c1cc4c2798a21aba428c38b10a12f561068bee8bfb0d7c2fe492d925a0a725d8cc390f152e9624083bb08b52d6e1c8838b10bd05760ae81fa930310244e0495995fe053c51e492d80f622be2038c3e90b30e4442c485b974a1aca2ffcb53091105ee2cc857f07a1037e0248045064101ee06f87a907f20a74203885b01be0a3c3d0817b00f61e8c1c585fe82f7101c0bd488f8812223a202c465080a2662456c92d122115161a3854490b7037c42d88ad0f5a0a3c62189990b322fdc2db837d115e26f242dc0df0f461e841c5828f0bff310c4cc8bb113e1162662c872286170c2c2c4459d989a31522c2c78504061c8206fc5ff07f2216c2ce80df0b0a216c4ac86af0e4603cc62c495981be161442d87c30fc622b423282fb0d5e1f541be83a7067e12345ea85b500f215444c0879890b71614147885a901f125c5ac458587f2161203dc0f300f5167622f89c106f60a722c2c59d0b0a0a7417882a1101e006461389588b0b0fd406f859d0b0922ce11988ca8b0b0a3c5ad87d90f8e1f4445983ad05f625fc0ab856912161d842388c2f0b092d6e5b5828f1892314c6348c6b0d521c745ad8383138210f4633833f06860ccc3d84c6b85f60eb4232897f0ad215ac2c2858d0376244c40d4c698f7a1c6c1a68c67875a2e342da8583175e0f0c0b6881a98a70a3c6294c4988ca0a3c62983ad1892106438e86dd16ab04645aa4c498f7a1e441a68c4898a71efc20c87c89873080c3934c2f837607ea06fc59d01be3142456c2f1053916760bd829c80f70a8400c807b185d037e147859d053a05ec1038ba501be2664629459d851e0a740bd88ad075a0ff406fc2070e36167406f856d067e319c1bd8c38915b0a740bd828f040e1c7c22f89c106f6319c38e88ad0ad1319e38d897f0e39319638b82070d45318e0ab890a98c30e342524c5f840e1aaa2b7c56f0b6531761d5846716a9316e1a687ca98b3080c3c34c5784061c7a62ac69304061a7a4e5c467091508b611689ca98a70fb43904c4d840a3132456c5b7115931461038722989f080c3914c4d840e1c4a625c04100f9312611983c1188f2d4c5c64c458d4208143bc4c4387de1e9a5b8c23316e105ee0bd81f885770aec2514c41843a017c0434c3f86fe30f623089c090a30e3442845298b3214a44884c3b8036058a615c1fd0ee105ee615817a98730bc41d34bd585f62f5261bc1eb127530ae03c8383185530d6238820d094d22ce3ec88b30fa130ae15080eb003a006405c4bd5891a16d42a8830d014603aa5c2c27f074d05ee0bd800c96670dec2d7487786f621da43dc2010d4d17f623d83328b8b0c3c2abc5570b1105ee0ab828f092e05ec43d845f0b8a2d443d085fd0f5121fe233887f1331171624b845f166617145a88b84979b1ab41028784970b0fac20085990b6e2f341d28b850f952f363de87c1069a26f22e2c45f16a21712599c7e316662d443e84b8585f60ebc23685f116632cc42cc45c587d6171206fc2fb0b3216742a9856d01bd21ee0bd828f10f52cf635982050f1521ee0ab887b11df0dec614487b91de21ec2fe87a090f721ec5e687d090f72ccc1a6887b074a1efa06fc81701be0c32599c3a50f8d22ce459897e966316140dd81f696172ebc53bc5a3083917163e687a90f861f6c1c5897f0b8a27c623684a48bfb0e943d144ff9202107c20ac14b07a108d623d8363066505ee0bd845d092e0a8c251837b05760acc1508019045208bc20a8b6b051e27c40cc81750796056c0ab816507e2044427f898713c6017c146833f046a1d5c32787b10d521e8c3de8391110d08d611a84010b3a2ebc2be85a30736107c1c587c489ff124c02f828c846b1f543ed87a90f8617f4371838b16622ce45858b3d14ee08d416b8131011a13fa4f8c18b054200640ad89f092ff0bec4d048ef8f52216e3e187cd0fc6106617d89a108ca2e12160c39110b505ee61582a1045e08a40bd817702ea30bc1e583f9054208b45b58157051e2ccc477417b854208a4117849712fe117c1e5817b05820acc20c42c185820b4a4bfc15b05420064094897e96672ccc0fb497f83160adc5ed48ef98222fdc5ea897f040a1a9c35988ef0d4930ce0538bf8986300640944c2f85e2203a5c2cb85091522ce1d688b30ad530ae0d882a1003230ac0c58c29056606c40ad8419025130a624b8c289857125c15d8c298946309e22281f6984b1d9c0fe877a96e72dcc2474c23871a0e6a60ec5570b7a2e3260dc2ed06d60e9a60ccb4b1265)))) (q (q (ReplayFast.packedGroup 6 0x11740d8829b1a4a0aa46a6c1eb1359349622e81eb136130de01f80ba8087010c22f846104523492050c1b1014124ee0d8817d0143117461b401588ba06c40f5801508be2eb449d8029014223f400d843d088a11840b280b701b6038c0ec89a9117e0504044806d12b6132c0a681cd17da04d2050c44508860282696c4f3019223f25a0c45d168113ce22e81eb11c10bae04882eb09e630b24eec9dd19e5005600a81b11a9d277622e846113ba0d041a387ac93bb11746a68d2c920b24144ed89dd19e5353e02f8d489a9b0d0c3e84c0198020ba26a5c111127a06226a4c45d03d622426a3c2b7053124e600f80191271351600782588fdb082c10687ec861b0be41a1830c9a870bec053830c9a83091c62148b786f20d9445b49c78522271c1b94d3f881e2d62478c36911e1230e20485ae8bff17fc48842cf85a60b3c118828f11c9094e20688c28247103412981229a7b01f40c44d3b881a270269cc98f04d6264a69bc233122134d63d682330f3934ce048808f133504e607c814d027134c610286a49a5f1b743e481190e393486299855e99e70cfc6798d209a5b11843d14d2b89b633d25ddcbbb07813486230864b1a420d443cf4d2981f204de0c781369a4f14cc2954d258572095240ac2bf1029348e0488bca9a4311743dd4cf3887a110c19b484b90960d4c339468d869a0d443464033806633ca4eec32d06522772494c3af1251333e0cc8cec8d6b118435a4ccd999e0082597cccd165d232e46588a282b7056c0fd424d86fe093418d4d1f87162a8a5bac469070e2dd268ecaa50452016225bc34d096d346e23288ac9a3311ac2454d1787020c8268ac46d16ed10ae10e842a9a27022402d4d1186fe0c8a687c1190fb134363ac81190e1d342e0148c2c9a13006c0594c858136030a5b1cccf0165202e5b1880a8d930de436440d58136035212dc22705b6096a60ec0251859251e29884ce8e8f04240a0422b845609922d3c933094b06942d343d787ae24f41e54413881206121c7c38f094904ae024841302551cf61bc82f3112518fe17c8343183a0c32254c947095118d631f863b069a18d239dc73d190a1d1a31fc35306a21cea31bc6370c7d341e20e89910781172e2e58c389a0b0dfc1694d038b0e1732680c2151755306e23283af17322d3c25c8c810b6a16ec5d78587096a0ffc1e7805303de306a286c1f301fe14343454bab81260b645d54ced875a15cc2c68ced07852c2e58583fc99ff01246704cfd8686231a003c18f000d04ee026813a99f704340a24cf98652337a67bc2df0b7133d616d822704b1137e01384de99e7088c184823699e3023c02d44b388de12cc5f74bf588de2fd2677c583175e2404676cca5022a055c0c248c7971a231c2da45cb8332087a27fc3ab0b92172c2e685830afe12d427f4b67881a2d9c1e54c1b88ce26641d783ff083a30e416e83d101fa304e049894087c70f8c0a14b5b86f6306a520c46d11f1002616b80088de701e4379416f86fe05ba4b7c40f182522c620588b0805f022c017486d819225ba166c14d14810b2e16684a10595215e5ad885710d933ae14e80588aa7154c4bf4ce98db60a4436a4ce783fa1c4262acc550e8d339624b866a99c7093416945b1806216c22b2c56506e933861148020876b0a7c1da82290795337e04b80c299bb06c40c54aa58542016251bc45109451a1e3438aa4945712040e1845a93d7009c61646658cca28ac4f58ada838707040e146658cca28da0e1c1c30041215e1c688568ccb05440a58a308cc7198c3324cdb87022d0c01080af0639336636981fd0da1260e03c8982976b082c5da4cd78c9a0e4432546878d0e2b22522c1a50db91a1e0648a448cf719ec34383910cf928de57989eb146d335602380b899a71e2c0fe877699a30df42d74ccf813a027c22d46f387061bca0ebc1eb03ad33362498b1c9997082c4994cc984161b42411c20b169d19ae1be84a28ccb19ac41146638cc60d0c33183510cc920ae1c884b8904330e410d8b4e8e8b0d2c33b466390420d2c331466b90560d143354739841a2d3a31bc73906860d4431b47398e720d2c31a42b5856a128a31fc73d0e8a0d1431f4cc7998e0c8a65dc2ed197533160ab8cc480af05cc02b4cc797fe0a32662c28f0805330e1d683fc96f70e445bd4ac3817e2b0a660c913194932fe4928b8c96f70bf45bd4cbd8462270a53bc58314ed32ee1be83a697070e0418e43b987722e0a0b7c407048205ba17bc23105ed32e611f8320996f0d4c1a38636988f04644c24b55875a2d525a9cc47078505b61f787c082d305a42d18583175e25dc0b68ca48a5314a46524941831a25024c2c48916a625da2d0c351068619f22c5c407101d14260ab840282a7162c28481528ac326142d0437789ae15841c9415d837e05741bb4cb5834a1a5c4bb4cb3823225dc4c88168996318ac1a786d6995f1c9408c86e4995b0d045b848df870230ba0b8c1a5083d05a61d6841f02d205c446f8ca49577032455d4cab88de2426484839a99530e2c1c68854994f11bc23887528cf70e2c1c6867a994b0eb41ff4ca3823218aa5e1c133178532861d78c9f88ea04cc1e8422d845a0a824e3c9c707f9327662b87829937078c4c348db91b615aa64cc03f01712e6e1478b9a992f107c64885a2992b0a3c11882c899272ef429a4c91975e) (q (ReplayFast.packedGroup 6 0x6f610881bd0965249603d87cd15a6231e1a9865491270d3c1cd4723827e044a1d0c07b0f9a0d3c32a431d88da13fc4f841d1837a0742187c36706390346492848a80f70e843f1807b0fc20c3c068833f16bd0e861b580d191261e1c06887e3061e0fdc3ea8b8f0eba01ec3f083f10fb61b8c1d589090839034632a88930f0e03cc35780d10e460e8234cc2ff06650e8632a86af08ca231c3ea83a1139a316418d8699008e1a3c62943a188ca1abc32a87a9016e0d440538b8d11d22e541d085b5086e1e642c188409393029c5ca472388ca117c1038723081a128c463c48b06f216d43d487c30aa20d446a14893843203bc5f8430f85c20c3c3d4868186f2224a31fc40f13810e8606886af040e128c2078722861f1954170807b060e0e841d3837d06f61abc05b87990f86029c18785550b0e2fc431f8aa707221edc340826306691a062088aa88c7f0d443f183f1171e0fdc3ed875d0dc61f5421fc3ab193d0c3e17d8b87061e0d4411987e307ee1f521d0c65507421e644e4837b087e1abc1038723081e231c31f87e2887f0b8419f80f30f0e10fc3f1845d189e103c3008b59050218141c887c2887f2d242da855104061c8c3008231087d0e8632a836b06c21f8c3db83a10c7e1abc079878719fa1a042c4823304a61f5231fc0a70c7d27261b087b6938f0d2c56148c781a216ba2abc23316e2155c1e0407b87f21f8c03d85730b762e3419f88c680f70fbc3ed83f50faa0eac37183f90fc60bcc5e48723118e0cfc1b2836104fe1ea43db88410f32180403d48c787f20bcc1d387c306fa1abc1bc87a90fc611946198654887f23543e1407b880e0dec178843f0f52273403d82c90462231a21fc0d108c21702068c6af092e10fc3b980d10f8526ee39181ff17021dca34bc1a10d2d26a61d589f11a06249a4c1ca77122115862b0841c928f0dfc18d493b9832160248fc3ab108124262d2857f193d21ae16b82e890bf00c411b894700dd109621284a2877b1a3c1de8b7f1391214e35687a7014e194a26fc09909bd213e01f807c90972ed43f948478716242234bc6971791210611983c08d8f103c0c5468f803a00640594685814e1aa2337c7ab014e1ac22d0c84f0b420d441a988408cdb316c42545a1909e168442f45ab85da2d822d0c84f069e211a2cdcac1153e032451e450190a60e3443344f9995221aa277c4ef0d1e19e41a0868489df13bc2d0866e89df0d3433644e9889611640ec417b93320ebc0bd44e595aa292c0648aaa899b06c410f442b8756341a1f1c2411a210cee20683ca839b138405641af84620a3c379418383fe1db20b3c40f1305052615c89ce827700ac49d411d829a03e4014893b023a13e42614139827204d601489a8807b00f402f410b85ae166a084c1f702c503060a78cf0800b001453080c105b22992060c00514c20304048810a8183030452f810904f227f2084c1350212294c0cb8a5a826b030452f8135027609ac52e413b923e04245298051179612ec09d84d8826b271c060ca4d000a298416b810914a614044fe8a4f14ca296c048832f02910016002828913f9001652d8a4d000a0a1448f40058212294c00280c1149d00160848a5309d22edc002814f14ae0cec52c40058212294c0e68005026a13340478a5114aa295c0ba8c1e8277018c527410b8a0227f2084ca6709de005c02f89fd14ca0404528802902122954032810b035e293c0fd8a5b14b207d40ca81670856298404882d90275059e52a8a5114ae060c0b386c684bf0b7c4dd41af949a27740e4850113fa299c0d78101127a139453283e3079a297c2d5832f05be13ac29e825e93bb050400b810100be27f40d78a66818b2d9406241af94a205440d78a56938f09d452f49bb865e097a4d9c0910275140613c8a5f14ce26cc2808a4c936729646058a5693532efc02d4979879a097a087c10f02c514062808a53031e014c1418a5d044600ec02f8a5100460a2407c8a6105ae024c5d18a4e8a031404533493b8122016a48ec2a3053121261a88353109122fe0ff82030ec520363fb82111019227650580cb14391cee31a873a83cb120c19b41ad8c621a4c053871682ef0bf44e34015836200546a481b102ee06b41458b40835b06c422e817703ca23f46798329137505de22e81b103d610f422281d881a7225c021889c8143117c0d6401588ba06c40f588bf02ee028400a845d08c206c464c84f312f223f449d80f513ba036c4db891d13520db40fa832501a524ee17980c91366024402689bb05b224ec25d8d0a9277019426c8195135122fe0d888bf1a4a06c40b2859301b6117423081eb016e24ec2794d259a4a024420480a1005211740d8816503d622fc696806d099612fc02d814d12b60fbc6a54d2d88ba07ac23080db016e34b2692c45d036207ac21789b292ab0cb4679493b81ba2472050c93b0362028445f493980920952050cd25127602840ba8939002a06c40b28d5112aa0aac22e8d4c92ab024422e84611a9e25526a8c09108be1174230804904aa0a8c4aa81eb19aa34b2692c93b014205d449c801508be11840d881651aa23494024825505460bbc4648d5381122552692c93b1a4a10bc4644d25836200540508d5102ca022469289549aa311742308d4f83d6246c6964d25927606c469288bf88ba07ac45f4d25854624ec05081751272) (ReplayFast.packedGroup 6 0x2f5660f879e925f121c0f489c691ff11ac24485b50b06244411888ff17aa1d2a0e8c92f03a21c4462386d097ab102462f48ff98b611ac24485b31696121c0f4874b195a23fc5ea864e995b16cc5a587b118e2110247fc0bf11fe0822186c69f0c8a0c343bd4c9f86c232665a089b9087131f6488823108d62f5c3c08779039e1dea63cc78312ee318636981190e25317e36484510fd1316e1f7878508d612242dd8587075e327c36943b387661b1a627c2050d350d6e364835b137126162088b2a8bff26141d685ff185704541188812983f2ebc4c283ad0bfe22cc08a82310f1e204c6394c1d90261d3a60cc65103a21dba185c34d061529660318a588fc30c043f0450d81ca0c5c05b44df819e137a09cc14d027106560ca850c968b053c003492f83fa190a409cb45198a1bca32ec92f00f5196e32d834306a2197232dc65b0696204a605c01900ee011c1684bf597322c1c2dd404b80ea012a5cac1151309244e1b289c690cb2e045ca44039226100a422cb81177d1d163c481fd0ee905f6432878280ff05f403f46838e8a21141a88682974b2e945fa86928d471b741a686d68c6b18d410386a3069a1aa25fac1ff0d392fbe3dc834b0cad1af610286bc957b136c12d4a3b957a033451d4b1d86ba22f242cc49716392146428885897970d343d247fd98561e12280c4670ff90b06280838b05812f260ff876e90931a4410386c48ce32124338474b970222fa23fc74b03fe1c3a131c47f04c60d7434c4bbf8ede07fc38f48bf917e339c3894ba5840e080438847fd88d211ac3fe467f8cfe06125d1c40f0d992e5639281ff0ee92e4e39282070d61295e2068ce4909b06fc626468d8e4207fc5c087708cef1a3442683530ced210e3cd807b05221f121a3ca57068d19fe62581868ce719fc421834b0ce519fe1a883430cfd2dfe14887be90cb07f43b7468987161efa338c689069a19c242cc85910c92d8e1de8b6296f71b440ff86c48dff11845a18a2a8dfb154465643478dfa0d1c37f4b75830a29540c34b73802a06ca1ccc46507312d965b2864906961e7a5b2c34306a2192a44fc38108b2070c124889e93930d444e44b49846224961ad892496470e0c5a4415382a62f2258ec20917010e1e1a38386963716042b88ca4959b12840c54acb959e2b2c1528acc94e32c7458d82a7054a29c258dcb1b055629ca58eca7516460aa458e43b3876618025acc1b703092d365d7858e957f2b342498abe870f0e1c5fa4297852e107221ac40f0b5d0c2e11981cf086610d418583c0914722cc45148cf86a2233a5a4c07901d52d16207807903112c1e25a8ccf083d239614888e4919f22cc4674947846610aa11fc23f128d2b863b980e3016602dc04f8b9695a7088c11b4abb975610721b9c2a506e52a761a38b74951b052c4424a8b89ce002253fc13318f91086205842094fb08740c54a77951a28340a68a8a94d30dac5c74a6795762a7250cca1b02962862532c0cf019a29f2530cbc70976030252fc46701a11b1e03c86c694bb0c6466a43b188f212521d0c3b10741296e0a88a32949f317c38f4a4d949a1072186c0a70619097e6388a4f0f79031619780c504bd2966030806714d116861bc832289df168427745ab881e16aa52bc343069a1c12494c46712512956020812894a7016c3e6802700091d161a1874490031f8c40086ec94a30ca46424a4f87221ec2526c2a507f928765a28b4d1869283e01c8ccc941719bc32b49fd96ca32124eec079081e0b42181c3030165093612684551161273614482d288470b8c21149bd941e033453f49bb803a006405d492585fe02f2478c6590d66029c3d648cb88ae07620cbc197032a2bc2463c21117dd23063b482010d4921b62378c60901f0d9465d430f86f20c3a3f1c2d70b711f861bf8cb88fb70dfc47847d581123072209c1b108251f360128d128f87032c67c47b7864e33da3ccc35d11811e1e2048cdc8ee7038c427475d80aa21b232ac46f16f515ee0e08ba48af3049c094810312f906ae04581ab00d915761bc8367074d12ce05880af0771108612182c8839f08cc1a688ca80230d4c008407b80f61f3463c81cf124a1f8a1d9c19905c2108a0e7c3f1039e01ec3e683b30f6e0fe41b1841118f22cfa1d9c3f10fb6073c03d87cd071a0fe42088c8f167e173c1b4857d0f52224c32a420988121ad20e8c20903a10e761ce8b80839f0fe40e78654873b103c40741cf8fc201ec3e689dd0f6e0d3c3d485bf0f320b8c0e787870f860e742bd86e3096a069421041cf80f61f340e787b7096615e21d0c3ab076612aa11ac3bf07f5073e03d87cd0af2073c46387e2839f01ec3e6855d0fc215e41d087a90b7e1e6417182ff08c20cfc23d8b8f07e21d7437187db0266073c67d8411160e09c411a43a1874215e20e7c475092e1dcc10881ce8af315e45b987e30faa11b45c947d580f61f3442387c28af301ec3e68c79073506f605f81bc8abb01ec3ea87b70f9a0e3403d89bb099a1f543db89dd0f9a0e6c2bc85b70aba2b843f181e10eba19545be82fd0f851f5603d87cd07f21f8c46389bb03620fd43ea89cd07f21f8c20483ef0fb626f41d585b50b0624041e081150462062c03c879911662f5c3d449cd87ea1f541fc87e3139a0fbc3ed86e3137a0eac2dd8587193e277c3ae49dd80f61f34259c3490ca9))) (q (ReplayFast.packedGroup 6 0x28720bdc3f507521d7c1d486e500f611ac1f588430fba04cc0bd44058b76161c1f58a3a87530ea43a7807b0eaa0a441f584050eb5176e24385cb83ce172a201c3eb0f2d0ea603d846b002a29cc2ed856f154201ec24585b5175e080410383eb0f2e1dc4390833b0752115c3e08291080529ce00a807b08d6176c2b78a7315430fac3564a7380f6122c2da8baf040e092c1f587970e42103469e815716ae1f022edc46b091616cc5a585bb096a08642ec85db0d22081c2538c8b1872085455d4a6786a2298e32182010c49296e10086d094af1c6c10386a68e7f1d5c3af874f0eb601ec39f8754947732843ee4a2d8ade1f2a515c6d519061b9250ec1e70cc9281e0fb8ba493bb1eac5c387c4937326741a88c64933b18c41038624925f081c38e492d840e1c52489c11116b124261c5801091ff0d2461143d587aa2ab2089c45b02262d0a31dc63b18a9218e58d897680ff010403f473f875e1cfa403c29116151cfe14882e316151c364cc8b4d194115be68c856f194111d623a87ff08e6201a23ac47508ee218a31dccb70c760d2c39f4701868e1c3438483410e0123f60d080d091670e0c4ee489b85060c6a43fc41d173621fa406c2e10d6d0bde17b82c88fdb1fb4406485d880e0bbc425c2411a09171611985c5108120264258211176a2022413ca3b162d20962368560900b215c594444d889a116419ec33704ea0cf2401c14f14f51fee503814b14111fe656880c9154d1fde58080cd15691fce3f98a63145a053c57147f395ea296c56e47f195de2c440a88a468fdf1fbc0a78a668fdf2a5c0648ab68ecf26744bb44f9995221741c884f88e870e3418e46bd9212320a35dc37906d60bfc23d8c2f04d60ce235cc56f09151ade2c18baf1222325466145138a260ee451542298d8e26543008167020601241148cff18a630ea25bcb8701462c8a1e0c3ad115a30ac4bb42f784560a320e8c3ad07820bdc21d41c5838a056a00ac07b002a0744320401583a200541a884b70d721fc410286b68d7312dc00a83530696074435e87430d721ce435d47438fe61fdc39cc3791a811af625b801506a60d2c0e887390d721aec492823108ca22b435e46bb840a1aea35cc34b040a1ae239cc7f30fee1fe449285bf04621fbc47287f4896f00541a884b703a21d4225bc01503a20d2c1c084b71a821d4a25bc015070207441a58353096e1ce449282311a361d6239cc34b0ea512de40187fb04c6310c65e880483d308cc47241d183d212dc0e841e9896e00541a88bf70e7200541a584b708d60de40f4848b0b76161c3a18d4107d61b6465087b48e8711ac24585b50b0634c449282311222300a0f4c739002a0d2c0f483791a821df20f4c739002a0d2c23581e88e7300541a984b718211cbe10286a88d3f19241a6864e896f1ce425b468986a60d443d144b78c8a00541a8877b0da600541a9834b08d60e0425b848b0b76161c6a083eb1942209a25bc46b0f0207a63c1877d169222b200ac07b03d2005463b874c83d31a240f48015189d07a60f48689002a12da0f4c3f50d1200540f484b78d9e1d7c0d28cbe83d300540f48759091e16d45d78583075a2d4c4888751022a08c44598c1c83d3121c0f480150812123c2de857d096e1d5c46987548d1300543a645ff833e1d0a1b0c45f14ad0c360d0872e802b287400a846b091216ec2c386d319420fac3c240158d12300c34481d1143a17fc23584890b6a1a2400a8551090e07a434f830d016e1dec3be80a706c22a822ffc6890bfe07460e886448bff0054344846b091216d42c189110bfe08c4492848703d2081448986a48bff11ac24485b50b0624441188925090e07a42ff4689943a1e0c322801508d612242da8583122208c44bb8115075a0df45d7848703d231e4409877911661dec62185ff92261df200ac0f5143a191400a868908d612242da858318f22ebc3b387830bfe31f23b3cc1f0f051a2623584890b6a160c3c08c79090e16ec25a83fb04c61e243448c830ef11a2623584890b6a2ebc2ff8689104a0a144974689848218022e0c2050d21146605880af113500561fa8014896f1b2462f85c113710d6e3008ce102cd005600a8c03002a316c1ad8c570f4a11ac24485b30ab2121c0f485190f6612dc64f87c8896f102423584890b7a15f41cf81fd05c21dbc4968167092e1efc3ca84b705560a944d880e714e5146632886550f7d0d6e00a8c5b08d612242d98b4b090e07a428c874b08120d6c3e486890881146600a8c5b08d612242d985190f66216460c45c18502021a00acc5b002a1d9c47e846b01ea08145c58bf7092e228c35083611682170247ec46b091216d42c189110462206e49280f48ecf1d2c62d88fd002a121c0f48c9f08d612242da8baf0bfe07f43b3881b0f46228c3c9481b88d612242da8583175e17fc48885bd0afa206c1cf47678ece228c3b2481b9036234c3c8481b854a312440d48fd802a11ac24485b50b0624441188bd6802b316c00a88ff08d6081447e86a5017e189247ec48703d203d41028b8b17ee23f424b88a30b821a8247fc46101ea0de45c589810b3907461028624802b316c23584890b6614642da88ff17aa307c00a8b8103a1005624485bb090e07a42048c99188e10e400a8cec988f0a2c0434c1f88d612242da8bd5175e121c1b6892f0c92228c3a585ff0c8d) (q (ReplayFast.packedGroup 6 0x160c03d8911075a2ebc526807b175e210c6614405973216ec2048401836233b21ebc1a712810ea669b83a919061e8a1d4c7cf06161eaa1c2cb990b7612d42da8baf0b060d841c2807b075a24441d483c5047a2ebc526843087532e642da8583122208c42ed843118b21fa21c2cb990b6a2ebc1c283a9078b242c0ab8ca500f50ea611e846517ba299c451438586c22e642da858300f6176c3cd8d370f550d860d88409173216ec676807a847b1a84100876483af05740878b990b7612d40eb8795047a0d8407987c900f6320c3eb878704122ecc3df829d0522165a1b0c10f0f2a1aac5cc85b5175e01ec100876f1216055c5bf8400847b043c3ca8b990b6a15443d2823d0f9219c43df841907320a9446a423d81e6043c3558b990b6a2ebc11e82010edd08f635587a508ca242c0ab807b07fe10dc4e4865083af043c3ca81d7173216ec25a815d021e1f2411e8487068f06c408e423d99061f5a0ebc15d01e6043c24381d70bb61f5a0ebc6df0362104c3c387470751073e4bb807a82bb075c0ae8b990b6a160c0e7823d068e0d8419d86d486c30db45cc85bd0afa0d8436e8b7b10b21b6c372838b0c560d4c2f6436d973216d42c1833b10910d1e079834686c32e642da858306750d1e0ae81cf03ae08f45cc85b50b06081c348898904621fa422c8a06847b08f438e83470c6108f60798a2c83af073c08781d7173216d42c1823d067725ec03d424b8f2e08cc3d341d788ca1c5438b88a306a218c20e7c15d021e1c7c4ef8bc882bb073c0ae81d70496212436a86dd16f6216413186e50db20b8c54e86da8497043c0ae81cf06c21194125833a86c31c540eb815d039e2e642d98b4b0e3a0d8423f82630e32231c388436183ae05740e78b990e3a16f42be848706c22164131863b18e217b439243618e3a26741a3c9090e350cee36f8795173216ec25a871f149e1f2419d8bc910b21f5a0e7c15d021e073c36f86d50dba0c2c36b41cf821e057423288450496073a19dc1a10845073e0878b990b6a16f42be858308ca1c5c0e78737069a234c39a41cf839e08cc69783c482bb05740bd423d973216d42c186df0dae1b5469b807a82bb075c11e80f302ba1194087824b149d05760798365133a121c0f3810f04c60574574834b0e3105760ae8d0c847b043c0798b990b6a160c232833b0e3e08f44968c651372228a19dcb990b6a160c5278989040e319411986a0847b146c34a83c483af04fc2328b990b76161c087823d03ae092e5aa807a83af1c840eb870e847b2e642dd85870fa61d640ebcca100f505ee079884882bb271c38c413f97022dea08ec1e7043d043e1f5813f06c2043c1238404821f0d84087817b090e0e141b083f5021e05ec125823d038604740ae848709062d1c3368346823b0fd41b0840d021e05ec243811d0676244c22b844903ad047608e8361821e1d2a0aec10f02f6121c0ae82470fd207ac274415d87ea043c0bd848707ae05741b0836d0cb6208c331436d8a320cec0f5836c8a3308f412581c30907120c206891303ad0d8609f836102bb043c45f83f507ae043c0bd84870a32120c0f5815c8a331a0c3318c890c6d0f5e087817b090e0f5c28c8385867611241c2451987ae0476087848707ea10340b283bf04fe0a0c13d81eb15d228fc592811d12262c021ebc3d7027e0df4087817b08be34ec0df848f0b6a2ebc2c48c4d0b090f5e08788be876b07f43bc413f82f6043c09f438583d6232a09fc13f17310db624188ca827f16d45d78bf112ca21345e6410f87d6043a088c13f03bd043e0878111048e101408780f30222091c5eb8c69021e03cc371418588aa146468b4111821e19cc20683b5022206c40cc8729022219cc206810f076a06c40cc8c39091e16ec25a85b50ace0f5c4bf87ce8223043c339840d030a062c039848701e604440ab8bb302f61cec232836d09de12243f983848e77120c39d833b047a070c0ef473b890628ea394c46501a219da371c3f50e7d19ce08780f317020fd439d873e870b16d43718baf070919b603d8c1b0ce50f5e20f87aa870b31d4370410f870a091c1f5817b021e103419d83d708ae11240ef410f87ea06d40bd89df070a091c22f8ba5081a061419d8455089e1124087438587d61ca41fa80f1137219b40cc8385154d19b6232848b0b6a2ebc206866d030a055c63a807a8e530fac1fa8729033203c40bd8a2b155a0e16206845f070a2702394c17b01e228ac20681850222121c394836d09062a8451dc45703bd28ae24785b5175e2e944858c2702ae31d4346472981e20fd424785bb096a28ec206818b030a1ca408887f314561b72556ccbf08612a9e61c8430954309fc19d4a3b945a05ea491c381016203aa39fc9230e7d28b64ef8ba48e470704391473f970228b4432473b8cda119c33b84870e7623f45bd417b82f60fd451d83eb0e7d28b60c18c83154105ee1fa817b002a176c3724a1d84f62e12202c381067614645b34403891216f42be8c6682f701ec201846b07ea05ec50e848b0b7612d4553807b080a0fac6418a2c880b11ac202848a880715bc201497f908625fc3e24aa7881a0ed622f866b076a016250ec3f508d628ec50e848b0b76219425a8c8119061c7251dca3b02f52a8638a81ff0ec929ce38d81ff0ed528ee0798014943b1c54640879a8307060c38e43a98e52) (ReplayFast.packedGroup 6 0x29b4047818115e500be0298a31005e1fda059c16502d605cc223409f816e02cc04f831a805f00bc1428afe80a700bc1448afe805f014c0178bb3156a05e451887f701922a3c06cc365016d014e0178bb301b22bec0bc8ab516060cbc56b806315ee03d416b8053005e2574518809101922a3c5e78181099a2bcc0c88b0517c6105c5f0897882f300bc0718a8f02f21c3c5184179976600ba06cc02f176600bc170895b12ba28c406c8179151e1dcc5e7840f0fee0aec5e7803f01c61dcc26884d282f328c4067827516010366017895b12ba036454780cf08a503661628772805f00bc57c80d9146209fc3fb40d9805e1492037c08d180201ba017ca6d0e0e00bc3828a31009a0234030895b12ba2bdc06c81650dda13246028ab50fee065c0648179151e143425140d98e0a0aac04680d90a9213242d8895b146225740da8ad70fee03745478b050a1a109206cc2e9083606d2017c707146229b4579802f0a5e1c1c5188af314da08e4017c2ab099600bc06c423995e628c4155803117c212fc3e6815104722bec13a87f68473088c11c470f81922ad2383ca6d051609e458088a715f51c1616c8b028de30aac42f4667976629b231ec92b0dd909de13b8afa8b870b5457e447392b6257425142398fc6042c11c847311f1151e13a8afa8a6f09fc57c452585062be2288c2e70546273a27dcb6b15f913b61368a3088a709a4580444f84d62be2017c02f02ca05ac223cadb11162bc2202c27115f50b3e1428b00835f0eb403c82cf05c206ba0c4c45d0739054e0c8841e8293068408c815281fb1b1c5e28994810723c442989290ba1000e31e84970006020c09081628107114c227844708a2090c3784003889e25bc128840d00060624041814900b1000e24d840d078e000c0c382d317f60a2427d400380062ee402c400384a2199c206849b078e113c4b781650592101402f8b6b17be0a3c28885370a8e170c0018bd10a4a0b5c07e84ed03ea2502202cbc1007613ea128c705070601e422f8d3f16ba0a841288d1d003a03ac20289d88e0b090c37946f599d6128a378c45f0796126422d46eb938a120c47841dd871a077443646e38ca210ac32b46cb868a0d0432746b7802e3422284c6e71a1e1c9a21bcb990b6a2ebc2b38291134210dc28481f88bdb0d3c2f646af822a0572088c45908960442350c7570ea219c43a944cf831e052c59d4235899e1534265852f17c2088c085886b04720f3420d82348d3f31843c14695946e0c82344c44b172d13a627489f08ce30d04334c38d195518f622f86708b2b0b541528594856b138c299832f05be35145b642b385660ad2319c6690c7a18ca166c0cf059a1a1e0668a7a8c7b06940cf863c8d072bbc588814b161119a60d0819f0cd117fe54d8a3501922ae2186c30d0d961bd40d18706861b17fc18688288d031a1c4de80cf01962882339c6f1017e1c12338c40b16a117fe0d285fe8cdb1bac05f86f48cc711f424a404b8162012a32ec28b1135158622585608c5f104442b8b2c8c5b2bec16f8b028c5318bc31481a30c59196e1db81230fd118ee1b48b8e8c6f103433043b7881a0edc09083ca824711540918b428c6b1a3c29f45fd85ea0a322f6c8d317122e1a2a9c4890b7612d443f41678c02059c118828f0aa506be4c181af1615176e47d8b8911fd16ae0d2819f0e49165e36d81190e35076e49e81da8b13328c31845858d1e1f822b0c45903b5146e49d8a82849f08fc66d824f01620c8a28cc72703fe1dda274cbe91505012e127804a848b349c569407380e6248a03bc077048a16aa181cb9706060f8a241c413002911fe1c18075182d115e2538561101a1722211c4610739106612082ca882703b407d440584fe0a1430043d78d121a7a1cfc01f18610e16093815c81f703ec00a436d85da1a0207dc0fb070a0db41cf837f081e30f21cfc385173216ec07d807b05e2103c58385bd0afa0ea45cc807b06da03ec1c2837b081e27042dd8b0705e2121c1cf43bb881e10042dd436d81f62e642dd8385081e01ec5838431070a0bc6207840081f70bc45cc85bb096a16d45d78583174a07b41b68c27075a25dc5c984b918720ffc20e809301f60b642ef894085e32e642de857d070a0bc41eb8ba5115e295c31a83ba87af2e642da8583077e146c4bb86ae85e30e14178837b080e2e642da86b7184d0eee469892e87531f143d587cf069a234a1cfc1e7016e282c470438f86a60e7a1c2c0c706c30454232865c818f031c0878bfd02ba043c3c180c782ba31140ae8361040a031c3528bf1075a05dc353436182ba031c3be8bf1075a1dfc0bbc39102ed031e0ae80f502ba2fc423288ad046208cc4928bf680e301c439680c6840f1c6410386a4800f053c003429787761c8a11fc301047d075e01f8ae0800f0b5c003415d83ae05740b28b990b6a16ec2c18baf096a0e141b083d700f624444bb8035071e0c1c1d487930f3612e41c5829719850ea65cc85b50b0624441188baf075a16ec25a8a4d0f9e2f5c2fe87b8871f2e642da858312ee16cc5a585bb096a2ebc23283a90daa17ac3c9879b022e0e3c65284a7187210740f78c1287af05740eb80f307090d860ae836103ad0e165cc85b3169616ec25a85b5175e160c2328165070a01ec4bb840508261b542f586a10f261e6c08b8201194a30e41c783d68827))))) (q (q (q (ReplayFast.packedGroup 6 0x6e40f58adf034a1c4a017cc6b0d3e00bc0d28c6c805f2ec461c8c6a801f1b6408c8718801300c422780371602002454780331462009c018800f15fa00bc184822500a500de13a8030806709e4018cab515f6003c57e8009151e00bc019803119e900ce55a8afb065e2c0a018c53909ce337a016c32d185a02d425d400f805a0a140168aff0a8e2ad4046802f00622be40078a311a4612ec2718b6d1605003e3338009005a00c45478ad701ba003c14380c2806309fc016c02d006200cc1368af8806700dc06d8ad7160600245478099160200bc2d4803309b900de02b8a6d005a00dc5818b0100122a3c017807d056e0ae457f8af9072e0c24037835506522ad2037c009151e157c019c4e30f862ad2018c05714da00b401b8b03160200245478afb064e00c403e82a3056e0ae457f8af90fc6349c019403196062c0457d802d00122a3c56b8099005e036c0188524805b2c0c56b805714da2c041478a31005a01bc0478aff15e60adc6a3807f15f6024406d809481230c9c0048a8f005e20540638af90612065c3db406f94620244016405780de0a3c02b8b0280df0a240048a8f01c2003a02bca31011200b65808afd00122a3c5188027005e015c57f839705b230b425d84c50a66153417382a3005a2c0402b8aff072e28c416c802f00122a3c0138c2d098a1534288405780122a3c5188027005e015c61684bb0a660ac4580802d805a2be202bc95b12ba0aca016c7b705322bea007c009151e01bc04b800f00122a3c016802f015628c405987d50b260a8c25e8165177a02b41838057078e04aa02bc165036a015a055c283012f2bfc57c85b1099613840178009151e00b4055808d80122a3c037c0971569003e57f808d00122a3c016802f01b22c040378af9061216c437884cb001e0732037c41b15fe0024547802d01d22bf415382d500dd03a607484ed00122a3c016802f123a02ca074c0d900122a3c0168aff15f60b5c580841b005e2c0c1cb82eb01d1036606c827708362bfc0048a8f005a0b5c0778af9055601ba077c28101b32bfc0178a310cea14da02bca3115b600bc579866500ad030e0048a8f15ae03745188089005e2be433a84df059e2bfa04ac009151e026401782b115f200c63db8c930b51002655a803115f60024029c27115fd00265ff8a3100122b5c0188afb012a2be4017895b12ba348c25d8b0509c60f7c1928c8480132c0c56b80c3160200241ca802f0652294427584e70ac613041aa830704e6014c01787d5186e29b2018c257156a18b40618b01012a2be4017832d006216e204ac0c3012a2bfc13e8a3100a62054536826b15f62c0401787d50976138c55a8ad7065a321204ac26b15f6014c01780950a9612fc0778afd01b229b43ea827281b30ae4427409584d62bec06c817901862c0416b804700a600241ca802f17fe28c4048809505ce29b415187d504aa130429683c7018e09bc1ac417980a626ea077c0c316022f841378cf481d30a0c51840d9860e2bec029802f050628c406c854b097e1f545368241109d03660618b01012a0604536409580a6205457f884f00120e5404880948187002402980d8812b0a8c15c85c305cd014e077800992b62574004805305660252059c7d50112171a04ac22b01b6002401782f5012a29b4144842f14622bcc0598592812b002401f82c301d211ca029cafd001200bc55a828504e22c0457d832d19ea00c6029853880132ad457f80311602025457c80c315f60cb414180091461030e04a844e816b14cc2718259001e030a04acad7160600c45808aff156a0ca416c8397005e294404a84eb15f6149c1c9837109f502564fe87e280632bfc018802f02f22be4023828104d228c457d8237016a2c0c04a8ab5065e2a2c5b6423794622bec01780e314da1f5425d8ab5056a2c0a0bcc273006202dc01780db01c605e2115c031016d05e633a8a6c801300bc004805389ce321456b4031846e2c040298aff006208e457c822b15f609bc0bc422b805e09e45188d23098a1534122859515fa08ac1ec8b0482f308dc11c8af91602014c57f8307005e0a9457d8279146205e469142a584722be411b8b0100a62bfc183802f0fc60a9429c4239846e2c040298aff060e0904141826b14622bec11c818184de00bc3ea8179854a1302018c053005e0c942df818115f600c45eb8283047628c43b98a6d02f20a7c57e403180a608dc0c08afb0b7e0c945808aff060e00bc4278a6d00622be41418a3100120a962968355048b0e5c58140318fc600c41558244830316fc57f8307005e09e41358a3115f22f5c0158d230532213c25e8afd14e213d40c0426f864e2c0a11bc05315fe0c1c18c8af9046e0a8c137827397fe28c2137c02f0056348c25e84f515a6151a11bc31915f2014c57f8307005e09d457d822304de2ffc518802b046e348a137c31915f20aac11cc77314d9089669182a5044a08de4fc84bc80a709ec0298afd04722be41128307005e0c9462180e914da00c415482370a5614c429984c519ea1f5457d8273146108e6017867b1605014e029829c832f34841ab405380a610120c0c225046d05ae42b848310a1014e029895d02d60af436641799a561f520b5cb01005e2be45818ad7156a0ca44fe87b680a70a8c183802f12ba0a1c18c8a3115f200ac1378afb15a614c426287d5185a) (q (ReplayFast.packedGroup 6 0x8ae36b80a70d21084e1b3837909d234544d4823105c2095c66341e185fa0e4468a89f10b92160c2b38373150506d605385ec835f0e0412741838892232a0c0c50108e905e603787e4815303bc3e880a90f9e05e40c181b50f96119c0f087c9035e0604457807b07ae0eec24441e181520fd43e741cd875e25ca0dac0a90f9e0f9c07787d102f202a43e78b990b76060c3e481af05e201ea077c0a907f21f3a054c07b030606d43e483ad015215cc2c684b5160e24442078a4d0f2502a60bc80ef039a1f440f08b8f067e06d43e4855501521e4c31d89870f462dc43d840a9830603bc4ef81b501521f220e6c1b50f92060c0bc8487035e103c5fa41b587d606d41fb87d0836b1f2c077841b02f2060c233892918c606d2077c6dd039a1f4407787c90eae15bc1f587ca839b03bc1fb87c881df1d5c0bc84130fa211740e687b108ee084c115879307e21f2c36e80ef0e19029607480a48457060c207837f13821db4108845684271ec410987930f621e8c3de80370d9608ac2ad865484571e8c0c18551044a263435442138f46076e1d686cb0aad07360bc84130fa200dc3ab841b07e21b743e58ca10e1a04cc074858f051e08c42c181cd01de1e4c2df87a3016e051c3428411153107360c186f311be1e4c48f87a282f307343e4807b03b61f3c10981790f0107363c081db0f9e07343e586dd034a30e41f487d0844b154425b42138f02076c3e7818300f61cbc12880ad0f91076e0e683ef0f9507360e687d1002a07343e88b990b6a2ebc3c0807b075e0ffc411815712161db20e6c78107f21f3c0e68b35199624cc3ab876d037e01ec6268baf0b46086c20f41cd8b9a12d41fc87cf0f02291420f41839702060a0dac76d0432122c2d98b4b0b7612d43e781650bea17dc3e589f11266084c068841d1756306c03d41818f962e642dd84b50eda2f9c62e8115090e060411881af036a01e41d987870f9d06d61df8d2e835f01ec1d687d1032f1abc604418193861f420bcc793075a1b740d2841f0b462ebc1fe80ef85221ef205ac247081a117c24b84a311e60edc1e581230286112405a81e70c5e1e6418b83370c5d03863198628815302b45f540a59506160c2d18581169624cc21589f1166a340420f40998266051c00440838112245c52940539702146201bc1790cae02940298659006e194404180990151014e05281790cae0384077864f07ee194402982e10ab903be07080a502f2195c077864705c6014c0c040ef814a16fc070c1810c5605e432b83f10ca6335c18e40a9806e19440bc80a90cad02960528651006e196432480830c8e08cc0bc86570c5603bc1f8865308da2a0c07484ff0b021904253857114d2038432240ef814a194401b86590c92020c323823302f2195c32782e3085603ba052c3f70cb205e432b862b00f6306c052418187ee1942041c1810ca2020c0bc865700f6065c318840f160e02b42e68a63092e2ccc4ef864f0c823234326419782f2195c659862a83030fdc041c2a302f2195c32c8037010619420bcc3f90cb200dc1fa865080a7106c1df80530c9e249411883f10dc6194a029c64d071634540774037890e00dc243807b075a05e432b8053173230242dd811505e205720bcc48700f600dc1d68053181204545fa840f02b904ae0b4807a81ff0dec31f40378cb2191403d83ad09062e642da8baf006d014e32c846500a618c2077c3f10ca503a621f88f715050386105820d00f6190c42686408153191c3278c830b4a16dc4e580a587d6194a04cc0a50132043c22f8379124a0f244e08a62814b192c2348247014a196c31588fd0c61029632584690c8e193c6348402813f091c1bc88b706ca011404f40838c8e102c1f582430ca6119c07080830aa601ea041c64707d6194c23380e1091216d45d78551077e121c2ea85d306fe0e0c32686490c4a0bec5c388d5015202941d085ad00f6020c4cc829501fe12aa070c0e1067e090c1f5840b18d20dec1768b6117660bda070c33f0b7e21dc1eb40dd9942340c61a40d996720b7459b40c3889611640ed40b5837e077a059c5890ca102b61c1840f035d02ae1a4866881330e046a04097814e1d42048c75307221d5203fc75f02661b92037cb990b662d2c03787750f8a2d3c68f820b0f9e02643c4406f812201bc33b807e812302444ef8014812302441be86b108ca01bc3d587c51866195a048c091092e03cc22f8a6f1725024604887cf0fae01bc3d58487013200bc32b8351119e123c3cd85b50aa2025a04cc7c508ca01bc3d5865717f203cc50540978cae1f144ee84b70cdd024603787ab069a0e5403fc48f0b7a15f41d4406f80de024403f87cf0f3601ec21884370f89024604b87d7070202446a087b8812f02443dc8bd704c608c44e187dc812301fc3e783870f8901fe03f8bef01221f5c492823108ca0256456807a81231ce45f7807f80de119403f87d70906277c3a2815d172a01ea03fcb8d0b6a2ebc037807b108626641f587dc80df01bc03f408d88d22a742a282e1051e2de203fc37f08c22e4c31f843080df2e642da8baf0b06119403d806f0fae25dc1e08cae80df0944432405782660022029c07b16aa18aa01bc82307fe318c321403388ce1ae41e840319486053c587402f8372049c635802f006200cc0f58ade8067068c0d086d2806300bc635812718da) (ReplayFast.packedGroup 6 0x3b43478005171e00dc36780bf03a20a7c55f407f974611444d34077800a01ac01b8077017e1b6c17e8071121e2e8c36a8b8f159211dc1fb83f10dbe1b841d5807f0462051c55b81cb177501fe2d0853f07f20a6c17a8aca80ef2e3c367407181da2122035c03701da08ac05b8005171e01ac36780bf150101ae01b8005068a1b5a020c4b100bd001600286d9001f001402083f9171e1b5400780ef0d9e1b94171847116ee0e2c36d400f81e6003a020c005001e0fe41fb80f3001e1b7c37280ef00f600dc22e81e10dae0a641a781690bc634fc362400f971e1b3c01b829907e20fdc37086df0756003c05b86d70456147402086d500d603bc1a78a11028e1d74540406b87f21b941bd843502561b12020c5c505f61b6a007c3f90dca0fdc1f886e10d7616fc07786d505c616fc36a86df075608e436d400587e2003c5c7809101da01fc1fb80050ea604cc0208ba90b2201ac01b82b1043a0aca035c00f171e03b403f83f7000a1d4c0998041175216445048a9714f6033401b4041822a01543a981330a0a1eca007c07f0f69001603f87b501222e3c07680050d6e051403f804100e20fdc01b87530f1e1ecc099800f00d601dc4ff807b0e1a0aa4074407797fe0012035c05502a20ad4066821d1565003e28289fb15b900165c7809101da01fc020807107ee00dc10e87b50ea61a943c787b302660014053879f00d6003c09782a701922aba035c091171e051c0c5814909420a0c19140058d4a00140358147035a0a0c1448279050101c61fb809100fe2e3c0458127081e0594076859107c6045402081470546087401d8187020604a403b8277000a095c09880710582284a01cc0b700720c0a097c7530f6a1c645e187b281170244020808b081e29f2045c07f01da081a020cb8f07ee051c5d980ed011604542c88bad073e01040948105020e312c048807f171e03b422e83e3060a124413b851d08b5022e5d980ed025e022c1f1803f0605022e0768091016e022a0a4c21d054904be0488bb301da213c045c21d0fe6093c01b407f88f601fc17f833c80ff0a64076812f174a03b4097814900fd01c600281650a3a0a8c21a8579004604c45048a0d140604cc04580708263354c13687ef019a200a03fcb8f01220fdc05b821d035a2ea412b816502620fe410c803700fe07c434041ad828e09a2098c0b7171e0cd413c813104021dc2098c6270d7e1b041088680825f11340fb407f80f610445548a99026604bc098807f0ea21d641a7846d09fe02a42538b5b042e1d3c28f823317ca1a2c294414987ee0fe40768b8f01460adc45e8853012e282c4e28133075605240d682b903da290421f831d01d2045c2c7857f175e169420e841f05b206640d385d119de3294526840f0bd6250215cc037171e025c15c80a717b90ae634e821114fd0ade1fb80ed171e08c415b8853012e03a44e242b784d6123215ac21d0fe509de429809704ee2712159c0cf0fdd025e32080970d350ac651980cb14350a9e06680cf14f10a9612787f2853309e419a429581e602a2148c00f0f650a0654a8005152620045484273976600ec0c541e188f6078211cc80700f5078646f826b0d3102f64908a251492032c50a409187f22e3c0f0809107ee1d62048cb8f03c21b3c13981e1171e02f44a880910639078601b80bd076225445c781e101321b620f0c273050202f41d58239092a112c1d88b8f0132078436b82f90b8a19c436e8b5b0da907865cb86d503c21b6a140c0bd12a22e3c1fb86df0f66015c05f84f1158d09ce05e83b1171e09cc3af427d975a246a139c0990dc909be1fc86e4817b09bc139849508960ec43d380bd06f22872137c3b104fa1e5c077826f071a125423183f9120e1f7213ec3b104e61e9c344849484e70ec44a887b5171e0ec43ad82730d5a1d6c01b888707221f02139c2f9047203cc077838d11f6153c2ac8b7d006d08e61d8823904e609f43d3828101e619c4077428184720ec4429827d84720ec4051849508960c3c21680ef0f821e5c628807a84e708e4137c3b112a21ed211cc23904de2544139879e84ef04cc520427387ee08e424a80a308962544187831f04621ecc12f84e8847308e424a80a308960ec45c78273061e10b418f8231028e002409983f90dca02a41c68c8f09d217341fb84b519061bea139c26f04722e3c1d88147001204cc36b426f847209bc01b8345158509be13780f312a21a94053803684df08e44a8826f0db204cc5c783f70f66002407484f106122caa137c0ef06820e34594423987f212540518463089625445c7875f04720c3c21680ef0e9e097c4834239847225445c7869b01e61a8211ccb8f012e00da0e8cce900f5027e6348b6503a2027c19f8379173a094a04fc33f0472027c01b834b01e631ca0e8c1d10ca20d2c3d941d180f609cc0b28b6518d20de413783ad0906072419f8465173230e42da85b3169e160c5d781d1043606541ff427384de05a438c834b105618e2137cc69090e05e439e8b64813b02740fb41f584da09bc0fa814f019e1a1a0fac89d03ea289c1968a1684df17fc3f781f5145109b61368a1f147109b653287ee849f09a4166824f01962862134ca770ff605440a78a8884af2a14502814f150d093e1668a1e848b02a41a481dd85c60772121c7eb0126022c5004239849a043a11bc1a51871))) (q (ReplayFast.packedGroup 6 0x1274050818b008603144a489e500522af404e40c5929e27a4014809d09b6035a05bc06b0189028602480a0813b0544678405d850a0274035827100ba24dc4418945127e252c047804d04f606444a1894d05be02dc3db405d818201ac02e888d02c2052c0eb888482c3017413d8897018209c444c806b111a05841e682e10dca075c4428d290a0614f43db81d10959075e1ed88aa80bb09c406083cd00d600a402e899302a2023c02d84bb178e34a44b1808587b6278202ec27b005203041388161079a01ac02e898f02a2023c02d84bb178e34a44b083db13a90176035822303c201740a681d680bb00a41e6806b00ba12ec2998bc7010a075e4ab80c587b6269202ec06b00b6017406280cf03ae23720f0c22300520f341708151011e1b9402d84bb0a661edc12e81d186562dda0b0c3cd00d622944cf89db04f600a40a8808f13a6016c11184bb0a662f1c4fb83db12da021607c8084818b01ac04780891175030622f845d07f500d60e88897006a220a04ec1e104e20794060845f08ba11841428bad07f60f340b081e71236072448281f1013a031447541f1819203144aa89f282c3117c230827d11a2117422f83fb050a1174230844302c224344818309019e027c33c41e591320a14452895510f9030606089ad03c30124035845f08c21274093839f0e56095415f80f0818301ac22f845d08c20e7c4c5889100560fec1388285079a26bc4db81e10012053c0608b4509760b6c29989b1095a0c9438082ed0535078628589be83a300ac014894281db117423084ee80d7074421e8445043a03b40ec806a816f14f4098406b893e117c22e8461093a02dc03541d196e606da0e5c50911ad01ae375806a80cb0d3c03240a7814e176a032c38b00c9071e1c582fb095107160df8c9700f503f661c8b57033203f20d6c59919810626054817d184a0c2c0ba417f8b6a2ebc5e68c4d17e101f600b807d01e1050620e810781260b640834033875607245cc803314be31745a785bb099e161c25a8bed124e107416b8093028105d61da876482d308dc36d41678816338a009c01309f90186030837682b701844d9414980c22eaa096c0610259050603087e680270184009413180c21352094c06109ad049603084d8820f01845f940fd82ae19fa052c7ff00ae1c2204ec8e910f20334468406980c20292033c1b10b1603f2032c22502ce15dc44a4063813a2e92030c07b17a601942f481070c06019409480610bd2080c2f0406180c6062414e806114b1018e2f481fd0bc90186034807900c6019c092820907e6018430b86150c260dd42b5858d11021862030c5f900c6019c03081310c3a1e8c40b823311b504c62f9806300ce01841ba856b0a86163415788810466186a092c14100f203bc03381250261050603180670c461844310814106ea0e2c2b685cf0882277c303412580c6019c03082ad024a15042b2861e828318440fe860a826318641d28612825301a4094412f86d60012094c26719a1019630185f300ca00141b485ee80cb018c0338065102e15ac2c6807b110217e42f883e90bf50496033806100ca22a4156411d82ca2e045cc85b503fe160c19d86d0820f08142eb4091981e1b1a010c40f0121003e131802100e2022c1a38071001e091c1fd40f1981a062a010c00f00e2092411d835d05fe03c40838b83015e0084669410780e22cf4078c08b002902d607d8c0280e30d7404580711935003e5eb881b06ba0c9400780b50116047205acb1d016a2f5c32f808b124a0d742df8325109e05d40fd80f1001e06c40f3868f05360bd4538823c81e32f5c40d40b597ae249407a80f117ae16fc0638263163a0d74192800f0362213c1fd83b7016a18da078cc43094216fc58e87730315008601081c702b503a614f8058812f03cc0f5409186fe302a045c2ff06ba079203fc35f01160bfc03f408b86be113461788df117a126c48c83f707aa0ef203fc26b134501de0e28b8080d7238447184a2800b0fc4002403982022952002c091043a001403580f100722e3c038803700ee017c00b814500761a0c1c680ee80730fdc1fc807101e200e40028b8f00fe03bc01b8077012e1f5c3ac808b0f29025e01b8005007203c41fc80970fba09143cb4097800a024401b80f100e201dc5c7806b01de0eac04b8581078604540a382b4812f2d2c647408b817e0b8c567407f807203c41fc82f480e303b403f803b00fe0244078806b000a1174045804909220f1c2c881270252040c0808105020e0fc413583f900e2116c18985af02fe2dbc01b8681082207d43b683490fde2922045c005064a00e4078863507e20fe413285fc80ff03c404b807e80732d6c01c838301162ecc5ff80ea8117022c1fb812700ff0014048803701520d240358325043a097c3f84039800a024401b80a90692022c0358b8f00fe1adc0928039043a05043f9407f80fe025e0028091006e02a41a4806b064a2e3c10e803b00be097c4f3868280ff0f8c03f408b90ee022c1c1837f012e01fe05b8005006e02a41a48325171e097c3fc807e812f02442078bb3007629f2045c005006e21dc0548349064a10d412f89f480ff0c945238a11144619ec05f809680ef0d141a487a280e318142f183290a4501ae0358005006e01c41a480ef07e21b841fb86df0db60e44109826e80e301dc038806b00fe) (q (ReplayFast.packedGroup 6 0x20e022877e80cf1efc12f803300ce0fe442a83f10e060c743da4067808a00cc03383f9106a1bdc18e806b87e220c2033c0330c761e8402ec6710151016e1fb8032808b00cc02283f90f89011602287550db600cc0b881fd0ed6168c5d7807b109a0fc43e04045808a1f1436d84a51869011636d816d01ba01ea019c7c700660054022876b006607f43bf4045837e1f1c5cc85b5175e01ec62687c107de01143e24049842e098408340458f8e00cc0b4877e80671f1c0228413009200cc3e280070f8e011402d802b00ce011402483ab032e1f1a024c0490f8e01145cc85b50b0601740ae811512ee21c41f7886e80bb01743e38045173216d45d7858308ca00ac1e0807a80bb1f1c02d804480931f1c022804900b72e642da85830b2e073a024c045005601ec056805a808b1efc01e802b04a203cc02286f900921c2a02dc7c7173216ec25a802b0f22320c14a4045805603cc3e380450056094402d883f18360fac41e405b8f8e0114024886918360fac4334049808a1f1c5cc85bb096a320a022c3f50f89010e5cc85b3169616ec25a8465094e30e420e8c8b042a052201ecb8114e500e60df81d8806b001c07f402b80f61a9c43d876b040a1dfc01a87bf00721f1c1fa87c50056172a01cc9df000a0fa43aa86db0f82051c0998493001100d635382050efe00d43e3800506d20dac1b180370f4202a405387ae806b0efc43d876b01f62e642da8baf078a1efa015cb990b6a2ebc0df8c4d190d00a60e480b4804702b45c04007800e00ec003828b005200d467983250056008c22e846111e213bc22e8096806b00ac003806b08be117424e894b0a122ecc0c54029800e2ffc24e806b0052062c015845f08ba072a015c023000e01ac24f845f08ba12741398bb3007a07ac4e6838480532ecc00340238046001c21e845d08c2110c13c828b136e0ce427740238046001c24f828b074d008e144800780460a14221843d00520ccc011800705e6109c07689f6805309c4011c00700d612745ed40078056017403580c1079a00d401c8007111a25d44ab8d3303262f1c25d806b08be1184374805b126e008c0138bad01722372003c039006a03041e6802b00ba01ac22f849d0052049c5d6816516ea005c07b80431a66001c4b5818f026e2fb45e38515097606a410c8044800f01ac699849d08be049c5ba80f7002e05945d683cd08c2012410c808300b6009c05c88d911da001c1ec88e6810712ec2618bc70a2e04dc0d4818d12a5012622e849d00d6117c0938b7501ee005c5d683cd008a12ec5e3813703d60022022c46100b6009c05c84f2808700d424e806b08be00a40938b7501ee061c01c80c1079a00ac02e88a1110a012409b4039806a0304015805d00d6117c24e8039024e061c0228043114222144488889079a11740f381c9027a0126281853d11560f640494043893a01ac22f812716ea005c0c3839f175a1184699814f12d6010c13e88d9019223d2021c3cd0086258469184bb0a66042c4b183d912e1010e22f846104d6010c49c896312ce01e406b80bb0a7a020c46c4045806a1274035845f005600e40938b75002e061c1cf8bad01820f3402e8461133622344ba8957131634cc024898f1a7209fc0218939133e265c03c804501ae02ec29e88dd010713144f54049879a01ac22e80491326042c29d8bb703ce072409e404980d60f644d2404580d6117c23080cf04fa237201ac05d00d6117c22e8035024e040c60381650e56008c02480450106266c44688bb131e237469986ed055608d46a98993019e09d44cf4083810600d4081872b008a0124011845f024e059460380c100560174035845d048602140a7896b116a258446c86ed055608d46a98963019e0f6413a89f6810b01ac02e8035180e090c081872b0092008c22f812702ca030422e809c810700d4603805d02061cac02480450046117c0938165018200ac035845d010a090c041809d914221d444b86ed055622ac11a83d91131020e04e896b1192063c02d80830986145c5b4409d879a02744b089d5000e0f644e8409d879a04ec25d84bd0a66132408586ed119a0f64462408580d6266c44688bb131e18f409d403580d600a449b802b12ae223402e8d33007200d40b286e9097a12bc08d4029805600e406083cd00ba01ac24e8085005222844428d291156140c01a83d90a7a062c049c89904b6042c0694029818200ac01c8085079a0174035849d1a6600a44b58971006a0f640c589630dd212ec29980d70216259c0218960805303040158039010a00a41e68a611a5102161e6802b00ba220c4988085129100e601c80931106053c498409382a22a3201cc06b111a24dc0a68956806b03041e6845f08ba00d4015805d00d61b9401c888d126e255c69981390a1211ac0684039879a00e44418931010b253c00383d9128900e6049845f08ba14245a784b903220b6409688850052056a01ac02b00ba01ac450896b13362524699814f026a34a2015c45f08ba0fec0eb83dd005602dc02e803507b6117422f8127079a09fc4f7894f13ee05440148509007227841a182c68073118436b403588be0f740158127016e01741ed89ef006a0f344f089d5129e042c26d809c8057075c04283db02ca02dc1e6805d08be02844f789d50056042c29a853d09921314376809d119a00e44a740a180d6) (ReplayFast.packedGroup 6 0x16d42c1804100720d8406380830126275a041c9df008200e41b080c7012a02bc52e808b01062e642de857d0b662d2c3f480a9012e07f4436877c812f22e43b44095808200e41b080c7173216d42c18d17012708c4488807a811b020c0468015173206fc2db80928123003410440418082120a046c03902e9010601c8b990082023404885b702ea06fc049c1ad00f502465cc85b50b060242046c041173216d42c1808d012308cc42084330129023601c815d00722e642da8583011a04544bb89df102102360208b990b662d2c2da8baf0072020c232808d0122129c0f78ca4812307f440f408d84660252020c04100721e32020c0410f562e642dd84b50b6a01ac03d4067818e04540e7404186c2021401c80c70106121c046806703d60104043408d8072020c1df89df031100e65cc85bb010a103c03d8039080201ec042840f17ea01ba01cc483173216d42c181cf022a2ebc03d8085075a24441188813090e2e644b281bf02fe12040f58038810b1d2c041c413173216cc5a585b5175e072410c811d00f60eb423284b9194a129c661819508760dbc015401787c20b6c06c400d801a005c3638cea802f126400684970106198400b8c4081072ecc149400d8076021c02c821d053a125c0068994810304540ae8d350fb1008620480210102223a03fc363000901e61c5802a80931e545df8b990b662d2c2dd84b5039201e43048465083a30e425c84a704360644024407981162f2c10086ab00f2066461c407980f20b845af407980f2103c078818b08fe2eb41ad407590c2206441d809f197e2d7c0cc82e103fe08043a082290d850116207837b008901ae5d78583075a29344884007800e2d8a034c0070de9019e003843880c7001c4054061800e34fa029c00701cd012e003866a807f001c2c5403d800e2602017c0070219008600383a2803b001c22d401986da00741b480050032078c00e8369000a00640108423048216fc3ed80b107f20fdc1f8805f007e019c413841710121fb41a48b2a804300741b48005134e1144366840f0b3900762df802b00a600741b6802f007a0082017c01d00a626aa010c01d00a6006402589aa803b203c003824106fe0074191832108a20084205828501ce212a010c05306fe007400c80eb00f2008200ec01d000e16fc017801904820dfc1f5840b030a22c40c0848503ce040401d8105010e116c18882f705c209c403088570fbe20145628b21065a0292030c48b0b7a15f401b838f015100762df801902d600bc02981e700c2103c0938aeb003a1422030c241003e0dfc07182d0805f038c01781af050a212a017c053081e102c017405b800e0e72029c007073a006461f840b081e014c2418a4e80a730fc207885a8097120c5ec402f80320086029801d89062efa00cc04b00320fdc0f580208033007400c82ef009600bc4d3845903ee22fa025c01d00320bb417085bf0c76012c02d83e317fe00ac09380610cb2142442b8a2f15de03345584061815200dc1a9839880b70a1400c404b8032012c142824c8097001c205801d06fe2e7c55284a280430fac00c824106fe0a1418d80c3049900760038019003a0084143836903d6021c69f837f081e30a44b2402184820f8c01f8021060500fe11f88b2803b0dfc120803f003a0c6a01fc019050e0cfc01f840f0c760bbc17682e10b7e012c03c807300b6215c27c8ba70332024202dc6051745012e2c28aa5174500fe00c8241076e048c1428b96807b02a404688c0803b11445d14019803209041bf84d30c0216141504019803221745e7800706fe006420382410d29006600c837f003a0a84210401d80320a8400c806b04820dfc16484190932007401e89df174a01d40888b42807b001c240824100b60dfc5c8857b007a116c01f804b00c60ee200ec06907f500663f08bcf000e0c0400c801d00d20184120837f10ba212c0b382cb09322dac11783fb09020f9428981d318de00ba035c24117660b2c150837f06021972034c63b0e95019e09381b90cf602cc0708ae480c301841fc83f108210186003824106fe019c190844b08a2115422c822d084205bc20c83fb024e0f6c4ef815f00c1019e003824106fe019c20883eb09020f4c1ec89df02be049c14b8069063608fc1468451141d01a62df836d00ce10441f581270056090418382a3067e0a2c5e782cb08520a84110858501b601a45cc88570a122bb45178a6b126a217a034c5bd0afa234c0544067979e2172030c11300ea2e9202dc459038600fc5c8404b809612cc37f4045800e128a01ec00701be167a019cd1f00570114019806706c60014035803300ce0fe40228363000a20d402d882f007a1bdc306832508da0c7427f893300fe1dec015881d0466247c215858305b20b9417185a302a60182015c02b006601140338363000a016c41786f707f220d434b80830e6100f601e802b00d200cc0338363000a011402d882f07f220d4041c0ad106501a6019806706c6001402283f9106a016c4178069105a2074171803d001e1dec1198983106501a6019806706c60014022803d001e1dec0b287f500b620bc1fc88350c1a0fc45ad8831103a08cc034406780660fdc019806706d600140414067800e1efc019802b00ce020c002833f06d21ebc077825f006e1e846538755037a02fc17c876b06620e742ad86fd0f21)))) (q (q (ReplayFast.packedGroup 6 0xfdc0288143044600242b08959031e004c03180f915cd013e0228a3d1582033413a8b24808b2ffc54f8ac101960a2c5924021800600044da8055008a03d406d805d14ea013c012841b07e60fb40a3800900c22c34029802080c3000c00081b3118603942cd402194ea2c340c781ab02ca049c010404f80060154022805d14ea06dc5868053009d017600180f501c6166a027cac10002009404480cd164a2b641b1804e80a701544ac815117422b9a027c003036e2c3407a80db009e19cc33686e5033a068c03684c702b2049406a8389164d0116000836b164a011454f8ac1019a2ffc51e404581962b02006c0030b3900160f180038002003400180050f1a0114097805c800b01040008045025e02a4002833f03ba000402983f70fad014e0008045025e02a40018005067e014c0ee83f90f55014e000807b008a04bc0ed404580020fe40008003008a1e7c006878f00a608cc1fb87b280a7000409780a9008a00343c787b905c60014028c001067e09fc1428b2e801b0144006804110ca0004029800300a204bc054800d00c219c438b4061800201441fb800d00b604ac5df405380a2016c00680450ed207fc38c400d801a0182028c00100a20fdc0008037025e02a402280030f661e9405386aa80a300041fc8001008a000c09780a9006e01443dc87ab014e1ac2028c001006e04bc054805100a601940da802a80cb00041f8812f0152011435287430d59014e3488001025e02a401b8045014e1b62028c001006e000c022879f025e02ac054404580fe0002001c0030001010e5638b2d06522caa020c3f9000100fe1c8838b0cf900f6000838106f2001407a403987e20002011c3f700030004011403385f211bc21d40298b462ebc48a400f801e01c4011c06700022e02010ca75161a05cc573400386d20012000c001007a05e2000c023008200ac0018001004200cc0f4807a804700ac207802900f6008c47780a8805300ac028806f001a011405480190066019403a40218082000c000807b075a003c02181770055000e010817907d6000a010c03f0051000e0398029092e000c020840d00f6008401c80a90d9200ac0248032807301cc1d786bd190600e42d181bf192101261d7846d039a0bec598402980d200ac2068179005202a4028806f001a012a001c003007a05e40548029005500f6029803f00dd00a603d802398a20104011825100f1008e0008c510082008c01e8201015a00a2011c049006600046288041004601dc0144079805201ec024803300ef06d403a404998a20064020403f80a601240fc802b00a600fc24b8409009601e40198077015201ec1fa8001075a277c01c8471041a071c0dd810880fb1df410686ee80d301bc033805380f606c4204805305de2f6a029c4cd03ce06c420480530cfe01f44f1405387ea06c42048091001a014c034897d02ae000443180810a5101e603c8219009101e6048885900dd000600087d880eb000432c407380021f7a037c00119a5019e000851880a300044d5404980022cf2021c0010f750106000879c807f00043c5403d80021dda01cc0010ec100ce00087ac80530004359402180021b9a00ac74718fe0512008c0110e9206943994011833e068441c4001800200ca005c079015100060088219002a002c5cc85b3169616ec25a846500020fd40208487172630e42538aa3083a32040cc81a703360b6434985df0252087c1008c2103ce072410b401580f600041fa800b000610340158015092e1b2401084650082121c0bc8c1b006e0fac61986ac80432e642da8baf090e1ea40bc80fd0f19005600083f500de0004005840d0006043c0908c390332058c33f40118016259400a800100162e640df83eb02fd002e0008011021e00ec000800b090e03cc0f5837d010e094a005c04100163204010800a802301040088c81002200041288021808203cc11b8712802300041fa806e801700041fa80f318d50006000803d0072293a000c487002205e401081ed173216cc5a585bb096a11940b2803d0082121c5518c39083a129c11b81a703360b6400082170392172c0144001973216ec28380390a42308427b812900a20134000800b007d00460088021807a010a008c011007a00e460184970041004601c80110f91010e01c8bd8802300dc03c8010807f047c0aa403d8086277c01e803f008603cc5cc85b3169616ec25a8039090e05e40548c8310da012403a4043807e03cc015803f007200f424380430b9621ca021cb990b662d2c68f403f808200f401f823700dd00fe232803d002a2e642d98b4b0b7612d40e480390082183c41b8c39083a129c551819b020e098401f8216807b00e401e817d01e600ca01fc1fd00721e0a01ec03306fa00f401f8039070a3272019cb990b662d2c01980a88083010c00c806707ea1b945cc85bb096a010464186d4808701041ca86a3171a16cc5a580328083010c3488a5b13be0102033c0390dbd010e01c86df0dba03cc1fa86e518da05944108b990b662d2c2dd84b50bba119455184a7187210740c8814880830054054817b00721b7c1fa86e50d9e176410c8165008500e65cc85b50b0600e40338b990b6a160c0e7808300820454042808b0812120c5cc85b5175e00ac04683bf090e01ec1d6895f02ae01cc1fd82971685022e04184510d6a0102041c4831732) (q (ReplayFast.packedGroup 5 0xeac18e84ff1266085c03d826100520502007c0150d8a1b9400b80230dbe00e400286d70dc20064007803500f61b54024802a8033001436b851b104a08c411982e100fa180436a40178152005c01c86e108da211c0154017800a32c200ac20300b9004e36f81a500a9003e664805c800f1b7c3e985a700a90016000803d000a0c6c22c81f7008200e4003806d001e00f41d3802b05c2020c0098091104a3454105839100d1004e3b4877107223452003c023008200e4054802b010a0244041808b07160c72002c00500820064124803904d6001c4e78417001e00ac00c804105ea005c02f808d002602f401f401394962ce42728aab167e2b5458a808f004e00b2003c03d143900060278000800b000400c823b01d2008c18a8047007201cc0128007000a227c0ef401180020724002400d801a016c0404009800a0002001c0030b561b12001c19f0005000601c80010042002403881d5000201b40c181430036007c0e08aa5060a0072004c0390012000401080a9002201a4029803700ba018c02b81bd002a00ba008c009006202a400886cf00020cfc1cd857516961102008c00100da004400980990f4d004e000806d0ea1004600080210022004c3da40118012004401880a9006e224c2bb855112d2028c4f64031801202a40008021071a1ed436c801381321d4a008c28b0001002603a80008007068c3724001809a000402080230022004c004800280270004093805100f20a440498ade8023000409f4009872200aa001c8650002049c422800100a20c740088adf02321c82000c0010006010402684108007004c0378009163200ec018800280770104046400380f2010c001401380820234009828900762ecc56683a68027004c141828900762ecc566840f05a501be000804d028d004e020804d002610445964013808201bc04b82f50025025e1cb80a880df025c026c06f0099025e020898480fb170402e4003800601f204ac00316b1004600180108127000c186409180061ff2046c003036d000633180008117000c66c408980062592043c00318f50216001817c8107000c3a24081800622fa03fc003182901e64a8800080ef000c2f3407586d60002039c491000101c623e800080df11e4000406d86d20002034c0030ef9019e001877a80cb000c3bc406380061e12030c0030f11017600186d280ab000c3c1405380061d32028c0030371013e2498000809b1254000404580061c4a017c0030ec50096017814280430d8c0004013806e000c0008045147a008423e83f9039201344da8ac10b360334592836b06d203d40db856901c62c3456c8a75013600940278b1f07e2) (ReplayFast.packedGroup 3 0x1ec488899102e1002e01c801300ba018c005804500461a5c02a400b804601ec02a80050022017403380090082018401c8063083e168c2c18baf109a247c6618065051e0164207800a8023008c008803900c5004602a805d0022004e020806080230f34008802f002601ea005c31d0016012c0444013800a11b427f8933063a0eac0d280770342011403381a70336066400982d9026214f400a80170b1e0f3c20a890110c61d9c2c081f3044e00cc12c401780d633bc2078064802b0eac2d185a50b0615fc20a8900802700140338947083a01942d1840f19dd00460d2806308da01dc0cd81ed0022014c0df80230026))) (q (ReplayFast.packedGroup 2 0x21c000c041000201fc041807b000a1eac02d879b0466239401540018016010403d8171196a168c08a8baf194a055c000840f01290006008807b075a002c0b885a3175e32940d280410b4a15fc65a811703fa059400080390822004c2d3831d124e083c345850f0a761edc0468b128027001412540118016) (q (ReplayFast.packedGroup 1 0x8c004804100721f5c3e981a5000e082c0e2876e8003010400088650016001402080010006080c0068715002200e43464011883e264448f4005800a) (ReplayFast.packedGroup 0 0x10082003a000c0010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20824 : (runProg 6 (evenMask 217) (s20824,get4 s20824 0) p20824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h55 h63 h64 h76 h79 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s20824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5481 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6726,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z4303 u26 26) u90 90)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5968 u77 77),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u100 Z1859 100),(R Z7049 u75 75),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z3059 121),(R (R Z4872 u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R Z6200 u75 75) u95 95),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2117 121),(R Z7593 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505,(R Z5155 u84 84)⟩,⟨⟨Z1118,Z6468,Z1118,Z1118⟩,(R u126 Z2393 126),Z3775,(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5608,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1659,(R (R Z6755 u75 75) u95 95),Z1659,Z1659⟩,(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z4639 u109 109)⟩,⟨⟨(R (R Z436 u75 75) u77 77),Z6010,(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z7133 u28 28),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R u126 Z3207 126),(R (R Z4941 u26 26) u90 90)⟩,⟨⟨Z897,(R (R Z6260 u77 77) u95 95),Z897,Z897⟩,⟨Z2187,(R (R Z7751 u28 28) u111 111),Z2187,Z2187⟩,Z3609,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨Z1195,Z6520,Z1195,Z1195⟩,(R u80 Z2493 80),Z3826,(R (R (R Z5374 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u100 Z1749 100),(R (R Z6845 u28 28) u111 111),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2951 121),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z514 u15 15),(R Z6068 u95 95),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1965,(R (R Z7252 u28 28) u75 75),Z1965,Z1965⟩,Z3355,Z4974⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6368 u95 95),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z2243,Z3671,Z5279⟩,⟨⟨(R u121 Z1276 121),(R (R Z6568 u28 28) u55 55),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3868,(R (R (R Z5392 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5805,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1791,Z6896,Z1791,Z1791⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4822 u76 76) u117 117)⟩,⟨⟨(R u30 Z669 30),(R Z6130 u28 28),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z2030,Z7517,Z2030,Z2030⟩,Z3415,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6418,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u100 Z2273 100),Z3729,(R (R Z5325 u26 26) u90 90)⟩,⟨⟨Z1427,(R Z6650 u55 55),Z1427,Z1427⟩,Z2656,(R (R Z4191 u26 26) u90 90),(R (R (R Z5412 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5512,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1554,Z6735,Z1554,Z1554⟩,(R u126 Z2813 126),Z4397⟩,⟨⟨(R u7 Z335 7),Z5982,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7082,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4883 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z6212 u75 75),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2151,(R Z7627 u111 111),Z2151,Z2151⟩,Z3515,(R Z5163 u84 84)⟩,⟨⟨(R Z1127 u94 94),(R Z6492 u55 55),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2403,Z3782,(R (R Z5349 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5622,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z1692 65),(R Z6775 u77 77),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2911 116),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z458,(R Z6020 u111 111),Z458,Z458⟩,⟨Z1931,(R Z7169 u55 55),Z1931,Z1931⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6276 u77 77),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2196,(R (R Z7763 u28 28) u111 111),Z2196,Z2196⟩,Z3620,Z5224⟩,⟨⟨Z1203,(R (R Z6534 u28 28) u95 95),Z1203,Z1203⟩,Z2507,Z3830,(R (R (R Z5378 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5768,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u100 Z1753 100),(R Z6880 u55 55),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2955 121),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨Z548,Z6082,Z548,Z548⟩,⟨Z1971,(R (R Z7261 u75 75) u95 95),Z1971,Z1971⟩,Z3373,(R Z5060 u84 84)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6382,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2249,Z3690,Z5304⟩,⟨⟨Z1341,(R Z6584 u95 95),Z1341,Z1341⟩,Z2605,Z3882,(R (R Z5397 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5819 u109 109) u117 117),Z247,Z247⟩,⟨(R u100 Z1846 100),(R Z6926 u77 77),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z3021 57),(R Z4835 u76 76)⟩,⟨⟨Z696,Z6154,Z696,Z696⟩,⟨(R Z2053 u36 36),(R Z7527 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3428,(R Z5088 u84 84)⟩,⟨⟨(R u30 Z1078 30),Z6428,(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u100 Z2282 100),Z3737,(R (R Z5331 u26 26) u90 90)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z6670 u55 55),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u116 Z2694 116),(R (R Z4263 u26 26) u90 90),Z5422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5538 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u63 Z1566 63),Z6744,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z4459⟩,⟨⟨(R u7 Z341 7),(R Z5990 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1879,Z7099,Z1879,Z1879⟩,(R u116 Z3106 116),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z6224 u75 75) u111 111),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2166,(R Z7727 u111 111),Z2166,Z2166⟩,Z3545,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u7 Z1137 7),Z6504,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u63 Z2413 63),Z3787,(R (R (R Z5365 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5627 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1712,(R Z6808 u28 28),Z1712,Z1712⟩,(R Z2928 u128 128),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨Z484,(R Z6040 u77 77),Z484,Z484⟩,⟨Z1951,(R (R Z7212 u75 75) u111 111),Z1951,Z1951⟩,Z3326,(R (R Z4949 u26 26) u90 90)⟩,⟨⟨Z924,Z6350,Z924,Z924⟩,⟨Z2212,(R (R Z7816 u55 55) u111 111),Z2212,Z2212⟩,Z3641,(R Z5239 u109 109)⟩,⟨⟨Z1223,(R Z6546 u28 28),Z1223,Z1223⟩,(R u57 Z2521 57),Z3854,(R (R Z5383 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5790 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1757,Z6887,Z1757,Z1757⟩,(R u121 Z2959 121),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨Z609,(R Z6102 u75 75),Z609,Z609⟩,⟨Z1975,(R (R Z7287 u75 75) u111 111),Z1975,Z1975⟩,Z3382,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩,⟨⟨Z982,(R Z6400 u55 55),Z982,Z982⟩,Z2258,Z3708,(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R Z1364 u28 28),Z6602,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2635 u52 52) u55 55),Z3886,(R (R Z5401 u26 26) u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z5832 u109 109) u117 117),Z270,Z270⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6993 u28 28),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4862 u76 76)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R (R Z6172 u75 75) u77 77),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z2070,(R Z7568 u28 28),Z2070,Z2070⟩,Z3445,(R Z5095 u84 84)⟩,⟨⟨(R u30 Z1087 30),(R Z6446 u55 55),(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2310,Z3756,(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R u30 Z1450 30),(R Z6688 u55 55),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u116 (R u100 Z2700 100) 116),(R (R Z4279 u26 26) u90 90),Z5433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5553,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1606,(R Z6750 u75 75),Z1606,Z1606⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z4539 u117 117)⟩,⟨⟨(R u1 Z392 1),Z6002,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z7106 u55 55),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u126 Z3197 126),Z4931⟩,⟨⟨Z877,(R Z6248 u77 77),Z877,Z877⟩,⟨Z2177,(R (R (R Z7740 u28 28) u55 55) u95 95),Z2177,Z2177⟩,Z3572,(R (R Z5199 u26 26) u90 90)⟩,⟨⟨Z1182,Z6512,Z1182,Z1182⟩,(R (R Z2475 u46 46) u64 64),Z3805,(R (R (R Z5369 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1735 u36 36),Z6835,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2946 57),(R (R Z4776 u76 76) u109 109)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6056,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1957,(R Z7234 u75 75),Z1957,Z1957⟩,Z3341,Z4957⟩,⟨⟨Z941,Z6360,Z941,Z941⟩,⟨(R Z2239 u75 75),(R (R Z7831 u55 55) u111 111),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3647,Z5268⟩,⟨⟨(R (R Z1234 u72 72) u84 84),(R Z6556 u28 28),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,(R u121 Z2547 121),Z3861,(R (R Z5387 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5796,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1787 u36 36),(R Z6891 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2963 121),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z625 u15 15),Z6118,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u7 Z1986 7),(R (R Z7357 u28 28) u77 77),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3388,(R (R (R Z5079 u26 26) u84 84) u90 90)⟩,⟨⟨Z1044,Z6408,Z1044,Z1044⟩,(R Z2267 u36 36),Z3716,(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),Z6636,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,(R u116 Z2645 116),(R (R (R Z4125 u26 26) u84 84) u90 90),(R (R Z5406 u26 26) u90 90)⟩⟩,⟨⟨⟨Z293,Z5958,Z293,Z293⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z7039 u75 75),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u121 Z3046 121),(R Z4866 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z6188 u75 75),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2086 57),(R Z7589 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3495,(R (R Z5140 u84 84) u109 109)⟩,⟨⟨Z1106,(R Z6454 u28 28),Z1106,Z1106⟩,(R u126 Z2386 126),Z3760,(R (R Z5341 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R Z6700 u55 55),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,(R u116 (R u100 Z2709 100) 116),(R (R Z4291 u26 26) u90 90),Z5437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6731 u75 75),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R Z298 u69 69),Z5974,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z7052 u55 55) u75 75),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z3060 121),(R Z4873 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z6202 u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2119 121),(R (R Z7594 u28 28) u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3506,(R (R Z5157 u84 84) u109 109)⟩,⟨⟨(R Z1123 u94 94),Z6472,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 Z2394 126),Z3776,(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,Z5615,Z35,Z35⟩,⟨(R u1 Z1663 1),(R Z6760 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4663⟩,⟨⟨Z440,Z6012,Z440,Z440⟩,⟨Z1924,(R (R Z7134 u28 28) u111 111),Z1924,Z1924⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z909,(R Z6264 u77 77),Z909,Z909⟩,⟨Z2188,(R Z7754 u28 28),Z2188,Z2188⟩,Z3610,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩,⟨⟨Z1197,(R Z6524 u111 111),Z1197,Z1197⟩,(R u80 Z2495 80),Z3827,(R (R Z5375 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u100 Z1750 100),(R (R Z6847 u28 28) u55 55),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2952 121),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z515 u15 15),Z6072,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1966,(R (R Z7253 u28 28) u75 75),Z1966,Z1966⟩,Z3357,Z5023⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6370,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2245,Z3675,Z5282⟩,⟨⟨(R u121 Z1277 121),(R Z6572 u95 95),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3875,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5809,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u100 Z1799 100),Z6897,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3018,(R Z4828 u76 76)⟩,⟨⟨(R u80 Z689 80),(R Z6132 u28 28),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z2044,Z7518,Z2044,Z2044⟩,Z3422,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6422,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R u100 Z2276 100),Z3732,(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6652 u55 55),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2658,Z4197,(R (R (R Z5413 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5513 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u63 Z1557 63),Z6736,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u126 Z2815 126),Z4411⟩,⟨⟨(R u7 Z337 7),Z5984,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7084,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z6216 u75 75),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7631 u55 55) u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3519,(R (R Z5165 u84 84) u109 109)⟩,⟨⟨(R Z1128 u94 94),(R Z6494 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u63 Z2404 63),Z3783,(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5623,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z1698 65),(R Z6796 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2914,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R Z461 u26 26),(R Z6026 u55 55),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1937,(R (R Z7171 u55 55) u111 111),Z1937,Z1937⟩,Z3317,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z6280 u77 77),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2197,(R (R Z7765 u28 28) u55 55),Z2197,Z2197⟩,Z3632,(R Z5227 u109 109)⟩,⟨⟨Z1205,(R (R Z6536 u28 28) u95 95),Z1205,Z1205⟩,(R u57 Z2509 57),Z3833,(R (R Z5379 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,Z5769,Z87,Z87⟩,⟨(R u100 Z1754 100),(R (R Z6882 u55 55) u111 111),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2956 121),(R (R (R Z4790 u26 26) u76 76) u90 90)⟩,⟨⟨Z550,(R Z6092 u111 111),Z550,Z550⟩,⟨Z1972,(R Z7268 u75 75),Z1972,Z1972⟩,Z3375,(R Z5064 u84 84)⟩,⟨⟨Z971,Z6386,Z971,Z971⟩,Z2252,Z3691,(R (R Z5313 u26 26) u90 90)⟩,⟨⟨Z1352,(R Z6588 u95 95),Z1352,Z1352⟩,Z2611,Z3883,(R (R Z5398 u26 26) u90 90)⟩⟩,⟨⟨⟨Z267,(R Z5820 u109 109),Z267,Z267⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6956 u111 111),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u57 Z3022 57),(R Z4836 u76 76)⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R Z6158 u111 111),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨(R Z2055 u36 36),(R (R Z7528 u28 28) u111 111),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3430,(R Z5089 u84 84)⟩,⟨⟨Z1079,Z6430,Z1079,Z1079⟩,(R u100 Z2285 100),Z3738,(R (R (R Z5332 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6672 u55 55),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u116 (R u100 Z2695 100) 116),(R (R Z4269 u26 26) u90 90),(R Z5423 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5542,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u63 Z1568 63),(R Z6745 u111 111),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4523 u109 109)⟩,⟨⟨(R u7 Z344 7),(R Z5992 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1885,Z7100,Z1885,Z1885⟩,(R u116 Z3117 116),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z859,(R (R Z6232 u55 55) u75 75),Z859,Z859⟩,⟨Z2167,(R Z7729 u55 55),Z2167,Z2167⟩,Z3546,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u7 Z1141 7),Z6506,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2423 u15 15),Z3789,(R (R Z5366 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5628 u109 109) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1729,Z6814,Z1729,Z1729⟩,(R u57 Z2939 57),(R Z4771 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6048,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1952,(R Z7216 u75 75),Z1952,Z1952⟩,Z3333,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z926,Z6352,Z926,Z926⟩,⟨(R Z2236 u111 111),Z7818,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3642,Z5242⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z6550 u28 28),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u57 Z2522 57),Z3858,(R (R Z5384 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5791 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1758,Z6888,Z1758,Z1758⟩,(R u121 Z2960 121),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z620 u15 15),(R Z6104 u75 75),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1976,(R (R Z7289 u55 55) u75 75),Z1976,Z1976⟩,Z3384,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6402,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2261,Z3710,(R (R Z5318 u26 26) u90 90)⟩,⟨⟨Z1369,Z6614,Z1369,Z1369⟩,(R u116 Z2640 116),(R (R (R Z3985 u26 26) u76 76) u90 90),(R (R Z5403 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,Z5840,Z290,Z290⟩,⟨(R u100 Z1851 100),(R Z6995 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z3032 57),(R Z4863 u76 76)⟩,⟨⟨(R u80 Z800 80),(R Z6180 u75 75),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z2073 100),(R Z7578 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3447,(R (R Z5107 u84 84) u109 109)⟩,⟨⟨Z1088,(R Z6448 u55 55),Z1088,Z1088⟩,(R (R Z2316 u46 46) u61 61),Z3757,(R (R (R Z5336 u26 26) u90 90) u117 117)⟩,⟨⟨Z1458,(R Z6690 u111 111),Z1458,Z1458⟩,(R u116 Z2703 116),(R (R (R Z4283 u26 26) u90 90) u109 109),Z5434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5559 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1608 30),(R Z6751 u75 75),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2878,(R Z4575 u117 117)⟩,⟨⟨(R u1 Z398 1),Z6004,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z7114,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u126 Z3198 126),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),(R Z6252 u77 77),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2183,(R Z7742 u28 28),Z2183,Z2183⟩,Z3575,(R (R (R Z5200 u26 26) u90 90) u109 109)⟩,⟨⟨Z1189,Z6514,Z1189,Z1189⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3806,(R (R Z5370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u100 Z1740 100),(R (R Z6839 u28 28) u95 95),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4777 u76 76)⟩,⟨⟨(R Z491 u90 90),Z6058,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1959,(R Z7244 u75 75),Z1959,Z1959⟩,Z3351,Z4959⟩,⟨⟨Z942,(R Z6362 u28 28),Z942,Z942⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z7834 u111 111),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,Z3649,Z5270⟩,⟨⟨Z1235,(R (R Z6558 u28 28) u111 111),Z1235,Z1235⟩,(R u121 Z2548 121),Z3862,(R (R Z5388 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5797,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1788 u36 36),(R Z6892 u95 95),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2964 121),(R Z4816 u76 76)⟩,⟨⟨Z652,Z6124,Z652,Z652⟩,⟨(R u7 Z1990 7),(R Z7491 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩,⟨⟨Z1054,(R Z6410 u28 28),Z1054,Z1054⟩,Z2269,Z3718,(R (R Z5322 u26 26) u90 90)⟩,⟨⟨(R Z1391 u75 75),Z6638,(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u116 Z2646 116),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z5408 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5960,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z7040 u75 75),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u121 Z3047 121),(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z6192 u75 75),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2089 57),(R Z7590 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3498,(R Z5142 u84 84)⟩,⟨⟨Z1108,(R Z6456 u28 28),Z1108,Z1108⟩,(R u126 Z2388 126),Z3761,(R (R Z5342 u26 26) u90 90)⟩,⟨⟨(R (R Z1498 u77 77) u94 94),(R (R Z6708 u55 55) u111 111),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,(R u116 (R Z2714 u84 84) 116),(R (R Z4295 u26 26) u90 90),Z5474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6732 u77 77),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u126 Z2809 126),Z4319⟩,⟨⟨(R u7 Z316 7),Z5978,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z7055 u77 77),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R Z3069 u127 127),(R Z4874 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z6206 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2131 u109 109),(R (R Z7596 u28 28) u55 55),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3509,(R Z5158 u84 84)⟩,⟨⟨(R Z1124 u94 94),Z6476,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2396 u109 109),Z3778,(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z1666 1),(R (R Z6763 u55 55) u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2908,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨Z447,Z6014,Z447,Z447⟩,⟨Z1925,(R Z7141 u95 95),Z1925,Z1925⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z4943 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6268 u77 77),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2189,(R Z7759 u28 28),Z2189,Z2189⟩,Z3611,(R (R Z5205 u26 26) u90 90)⟩,⟨⟨Z1200,(R Z6530 u55 55),Z1200,Z1200⟩,(R u80 Z2498 80),Z3828,(R (R Z5376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u100 Z1751 100),(R Z6852 u95 95),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2953 121),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z518 u15 15),Z6074,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1968,(R (R (R Z7254 u28 28) u75 75) u111 111),Z1968,Z1968⟩,Z3359,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6374,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2246,Z3677,Z5283⟩,⟨⟨(R u121 Z1279 121),(R Z6576 u95 95),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3880,(R (R (R Z5394 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5817 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6898 u111 111),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4829 u76 76)⟩,⟨⟨(R u80 Z691 80),(R Z6136 u95 95),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z2046,(R Z7519 u111 111),Z2046,Z2046⟩,Z3425,(R (R (R Z5085 u26 26) u84 84) u90 90)⟩,⟨⟨Z1076,Z6424,Z1076,Z1076⟩,(R u100 Z2279 100),Z3733,(R (R Z5329 u26 26) u90 90)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),Z6654,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2665,(R (R Z4259 u26 26) u90 90),(R (R Z5415 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5514,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u63 Z1560 63),Z6737,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u126 Z2816 126),(R Z4437 u109 109)⟩,⟨⟨(R u7 Z338 7),Z5986,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u100 Z1866 100),Z7096,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4886 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6218 u75 75),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7692 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3522,(R Z5176 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z6500 u95 95),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u63 Z2407 63),Z3784,(R (R Z5363 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5625 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z1703 65),Z6802,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2916 116),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z462,(R Z6028 u55 55),Z462,Z462⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7202 u75 75),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3318,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6284 u77 77) u111 111),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2198,(R (R (R Z7767 u28 28) u55 55) u111 111),Z2198,Z2198⟩,Z3633,(R Z5231 u117 117)⟩,⟨⟨Z1206,(R Z6538 u28 28),Z1206,Z1206⟩,(R u57 Z2512 57),Z3835,(R (R Z5380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5771,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1755,(R Z6884 u75 75),Z1755,Z1755⟩,(R u121 Z2957 121),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩,⟨⟨Z555,(R Z6098 u55 55),Z555,Z555⟩,⟨Z1973,(R Z7279 u75 75),Z1973,Z1973⟩,Z3378,(R (R Z5065 u84 84) u109 109)⟩,⟨⟨Z973,(R Z6390 u111 111),Z973,Z973⟩,Z2254,Z3696,(R (R Z5314 u26 26) u90 90)⟩,⟨⟨Z1358,(R (R Z6592 u95 95) u111 111),Z1358,Z1358⟩,Z2613,Z3884,(R (R (R Z5399 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5821 u109 109),Z268,Z268⟩,⟨(R u100 Z1848 100),(R Z6961 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4859 u76 76)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z6166 u55 55),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨(R u100 Z2067 100),(R Z7543 u111 111),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3441,(R Z5091 u84 84)⟩,⟨⟨(R u30 Z1081 30),Z6434,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R Z2291 u76 76),Z3739,(R (R Z5333 u26 26) u90 90)⟩,⟨⟨Z1447,(R Z6680 u111 111),Z1447,Z1447⟩,(R u116 Z2697 116),(R (R Z4271 u26 26) u90 90),Z5424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5543 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u63 Z1571 63),(R Z6747 u55 55),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z4527⟩,⟨⟨Z387,(R Z5996 u95 95),Z387,Z387⟩,⟨Z1888,Z7102,Z1888,Z1888⟩,(R Z3120 u128 128),Z4926⟩,⟨⟨Z864,(R Z6240 u77 77),Z864,Z864⟩,⟨Z2171,(R (R Z7731 u55 55) u111 111),Z2171,Z2171⟩,Z3547,(R (R Z5197 u26 26) u90 90)⟩,⟨⟨(R u7 Z1143 7),Z6508,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2454,Z3801,(R (R Z5367 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5629 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1732,Z6825,Z1732,Z1732⟩,(R u57 Z2940 57),(R Z4774 u76 76)⟩,⟨⟨(R Z488 u76 76),Z6050,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1953,(R (R Z7217 u28 28) u75 75),Z1953,Z1953⟩,Z3335,Z4953⟩,⟨⟨Z938,Z6356,Z938,Z938⟩,⟨(R (R Z2237 u75 75) u111 111),(R Z7820 u111 111),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,Z3644,(R Z5260 u109 109)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z6552 u28 28),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,(R u121 Z2541 121),Z3859,(R (R Z5385 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5793 u109 109),Z141,Z141⟩,⟨Z1763,Z6889,Z1763,Z1763⟩,(R u121 Z2961 121),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨(R Z621 u15 15),(R Z6108 u77 77),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u7 Z1981 7),(R (R (R Z7291 u55 55) u75 75) u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3385,(R (R (R Z5077 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6404,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R Z2264 u36 36),Z3712,(R (R (R Z5319 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R Z6626 u55 55),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,(R u116 Z2642 116),(R (R (R Z3987 u26 26) u76 76) u90 90),(R (R (R Z5404 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨Z291,Z5954,Z291,Z291⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6996 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u57 Z3033 57),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z6182 u75 75),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7584,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3489,(R Z5118 u84 84)⟩,⟨⟨Z1103,Z6450,Z1103,Z1103⟩,(R (R Z2319 u46 46) u61 61),Z3758,(R (R Z5337 u26 26) u90 90)⟩,⟨⟨Z1461,(R Z6692 u111 111),Z1461,Z1461⟩,(R u116 (R u100 Z2704 100) 116),(R (R Z4285 u26 26) u90 90),(R Z5435 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5600 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z1649 80),(R Z6752 u75 75),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z4623 u109 109)⟩,⟨⟨(R u65 Z421 65),Z6006,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z7124,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R u126 Z3204 126),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z887,(R (R Z6254 u28 28) u77 77),Z887,Z887⟩,⟨Z2185,(R Z7743 u28 28),Z2185,Z2185⟩,Z3579,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z1191,Z6516,Z1191,Z1191⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3808,(R (R Z5371 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5727 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u100 Z1741 100),(R Z6843 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2949 121),(R Z4781 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6060,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1962,(R (R (R Z7248 u28 28) u75 75) u95 95),Z1962,Z1962⟩,Z3352,Z4960⟩,⟨⟨Z943,(R Z6364 u28 28),Z943,Z943⟩,⟨(R (R Z2241 u75 75) u111 111),(R (R Z7847 u55 55) u111 111),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,Z3651,Z5275⟩,⟨⟨(R u57 Z1248 57),(R (R Z6560 u28 28) u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2556 u117 117),Z3863,(R (R (R Z5390 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5799,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1789 u36 36),Z6893,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4817 u76 76)⟩,⟨⟨Z657,Z6126,Z657,Z657⟩,⟨(R u7 Z1992 7),Z7497,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3412,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z6412 u28 28),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R u100 Z2270 100),Z3719,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z1392 u75 75) u95 95),(R Z6642 u111 111),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,(R u116 Z2649 116),(R Z4137 u84 84),(R (R Z5409 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5962 u75 75),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u100 Z1857 100),(R Z7042 u75 75),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z3048 121),(R Z4869 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z6194 u28 28) u75 75),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2095 57),(R Z7591 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3500,(R Z5148 u84 84)⟩,⟨⟨Z1114,(R Z6460 u95 95),Z1114,Z1114⟩,(R u126 Z2390 126),Z3762,(R (R Z5343 u26 26) u90 90)⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),Z6713,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z4297 u26 26) u90 90) u117 117),Z5476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6734,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u126 Z2812 126),Z4359⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5980,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u100 Z1862 100),(R Z7057 u77 77),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z3071,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨(R u65 Z847 65),(R Z6208 u75 75),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2136,(R Z7626 u55 55),Z2136,Z2136⟩,Z3512,(R Z5162 u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z6484 u111 111),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2402,Z3780,(R (R (R Z5348 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z1672 1),(R Z6772 u77 77),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2910 116),(R Z4746 u76 76)⟩,⟨⟨Z453,Z6016,Z453,Z453⟩,⟨Z1928,(R Z7167 u111 111),Z1928,Z1928⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R (R Z4944 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6272 u77 77),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2194,(R (R Z7760 u28 28) u111 111),Z2194,Z2194⟩,Z3613,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z1201,(R Z6532 u55 55),Z1201,Z1201⟩,(R (R Z2501 u111 111) u128 128),Z3829,(R (R Z5377 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u100 Z1752 100),(R Z6878 u111 111),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2954 121),(R (R (R Z4788 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z519 u15 15),Z6080,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1969,(R (R (R Z7256 u28 28) u55 55) u75 75),Z1969,Z1969⟩,Z3372,(R Z5059 u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6380,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2248,Z3689,Z5296⟩,⟨⟨(R u121 Z1280 121),(R Z6580 u95 95),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u116 Z2602 116),Z3881,(R (R (R Z5395 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5818 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u100 Z1845 100),(R Z6900 u55 55),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z3020 57),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R u80 Z693 80),Z6142,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z2052 u36 36),(R Z7526 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3427,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩,⟨⟨Z1077,Z6426,Z1077,Z1077⟩,Z2280,Z3735,(R (R Z5330 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6664 u111 111),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u116 Z2693 116),(R (R Z4261 u26 26) u90 90),Z5418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5534 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u63 Z1562 63),(R Z6739 u95 95),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u126 Z2818 126),Z4445⟩,⟨⟨(R u7 Z340 7),Z5988,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1871,(R Z7097 u28 28),Z1871,Z1871⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4887 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z6220 u75 75),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7696 u28 28) u55 55),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3524,(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),Z6502,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u63 Z2409 63),Z3786,(R (R Z5364 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5626 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z1704 65),(R Z6803 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2923 116),(R (R Z4765 u76 76) u84 84)⟩,⟨⟨Z473,(R Z6036 u75 75),Z473,Z473⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7211 u75 75),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3319,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨Z921,(R (R Z6292 u55 55) u77 77),Z921,Z921⟩,⟨Z2207,Z7808,Z2207,Z2207⟩,Z3635,Z5238⟩,⟨⟨Z1207,(R Z6542 u28 28),Z1207,Z1207⟩,(R u57 Z2518 57),Z3837,(R (R (R Z5382 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5772,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1756,(R Z6885 u77 77),Z1756,Z1756⟩,(R u121 Z2958 121),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨Z561,(R Z6100 u55 55),Z561,Z561⟩,⟨Z1974,(R Z7283 u75 75),Z1974,Z1974⟩,Z3380,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨Z976,(R Z6398 u55 55),Z976,Z976⟩,Z2255,Z3707,(R (R Z5316 u26 26) u90 90)⟩,⟨⟨(R Z1363 u28 28),(R (R Z6600 u55 55) u95 95),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2634 u52 52) u55 55),Z3885,(R (R Z5400 u26 26) u90 90)⟩⟩,⟨⟨⟨Z269,(R (R Z5828 u109 109) u117 117),Z269,Z269⟩,⟨(R u100 Z1849 100),Z6987,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4861 u76 76)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R Z6168 u55 55),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨(R u100 Z2068 100),(R Z7561 u111 111),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3443,(R Z5093 u84 84)⟩,⟨⟨Z1082,(R Z6440 u111 111),Z1082,Z1082⟩,Z2306,Z3754,(R (R Z5334 u26 26) u90 90)⟩,⟨⟨(R u30 Z1449 30),(R Z6686 u55 55),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u116 (R u100 Z2698 100) 116),(R (R Z4275 u26 26) u90 90),Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5551 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1574 u15 15),(R (R Z6748 u75 75) u77 77),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4531⟩,⟨⟨(R u1 Z389 1),Z5998,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1893,Z7103,Z1893,Z1893⟩,(R u126 (R u121 Z3157 121) 126),Z4927⟩,⟨⟨Z868,(R Z6244 u77 77),Z868,Z868⟩,⟨Z2175,(R (R Z7737 u28 28) u95 95),Z2175,Z2175⟩,Z3550,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R u7 Z1146 7),Z6510,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2459,Z3803,(R (R Z5368 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5640,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1734 u36 36),(R Z6829 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z2945 57),(R Z4775 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6052,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1954,(R Z7223 u75 75),Z1954,Z1954⟩,Z3337,Z4956⟩,⟨⟨Z940,Z6358,Z940,Z940⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z7822 u55 55),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,Z3645,Z5261⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z6554 u28 28),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,(R u121 Z2542 121),Z3860,(R (R (R Z5386 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨Z162,(R Z5794 u109 109),Z162,Z162⟩,⟨Z1765,Z6890,Z1765,Z1765⟩,(R u121 Z2962 121),(R (R (R Z4796 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z623 u15 15),Z6114,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u7 Z1984 7),(R (R Z7322 u28 28) u77 77),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3386,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨Z1023,Z6406,Z1023,Z1023⟩,(R Z2266 u36 36),Z3713,(R (R Z5320 u26 26) u90 90)⟩,⟨⟨(R Z1389 u95 95),Z6632,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u116 Z2643 116),(R (R Z4059 u26 26) u90 90),(R (R Z5405 u26 26) u90 90)⟩⟩,⟨⟨⟨Z292,Z5956,Z292,Z292⟩,⟨(R u100 Z1853 100),(R (R Z7035 u55 55) u111 111),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z3034 57),(R Z4865 u76 76)⟩,⟨⟨Z811,(R Z6184 u75 75),Z811,Z811⟩,⟨Z2083,(R (R Z7588 u28 28) u95 95),Z2083,Z2083⟩,Z3491,(R (R Z5119 u84 84) u109 109)⟩,⟨⟨Z1105,Z6452,Z1105,Z1105⟩,(R (R Z2320 u46 46) u61 61),Z3759,(R (R Z5338 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R Z6698 u55 55),(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,(R u116 (R u100 Z2706 100) 116),(R (R Z4287 u26 26) u90 90),Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5604 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z6753 u75 75),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u65 Z422 65),Z6008,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z7132 u28 28),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u126 Z3205 126),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z889 u26 26),(R (R Z6256 u28 28) u77 77),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2186,(R Z7749 u28 28),Z2186,Z2186⟩,Z3608,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨Z1193,Z6518,Z1193,Z1193⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3823,(R (R Z5373 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5728 u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1743,(R Z6844 u28 28),Z1743,Z1743⟩,(R u121 Z2950 121),(R Z4782 u76 76)⟩,⟨⟨Z503,(R Z6062 u28 28),Z503,Z503⟩,⟨Z1963,(R (R Z7251 u28 28) u75 75),Z1963,Z1963⟩,Z3353,Z4961⟩,⟨⟨Z958,(R Z6366 u95 95),Z958,Z958⟩,⟨Z2242,(R (R Z7850 u55 55) u111 111),Z2242,Z2242⟩,Z3665,Z5278⟩,⟨⟨(R u121 Z1274 121),(R (R Z6566 u28 28) u55 55),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2560,Z3866,(R (R (R Z5391 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z5800,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1790 u36 36),Z6894,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4818 u76 76) u109 109)⟩,⟨⟨(R u30 Z658 30),Z6128,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u7 Z1995 7),(R Z7512 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3413,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z6416 u95 95),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,Z2271,Z3725,(R (R Z5324 u26 26) u90 90)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),(R Z6644 u111 111),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,Z2651,(R (R Z4189 u26 26) u90 90),(R (R Z5410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5964 u75 75),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z7044 u75 75) u95 95),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u121 Z3058 121),(R Z4871 u76 76)⟩,⟨⟨(R u1 Z828 1),(R (R Z6196 u28 28) u75 75),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u121 Z2112 121),(R Z7592 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3501,(R Z5150 u84 84)⟩,⟨⟨Z1115,Z6464,Z1115,Z1115⟩,(R u126 Z2391 126),Z3763,(R (R (R Z5344 u26 26) u90 90) u109 109)⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),Z6718,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z4299 u26 26) u90 90) u117 117),Z5479⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20824 ok20824)
