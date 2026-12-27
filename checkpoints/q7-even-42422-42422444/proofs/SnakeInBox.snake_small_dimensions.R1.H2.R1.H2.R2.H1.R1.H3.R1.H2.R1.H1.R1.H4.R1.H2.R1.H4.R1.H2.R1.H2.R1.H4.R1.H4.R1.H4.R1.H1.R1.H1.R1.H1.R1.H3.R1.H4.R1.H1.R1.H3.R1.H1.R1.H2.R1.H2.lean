import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s19335 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1080990361923141690) (lf 1138821) (lf 1138821)) (node (lf 1459212463857270853) (lf 84672327663636) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 8121147479) (lf 131948912001064)) (node (node (lf 117108525670533) (lf 9150548940839411433544) (lf 117108525670533) (lf 117108525670533)) (node (lf 14698586323) (lf 909834889216999492) (lf 14698586323) (lf 14698586323)) (lf 3359063) (lf 918828890439909420)) (node (node (lf 15235080355) (lf 138001461084222) (lf 15235080355) (lf 15235080355)) (lf 9224371956933029675210) (lf 12885426228) (lf 1026932871938015284)) (node (node (lf 1499191) (lf 1130522266477199422) (lf 1499191) (lf 1499191)) (lf 16711983305) (lf 1026906483658801180) (lf 9150539923744552026166))) (node (node (node (lf 11074117765) (lf 8855337980866691924032) (lf 11074117765) (lf 11074117765)) (node (lf 8412670172896167502018) (lf 14496743512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 206716307161176) (lf 136347495776296)) (node (node (lf 14563844233) (lf 9150539935839179931724) (lf 14563844233) (lf 14563844233)) (lf 1531272257522401300) (lf 3424613) (lf 94566456573996)) (node (node (lf 127005875298467) (lf 1130514566540247052) (lf 127005875298467) (lf 127005875298467)) (lf 122610245099727) (lf 131950724382778) (lf 117656200593460)) (node (node (lf 16711688377) (lf 84671522406426) (lf 16711688377) (lf 16711688377)) (lf 15906676909) (lf 7527172387765978988572) (lf 1035933474257109050))) (node (node (node (lf 95118293049477) (lf 8043744292016778559552) (lf 95118293049477) (lf 95118293049477)) (node (lf 120410282221763) (lf 14496235552) (lf 120410282221763) (lf 120410282221763)) (lf 1720444884563509310) (lf 7084369473998944649260)) (node (node (lf 981871590655615114) (lf 1035944469642133588) (lf 981871590655615114) (lf 981871590655615114)) (lf 9076798002144061571222) (lf 3457393) (lf 116553870164020)) (node (node (lf 3020251173) (lf 137999044313114) (lf 3020251173) (lf 3020251173)) (lf 15504023779) (lf 7527046286976412385308) (lf 8456585268)) (node (node (lf 368669) (lf 14496628824) (lf 368669) (lf 368669)) (lf 16175194289) (lf 94561490010152) (lf 963882476215304250))) (node (node (node (lf 11879456909) (lf 1035933475868033088) (lf 11879456909) (lf 11879456909)) (node (lf 1062970472097464460) (lf 118759605190744) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3522869) (lf 1080958476085575724)) (node (node (lf 120956816408716) (lf 1117010363788755030) (lf 120956816408716) (lf 120956816408716)) (lf 14564384981) (lf 3383707) (lf 105560230330420)) (node (node (lf 106114751766673) (lf 1130507971483648042) (lf 106114751766673) (lf 106114751766673)) (lf 9003074083391570215076) (lf 85769020932124) (lf 7896071254737473241142)) (node (node (lf 106115624272048) (lf 738667307118886924) (lf 106115624272048) (lf 106115624272048)) (lf 2023651) (lf 117653515960360) (lf 1035945568885194810)))) (node (node (node (node (lf 1204363) (lf 136347495776314) (lf 1204363) (lf 1204363)) (node (lf 117111747289283) (lf 855765297221861396) (lf 117111747289283) (lf 117111747289283)) (lf 8523800631) (lf 918839882200645672)) (node (node (lf 12282224791) (lf 8855419050058031251528) (lf 12282224791) (lf 12282224791)) (node (lf 14430134467) (lf 1071975470918910040) (lf 14430134467) (lf 14430134467)) (lf 3359067) (lf 954857687458938924)) (node (node (lf 1351717) (lf 138002266390602) (lf 1351717) (lf 1351717)) (lf 14832853205) (lf 119856096297012) (lf 112158642372660)) (node (node (lf 105015777091751) (lf 16846143582) (lf 105015777091751) (lf 105015777091751)) (lf 136354878750920) (lf 1116978477548388380) (lf 1026920777712959542))) (node (node (node (lf 13221798021) (lf 8412634137495366893632) (lf 13221798021) (lf 13221798021)) (node (lf 8412670172896167501956) (lf 101165404782618) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16712130777) (lf 900814488306352172)) (node (node (lf 118757323341960) (lf 8486484170782192386124) (lf 118757323341960) (lf 118757323341960)) (lf 121510330671253) (lf 3359079) (lf 864791188308672564)) (node (node (lf 162730942472228) (lf 137999045279770) (lf 162730942472228) (lf 162730942472228)) (lf 122610177982622) (lf 774704900767809564) (lf 1080983764853276724)) (node (node (lf 3959775259) (lf 101166076723236) (lf 3959775259) (lf 3959775259)) (lf 69826572574827) (lf 8486421093999130017820) (lf 105561572507706))) (node (node (node (lf 7526974222789667537028) (lf 8855401031261475225664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 981897982089117834) (lf 1071975465952673824) (lf 981897982089117834) (lf 981897982089117834)) (lf 3547567) (lf 819749697295401004)) (node (node (lf 18143888236565) (lf 116556689129556) (lf 18143888236565) (lf 18143888236565)) (lf 1777753) (lf 3424627) (lf 126450682773556)) (node (node (lf 95119232770189) (lf 138000118136864) (lf 95119232770189) (lf 95119232770189)) (lf 15504007331) (lf 774704904928591900) (lf 864791188308705334)) (node (node (lf 69823350956087) (lf 6051198665889813790732) (lf 69823350956087) (lf 69823350956087)) (lf 974931) (lf 918828887084204072) (lf 112157300195386))) (node (node (node (lf 10403111059) (lf 7822338331533634011208) (lf 10403111059) (lf 10403111059)) (node (lf 16040714443) (lf 999917875672891480) (lf 16040714443) (lf 16040714443)) (lf 3244351) (lf 7527136367765052981292)) (node (node (lf 12819095707) (lf 1080983765792981082) (lf 12819095707) (lf 12819095707)) (lf 136903762026697) (lf 3506559) (lf 918844280247222324)) (node (node (lf 105564995944592) (lf 1130534359763107882) (lf 105564995944592) (lf 105564995944592)) (lf 196820501061730) (lf 819740897981153308) (lf 7527172402059630149686)) (node (node (lf 12953518256) (lf 9395503116) (lf 12953518256) (lf 12953518256)) (lf 2056403) (lf 131948911951912) (lf 117656200593466)))) (node (node (node (node (lf 1597587) (lf 136347898544186) (lf 1597587) (lf 1597587)) (node (lf 125907840344261) (lf 1228832) (lf 125907840344261) (lf 125907840344261)) (lf 16712130791) (lf 105561572507688)) (node (node (lf 963870386419851410) (lf 1035937873914544200) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8043744303020015894674) (lf 8191327250706466537534) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3490139) (lf 981879285223211052)) (node (node (lf 55528894341157) (lf 138004682309742) (lf 55528894341157) (lf 55528894341157)) (lf 14832803997) (lf 136348770959412) (lf 1080980466318344244)) (node (node (lf 9076653869361651925158) (lf 1130534362850115672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1630363545429098570) (lf 7822284264148849655836) (lf 1080963974583681078))) (node (node (node (lf 1155211) (lf 9150503900445091135552) (lf 1155211) (lf 1155211)) (node (lf 13490495625) (lf 7969903251635556663322) (lf 13490495625) (lf 13490495625)) (lf 2056411) (lf 981879282806980652)) (node (node (lf 118759605043336) (lf 8486529206778466173004) (lf 118759605043336) (lf 118759605043336)) (lf 9003002017000365523092) (lf 3539303) (lf 963870381587218484)) (node (node (lf 163831125213227) (lf 138000119021610) (lf 163831125213227) (lf 163831125213227)) (lf 6376071201) (lf 1026906483658653724) (lf 1080989262411497524)) (node (node (lf 483381) (lf 972870987127914538) (lf 483381) (lf 483381)) (lf 16108085478) (lf 8043744272225569259548) (lf 981894675969933370))) (node (node (node (lf 1187979) (lf 8486484164185122619456) (lf 1187979) (lf 1187979)) (node (lf 1495237412451287052) (lf 7969786163542802956324) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3211553) (lf 900814488306401324)) (node (node (lf 1946378261) (lf 981902373625217110) (lf 1946378261) (lf 1946378261)) (lf 5973401673) (lf 3424633) (lf 8456192052)) (node (node (lf 1062946280693907620) (lf 2056224) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1603336999258325028) (lf 864776894657495068) (lf 963870381587251254)) (node (node (lf 105565935550622) (lf 81373255860236) (lf 105565935550622) (lf 105565935550622)) (lf 679987) (lf 1080958476085461032) (lf 963886874261880890))) (node (node (node (lf 1220629) (lf 9150503904843137646664) (lf 1220629) (lf 1220629)) (node (lf 7583932489) (lf 7969903260431649685546) (lf 7583932489) (lf 7583932489)) (lf 3227973) (lf 8855301941074556616748)) (node (node (lf 999903581552459926) (lf 16845553800) (lf 999903581552459926) (lf 999903581552459926)) (lf 1117012018962530504) (lf 1026906486276390940) (lf 1026930672914726964)) (node (node (lf 1466419) (lf 138001461477438) (lf 1466419) (lf 1466419)) (lf 16175128805) (lf 8412535038512355262492) (lf 900819988146356278)) (node (node (lf 14161633475) (lf 909828289194442764) (lf 14161633475) (lf 14161633475)) (lf 1728691) (lf 864791188308672552) (lf 1080983764853276730)))) (node (node (node (node (lf 10000343173) (lf 8043681241621995257920) (lf 10000343173) (lf 10000343173)) (node (lf 125908377247941) (lf 104465953898558) (lf 125908377247941) (lf 125908377247941)) (lf 16577781943) (lf 1117009263874179112)) (node (node (lf 12416376969) (lf 1080973870188331080) (lf 12416376969) (lf 12416376969)) (node (lf 48933972254741) (lf 8191327257303536304202) (lf 48933972254741) (lf 48933972254741)) (lf 3490145) (lf 1035922479409578028)) (node (node (lf 94569074278532) (lf 137999850504204) (lf 94569074278532) (lf 94569074278532)) (lf 6376087639) (lf 116557561364538) (lf 1026938369496236084)) (node (node (lf 9076653868811560468630) (lf 76974941011980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175177957) (lf 864776897476165660) (lf 954868679756480570))) (node (node (node (lf 1155085) (lf 8486457142587358347328) (lf 1155085) (lf 1155085)) (node (lf 58829979623499) (lf 118759604551712) (lf 58829979623499) (lf 58829979623499)) (lf 137455329968348) (lf 1080958476085526572)) (node (node (lf 120407194837147) (lf 8855401042256591503444) (lf 120407194837147) (lf 120407194837147)) (lf 135804653084887) (lf 3285391) (lf 100064014286900)) (node (node (lf 1417261) (lf 138002266505290) (lf 1417261) (lf 1417261)) (lf 1859683) (lf 6715389547731715719196) (lf 1117019159478976564)) (node (node (lf 532525) (lf 122058139828318) (lf 532525) (lf 532525)) (lf 1974385) (lf 8855464061865049227292) (lf 1080973869248479290))) (node (node (node (lf 1695883) (lf 8855464081656258527296) (lf 1695883) (lf 1695883)) (node (lf 121509793800333) (lf 1071957877390688292) (lf 121509793800333) (lf 121509793800333)) (lf 3260715) (lf 981879282807029804)) (node (node (lf 121506572230797) (lf 8486529212276024311894) (lf 121506572230797) (lf 121506572230797)) (lf 66526426865737) (lf 3539321) (lf 963875879145439284)) (node (node (lf 1450033) (lf 138001058660388) (lf 1450033) (lf 1450033)) (lf 15369789605) (lf 963856087936040988) (lf 100062672142390)) (node (node (lf 1581121) (lf 6272586616372495335436) (lf 1581121) (lf 1581121)) (lf 2007267) (lf 105557411659816) (lf 1080980466318344250))) (node (node (node (lf 117108525670547) (lf 8855392028460266979400) (lf 117108525670547) (lf 117108525670547)) (node (lf 5839167571) (lf 8191327243009885143088) (lf 5839167571) (lf 5839167571)) (lf 3391829) (lf 8412616112101741101100)) (node (node (lf 12013838499) (lf 16845684872) (lf 12013838499) (lf 12013838499)) (lf 1558297154224275530) (lf 94567328546860) (lf 109959619084340)) (node (node (lf 12282388627) (lf 138003206307928) (lf 12282388627) (lf 12282388627)) (lf 16175128777) (lf 918820090991296540) (lf 8043699250522946633782)) (node (node (lf 46734412161093) (lf 747682210471165972) (lf 46734412161093) (lf 46734412161093)) (lf 2007253) (lf 112155286781992) (lf 1080989262411497530))))) (node (node (node (node (node (lf 1204357) (lf 1117019159478976570) (lf 1204357) (lf 1204357)) (node (lf 1459221259950293061) (lf 738671705165398036) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 8121147447) (lf 136347495383080)) (node (node (lf 954848892909928580) (lf 963880279876485192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14295916739) (lf 999906881764573252) (lf 14295916739) (lf 14295916739)) (lf 3408215) (lf 8412670155297269645356)) (node (node (lf 12013887651) (lf 138001863737412) (lf 12013887651) (lf 12013887651)) (lf 9224371956933029675162) (lf 13690830900) (lf 1035940071326974004)) (node (node (lf 1396180759832092722) (lf 1130525565012131902) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 16712081609) (lf 1035913683047759900) (lf 954863185017077814))) (node (node (node (lf 13221601413) (lf 9150485886046581620800) (lf 13221601413) (lf 13221601413)) (node (lf 7822338331541218279556) (lf 738675003700281370) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 25233924214) (lf 819749693805723692)) (node (node (lf 14564139157) (lf 954875279644983372) (lf 14564139157) (lf 14564139157)) (lf 119311307530389) (lf 3457381) (lf 1080958477025542188)) (node (node (lf 12215181474) (lf 1130525561656688652) (lf 12215181474) (lf 12215181474)) (lf 122610245099679) (lf 136348770959418) (lf 1026940568519524404)) (node (node (lf 136352328261814) (lf 101165405634586) (lf 136352328261814) (lf 136352328261814)) (lf 15906480301) (lf 8486403079600620503068) (lf 105560230330426))) (node (node (node (lf 112710479093893) (lf 8412679173491640680512) (lf 112710479093893) (lf 112710479093893)) (node (lf 927853687049044106) (lf 972888576092618784) (lf 927853687049044106) (lf 927853687049044106)) (lf 3449251) (lf 7379517379178834346028)) (node (node (lf 981870491076804746) (lf 8855473099850629562452) (lf 981870491076804746) (lf 981870491076804746)) (lf 1108004270019068054) (lf 3482023) (lf 117653516009524)) (node (node (lf 3288703013) (lf 137999850618906) (lf 3288703013) (lf 3288703013)) (lf 15369789635) (lf 7822194192156302082076) (lf 1117024657037197364)) (node (node (lf 1564735) (lf 14899282014) (lf 1564735) (lf 1564735)) (lf 16175177905) (lf 94561892663336) (lf 981896874993221690))) (node (node (node (lf 11879456905) (lf 1116998268758081600) (lf 11879456905) (lf 11879456905)) (node (lf 8707854107422429315212) (lf 122058140074078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3359031) (lf 1116987273641410604)) (node (node (lf 990878240020267148) (lf 1035947768177016922) (lf 990878240020267148) (lf 990878240020267148)) (lf 136903762043081) (lf 3408255) (lf 1080969471201902644)) (node (node (lf 132504104607917) (lf 16845717546) (lf 132504104607917) (lf 132504104607917)) (lf 1892455) (lf 1080949679992504348) (lf 8412580088802280210486)) (node (node (lf 106115624272048) (lf 765688905285763084) (lf 106115624272048) (lf 106115624272048)) (lf 2023635) (lf 119852807651368) (lf 117654858416186)))) (node (node (node (node (lf 1335435) (lf 8456585274) (lf 1335435) (lf 1335435)) (node (lf 125907840311491) (lf 9932374036) (lf 125907840311491) (lf 125907840311491)) (lf 7986798679) (lf 954868679756480552)) (node (node (lf 14429708439) (lf 981894678385999944) (lf 14429708439) (lf 14429708439)) (node (lf 14430134419) (lf 1071978769453793374) (lf 14430134419) (lf 14430134419)) (lf 3391835) (lf 8412679162496524402732)) (node (node (lf 29140078370853) (lf 134704671031384) (lf 29140078370853) (lf 29140078370853)) (lf 14832853197) (lf 868404) (lf 963886874261880884)) (node (node (lf 100617327796375) (lf 16846274670) (lf 100617327796375) (lf 100617327796375)) (lf 136355549855944) (lf 85770363158556) (lf 1026920779055136822))) (node (node (node (lf 7231862348606289805445) (lf 8486421113790339317824) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 5973286981) (lf 855768595756744730) (lf 5973286981) (lf 5973286981)) (lf 16712130745) (lf 918828887084269612)) (node (node (lf 118759605059732) (lf 981896876067078220) (lf 118759605059732) (lf 118759605059732)) (lf 9003002018649834406084) (lf 3408231) (lf 900819985864507444)) (node (node (lf 19864559652) (lf 16845553696) (lf 19864559652) (lf 19864559652)) (lf 122610177917086) (lf 85765396955164) (lf 1117012562409111604)) (node (node (lf 34638576115755) (lf 855774098281185316) (lf 34638576115755) (lf 34638576115755)) (lf 69826572574823) (lf 918820093004709916) (lf 918844280247222330))) (node (node (node (lf 7527046280383705464964) (lf 9150548936441364922432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 5167996997) (lf 972868789983707172) (lf 5167996997) (lf 5167996997)) (lf 3383707) (lf 8855256905078282829868)) (node (node (lf 18143888236557) (lf 1080980467258097748) (lf 18143888236557) (lf 18143888236557)) (lf 5973401685) (lf 3252619) (lf 7114014772)) (node (node (lf 97318390243469) (lf 138000520839200) (lf 97318390243469) (lf 97318390243469)) (lf 1876069) (lf 8855211860285916020764) (lf 900819985864540214)) (node (node (lf 69823216705591) (lf 6272559594774731063308) (lf 69823216705591) (lf 69823216705591)) (lf 974899) (lf 954857684640038952) (lf 1080976068271767610))) (node (node (node (lf 12013723795) (lf 8043699260418551283784) (lf 12013723795) (lf 12013723795)) (node (lf 16040845519) (lf 1071978768245833822) (lf 16040845519) (lf 16040845519)) (lf 3277119) (lf 8412580083304722071596)) (node (node (lf 14966579355) (lf 1117012562812010586) (lf 14966579355) (lf 14966579355)) (lf 14564368585) (lf 85771235524636) (lf 954873077803057204)) (node (node (lf 131954281685164) (lf 1130507971886301232) (lf 131954281685164) (lf 131954281685164)) (lf 15504007335) (lf 7084369465202851627036) (lf 7822320307239519846454)) (node (node (lf 13624713411) (lf 828752500785184780) (lf 13624713411) (lf 13624713411)) (lf 2056371) (lf 136347495333928) (lf 1026940568519524410)))) (node (node (node (node (lf 1597603) (lf 7527172407557188288576) (lf 1597603) (lf 1597603)) (node (lf 125908377215173) (lf 765702106673135652) (lf 125908377215173) (lf 125908377215173)) (lf 16712130775) (lf 1117002666804314152)) (node (node (lf 10134659209) (lf 1080973869248757832) (lf 10134659209) (lf 10134659209)) (node (lf 1744981) (lf 118760409858116) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 8855464070661142249516)) (node (node (lf 1315106070263595045) (lf 1130484879725854732) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 14832738461) (lf 100064886734902) (lf 1117009263874179124)) (node (node (lf 9076653869361651925142) (lf 1130534363252768862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1630363545429098538) (lf 8043645193033766928412) (lf 1116992771602710582))) (node (node (node (lf 1269899) (lf 918839885556187200) (lf 1269899) (lf 1269899)) (node (lf 14564270217) (lf 855774093314916384) (lf 14564270217) (lf 14564270217)) (lf 2056429) (lf 1026915279751774252)) (node (node (lf 1269787) (lf 9150666036628746534988) (lf 1269787) (lf 1269787)) (lf 9003002018649834291348) (lf 3391851) (lf 1026920777309929524)) (node (node (lf 11544125578) (lf 138000521674800) (lf 11544125578) (lf 11544125578)) (lf 778273) (lf 85769020833820) (lf 1117018059967332404)) (node (node (lf 483373) (lf 1507464) (lf 483373) (lf 483373)) (lf 16108085454) (lf 8412679153700431380508) (lf 1026930672914726970))) (node (node (node (lf 1302673) (lf 8855419045659984740416) (lf 1302673) (lf 1302673)) (node (lf 121509793849541) (lf 909828290805055524) (lf 121509793849541) (lf 121509793849541)) (lf 3227941) (lf 918828887084318764)) (node (node (lf 18143888187405) (lf 8855419057754612645974) (lf 18143888187405) (lf 18143888187405)) (lf 8120901719) (lf 3449251) (lf 900825483422728244)) (node (node (lf 1062946280693907596) (lf 138002265882656) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1603336999258325028) (lf 900805692213329948) (lf 981884780365168694)) (node (node (lf 12886466742) (lf 693636815382593548) (lf 12886466742) (lf 12886466742)) (lf 1666396739890462770) (lf 1116987273641295912) (lf 981901273039798330))) (node (node (node (lf 46732801187861) (lf 7896161336625625464904) (lf 46732801187861) (lf 46732801187861)) (node (lf 925773) (lf 12349472816) (lf 925773) (lf 925773)) (lf 3244363) (lf 9150449846254446313516)) (node (node (lf 158333969637404) (lf 137999045165082) (lf 158333969637404) (lf 158333969637404)) (lf 1794139) (lf 85771235967004) (lf 1035937872303685684)) (node (node (lf 3691421747) (lf 138001864130628) (lf 3691421747) (lf 3691421747)) (lf 16711999717) (lf 819740902544556060) (lf 9150485880549023481910)) (node (node (lf 15235375299) (lf 7453340366678639755276) (lf 15235375299) (lf 15235375299)) (lf 9224480056518695862450) (lf 100064014286888) (lf 1117012562409111610)))) (node (node (node (node (lf 11074084997) (lf 8412616123096857378880) (lf 11074084997) (lf 11074084997)) (node (lf 117111747289221) (lf 107764488781892) (lf 117111747289221) (lf 117111747289221)) (lf 16577650871) (lf 1117010363385823272)) (node (node (lf 14563860617) (lf 1117002667207360584) (lf 14563860617) (lf 14563860617)) (lf 1531272257522516036) (lf 3514795) (lf 8855473077860397006892)) (node (node (lf 125355869642914) (lf 1130496974353940492) (lf 125355869642914) (lf 125355869642914)) (lf 8523604059) (lf 119856096297018) (lf 1035945568885194804)) (node (node (lf 12953526455) (lf 693635715602530324) (lf 12953526455) (lf 12953526455)) (lf 16175177933) (lf 8855301932278463594524) (lf 963875879145439290))) (node (node (node (lf 147337511141389) (lf 8855392024062220468288) (lf 147337511141389) (lf 147337511141389)) (node (lf 181425459003467) (lf 972881979022753824) (lf 181425459003467) (lf 181425459003467)) (lf 69826438225983) (lf 1116987273641361452)) (node (node (lf 120407060603027) (lf 9150548947436481200212) (lf 120407060603027) (lf 120407060603027)) (lf 135804653068439) (lf 3375473) (lf 105557411708980)) (node (node (lf 26941055131685) (lf 134704671146072) (lf 26941055131685) (lf 26941055131685)) (lf 6913040483) (lf 774704901707366428) (lf 126452293746740)) (node (node (lf 532509) (lf 12751798334) (lf 532509) (lf 532509)) (lf 7584210993) (lf 1026906485403975708) (lf 1117002666804314170))) (node (node (node (lf 1695903) (lf 1026926276613275712) (lf 1695903) (lf 1695903)) (node (lf 1062970472097464516) (lf 8191327236412815376420) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3391797) (lf 1026915279751823404)) (node (node (lf 121506572181645) (lf 1026938369899003990) (lf 121506572181645) (lf 121506572181645)) (lf 8120901705) (lf 3219847) (lf 981890277923356724)) (node (node (lf 35737416605737) (lf 2056358) (lf 35737416605737) (lf 35737416605737)) (lf 15906676933) (lf 981870486713958428) (lf 1080963973643714614)) (node (node (lf 4362592289) (lf 828747003226963980) (lf 4362592289) (lf 4362592289)) (lf 2007251) (lf 109955995041832) (lf 1117009263874179130))) (node (node (node (lf 10537312389) (lf 9150539933640156676168) (lf 10537312389) (lf 10537312389)) (node (lf 6107603027) (lf 8781623053369664536624) (lf 6107603027) (lf 6107603027)) (lf 3424597) (lf 9150485875051465343020)) (node (node (lf 15235063971) (lf 138000118906922) (lf 15235063971) (lf 15235063971)) (lf 1558297154224275482) (lf 94567328596012) (lf 954875276826345524)) (node (node (lf 100067571941522) (lf 138003608961118) (lf 100067571941522) (lf 100067571941522)) (lf 16711999689) (lf 954848888547131420) (lf 918834386655871030)) (node (node (lf 55530505183301) (lf 6272586620770541846548) (lf 55530505183301) (lf 55530505183301)) (lf 2023543) (lf 116553870164008) (lf 1117018059967332410))))) (node (node (node (node (node (lf 1335429) (lf 126452293746746) (lf 1335429) (lf 1335429)) (node (lf 117111478853827) (lf 765693303332274196) (lf 117111478853827) (lf 117111478853827)) (lf 8523800679) (lf 8456192040)) (node (node (lf 12282159251) (lf 8486484168583169130568) (lf 12282159251) (lf 12282159251)) (node (lf 14295916691) (lf 14497022040) (lf 14295916691) (lf 14295916691)) (lf 3424599) (lf 8486457131592242069548)) (node (node (lf 15235113123) (lf 2007176) (lf 15235113123) (lf 15235113123)) (lf 9224371956933029609626) (lf 112159514787892) (lf 1080976068271767604)) (node (node (lf 1396180759832092722) (lf 1130534361105285182) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 136355549855972) (lf 85769020981276) (lf 8412679167994082541622))) (node (node (node (lf 11074183301) (lf 900825487046672448) (lf 11074183301) (lf 11074183301)) (node (lf 8412634141899923931268) (lf 91269800132634) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 206716307161176) (lf 94561892728876)) (node (node (lf 14564139145) (lf 8412679180088710447180) (lf 14564139145) (lf 14564139145)) (lf 121510330785989) (lf 3506533) (lf 1116987274044571692)) (node (node (lf 15436406946) (lf 1130488178797658132) (lf 15436406946) (lf 15436406946)) (lf 122610177982670) (lf 119859653066816) (lf 1035947767908483124)) (node (node (lf 4228341803) (lf 11141185568) (lf 4228341803) (lf 4228341803)) (lf 1957999) (lf 8855337961075482624028) (lf 1080969471201902650))) (node (node (node (lf 112711552966797) (lf 8486466149786613104704) (lf 112711552966797) (lf 112711552966797)) (node (lf 981897982156300426) (lf 999910174259494944) (lf 981897982156300426) (lf 981897982156300426)) (lf 3482023) (lf 8412535047308448284716)) (node (node (lf 981871590588432522) (lf 1035944470984310868) (lf 981871590588432522) (lf 981871590588432522)) (lf 1108007568621101206) (lf 3359091) (lf 119852807700532)) (node (node (lf 3288702989) (lf 16845586458) (lf 3288702989) (lf 3288702989)) (lf 15369789603) (lf 8412490002516081475612) (lf 131949851967540)) (node (node (lf 35738356244535) (lf 999917873659625560) (lf 35738356244535) (lf 35738356244535)) (lf 132507124990128) (lf 864785690750451752) (lf 1026932871938015290))) (node (node (node (lf 10403094675) (lf 105561572851776) (lf 10403094675) (lf 10403094675)) (node (lf 1062970472097415308) (lf 130854233096302) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3424567) (lf 94566456180780)) (node (node (lf 120956816359564) (lf 8855473103149164445786) (lf 120956816359564) (lf 120956816359564)) (lf 14564384969) (lf 3441023) (lf 1116998268757737524)) (node (node (lf 132503030833297) (lf 1130514568553513002) (lf 132503030833297) (lf 132503030833297)) (lf 1612353545167495266) (lf 1116978477548339228) (lf 8486367065097252634678)) (node (node (lf 12953567416) (lf 101164465258508) (lf 12953567416) (lf 12953567416)) (lf 2023603) (lf 125351036878888) (lf 1080981565829988410)))) (node (node (node (node (lf 1597579) (lf 1117024657037197370) (lf 1597579) (lf 1597579)) (node (lf 125908377182403) (lf 118757188632596) (lf 125908377182403) (lf 125908377182403)) (lf 7986798647) (lf 1026926274868150312)) (node (node (lf 14429905047) (lf 1035937872572366920) (lf 14429905047) (lf 14429905047)) (node (lf 14698569923) (lf 107764890763326) (lf 14698569923) (lf 14698569923)) (lf 3440987) (lf 8486484153190006341676)) (node (node (lf 55528357437477) (lf 138003205914712) (lf 55528357437477) (lf 55528357437477)) (lf 14832853149) (lf 9329000500) (lf 1026937269984591924)) (node (node (lf 105015642742935) (lf 1130525565817438282) (lf 105015642742935) (lf 105015642742935)) (lf 136355549839560) (lf 7379562406379015110684) (lf 1035927978309894198))) (node (node (node (lf 13490004101) (lf 918839884214009920) (lf 13490004101) (lf 13490004101)) (node (lf 14564270277) (lf 10335027226) (lf 14564270277) (lf 14564270277)) (lf 16711884985) (lf 954857684640104492)) (node (node (lf 972878684649324680) (lf 8855419052257054507084) (lf 972878684649324680) (lf 972878684649324680)) (lf 9003002018649834406036) (lf 3424615) (lf 918834384642424884)) (node (node (lf 1400875) (lf 137999716368420) (lf 1400875) (lf 1400875)) (lf 122609909481630) (lf 85765799608348) (lf 119855223881780)) (node (node (lf 34638576050203) (lf 12349390984) (lf 34638576050203) (lf 34638576050203)) (lf 69826438324327) (lf 8855355975473992138780) (lf 954873077803057210))) (node (node (node (lf 7527046286980976582794) (lf 963875881829974080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 5167996941) (lf 828755800930730020) (lf 5167996941) (lf 5167996941)) (lf 3195149) (lf 819749698637578284)) (node (node (lf 2214830107) (lf 1117009264277127252) (lf 2214830107) (lf 2214830107)) (lf 48934106603593) (lf 3375481) (lf 131948912001076)) (node (node (lf 130303739076749) (lf 16845832224) (lf 130303739076749) (lf 130303739076749)) (lf 195719848542276) (lf 819740897712701468) (lf 918834384642457654)) (node (node (lf 1432179870104240182) (lf 828743704692031500) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 811091) (lf 981879282806915112) (lf 1117004865827602490))) (node (node (node (lf 14161240211) (lf 8486421118188385828936) (lf 14161240211) (lf 14161240211)) (node (lf 130856783569098) (lf 972878685991010346) (lf 130856783569098) (lf 130856783569098)) (lf 3309887) (lf 8486367059599694495788)) (node (node (lf 12819095703) (lf 1117019159881777254) (lf 12819095703) (lf 12819095703)) (lf 16711885013) (lf 85771235573788) (lf 963880277192015924)) (node (node (lf 131953275011216) (lf 1130514568956166192) (lf 131953275011216) (lf 131953275011216)) (lf 16040911015) (lf 7379517370382741323804) (lf 8043681236124437119030)) (node (node (lf 14161584323) (lf 7969732107153134878732) (lf 14161584323) (lf 14161584323)) (lf 1859795) (lf 8456142888) (lf 1035947767908483130)))) (node (node (node (node (lf 873787397950750852) (lf 7822320312737077985344) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 117111478853765) (lf 101166076837924) (lf 117111478853765) (lf 117111478853765)) (lf 16712130743) (lf 1117004865827602472)) (node (node (lf 12416376981) (lf 109959619362888) (lf 12416376981) (lf 12416376981)) (node (lf 48933972369477) (lf 8191327254005001420868) (lf 48933972369477) (lf 48933972369477)) (lf 3408225) (lf 9150611975841031946284)) (node (node (lf 125905692565667) (lf 1130488178260787212) (lf 125905692565667) (lf 125905692565667)) (lf 995415378645057692) (lf 109960491499578) (lf 116556688949300)) (node (node (lf 9076626847213796245654) (lf 666609719791747084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1630363545428901930) (lf 8412580074508629049372) (lf 900825483422728250))) (node (node (node (lf 1400971) (lf 7896161332227578953792) (lf 1400971) (lf 1400971)) (node (lf 118760746287240) (lf 999889283538255904) (lf 118760746287240) (lf 118760746287240)) (lf 2056413) (lf 1035922479140732972)) (node (node (lf 50031738724379) (lf 1117004866230616140) (lf 50031738724379) (lf 50031738724379)) (lf 12618104422856315822162) (lf 3441003) (lf 1035927976698888244)) (node (node (lf 94569476931722) (lf 16845832342) (lf 94569476931722) (lf 94569476931722)) (lf 729121) (lf 85770363011100) (lf 125352782102580)) (node (node (lf 483357) (lf 111063023550538) (lf 483357) (lf 483357)) (lf 131957436235982) (lf 963856090620674076) (lf 1035937872303685690))) (node (node (node (lf 1695889) (lf 9150566950839874437184) (lf 1695889) (lf 1695889)) (node (lf 130305886871749) (lf 972878685588357156) (lf 130305886871749) (lf 130305886871749)) (lf 3408169) (lf 954857684640153644)) (node (node (lf 2214830101) (lf 9150566962934502342742) (lf 2214830101) (lf 2214830101)) (lf 5973385289) (lf 3473785) (lf 918839882200645684)) (node (node (lf 1062944631225090188) (lf 138003608223776) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 195719848296484) (lf 918820090991247388) (lf 1026920777309962294)) (node (node (lf 12886466718) (lf 6051225687487578062860) (lf 12886466718) (lf 12886466718)) (lf 2023669) (lf 94566456066088) (lf 1035944469373550650))) (node (node (node (lf 10537312403) (lf 8486457146985404858440) (lf 10537312403) (lf 10537312403)) (node (lf 925769) (lf 972878686393663536) (lf 925769) (lf 925769)) (lf 3391821) (lf 864785694911365164)) (node (node (lf 11208532131) (lf 16845439008) (lf 11208532131) (lf 11208532131)) (lf 52232909905995) (lf 13690830888) (lf 1080973869248479284)) (node (node (lf 3959873587) (lf 2007224) (lf 3959873587) (lf 3959873587)) (lf 15504023753) (lf 864776894657544220) (lf 900819989488533558)) (node (node (lf 1017928978064244931) (lf 118756651761676) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 2040053) (lf 105557411708968) (lf 119855223881786)))) (node (node (node (node (lf 13221568645) (lf 8486403099391829803072) (lf 13221568645) (lf 13221568645)) (node (lf 125907840311429) (lf 1507478) (lf 125907840311429) (lf 125907840311429)) (lf 1117028512710705334) (lf 1117018059967332392)) (node (node (lf 14564139159) (lf 8486457149184428113996) (lf 14564139159) (lf 14564139159)) (lf 1531272257522515988) (lf 3375461) (lf 1035922480751755308)) (node (node (lf 125355399856260) (lf 1130500272888872972) (lf 125355399856260) (lf 125355399856260)) (lf 8523604055) (lf 15301640250) (lf 1080981565829988404)) (node (node (lf 136902151184567) (lf 81372987523092) (lf 136902151184567) (lf 136902151184567)) (lf 16175177901) (lf 9150449837458353291292) (lf 981890277923356730))) (node (node (node (lf 95118293082253) (lf 9150539929242110165056) (lf 95118293082253) (lf 95118293082253)) (node (lf 181426532745291) (lf 999903577189629984) (lf 181426532745291) (lf 181426532745291)) (lf 1720444884563640414) (lf 94566456131628)) (node (node (lf 711654513434574986) (lf 963886876946251860) (lf 711654513434574986) (lf 711654513434574986)) (lf 1108007568621101266) (lf 3408241) (lf 109955995090996)) (node (node (lf 3288703019) (lf 138003206029400) (lf 3288703019) (lf 3288703019)) (lf 7181475939) (lf 7084324429206577840156) (lf 131948912394292)) (node (node (lf 434221) (lf 972881982244192318) (lf 434221) (lf 434221)) (lf 202317723713584) (lf 1035913684658733084) (lf 109959619084346))) (node (node (node (lf 113260302041226) (lf 8855473088855513284672) (lf 113260302041226) (lf 113260302041226)) (node (lf 990904631520952460) (lf 104465954029630) (lf 990904631520952460) (lf 990904631520952460)) (lf 3473717) (lf 1035922479140782124)) (node (node (lf 86321998758028) (lf 1035945570495938646) (lf 86321998758028) (lf 86321998758028)) (lf 119311441764553) (lf 3416479) (lf 1026926274868150324)) (node (node (lf 62125695672361) (lf 138004682555502) (lf 62125695672361) (lf 62125695672361)) (lf 15369543845) (lf 1026906483658752028) (lf 1116992771199549494)) (node (node (lf 35738356162593) (lf 7010456379322219577356) (lf 35738356162593) (lf 35738356162593)) (lf 2007219) (lf 112155286732840) (lf 116556688949306))) (node (node (node (lf 14295474325) (lf 954873080621727816) (lf 14295474325) (lf 14295474325)) (node (lf 6107619411) (lf 12752191550) (lf 6107619411) (lf 6107619411)) (lf 3473749) (lf 8412634126500250615852)) (node (node (lf 11476983971) (lf 138000521560112) (lf 11476983971) (lf 11476983971)) (lf 1558295504352788506) (lf 100064886702132) (lf 963882476215304244)) (node (node (lf 3557072917) (lf 138004682702958) (lf 3557072917) (lf 3557072917)) (lf 16712081637) (lf 963856087936090140) (lf 918834387998048310)) (node (node (lf 55531042054213) (lf 828747003763834900) (lf 55531042054213) (lf 55531042054213)) (lf 8523817079) (lf 119852807700520) (lf 125352782102586))))) (node (node (node (node (node (lf 1597573) (lf 131948912394298) (lf 1597573) (lf 1597573)) (node (lf 125907571876035) (lf 101165002129428) (lf 125907571876035) (lf 125907571876035)) (lf 8523800663) (lf 900825483422728232)) (node (node (lf 14429642899) (lf 981894677043822664) (lf 14429642899) (lf 14429642899)) (node (lf 14698602707) (lf 999917876880851032) (lf 14698602707) (lf 14698602707)) (lf 3490135) (lf 9150539918246993887276)) (node (node (lf 8338730055520019054755) (lf 2056328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9224362949183415074970) (lf 116557561364532) (lf 1117004865827602484)) (node (node (lf 170432221601842) (lf 16845979722) (lf 170432221601842) (lf 170432221601842)) (lf 131956832239816) (lf 1080949679992553500) (lf 963870384271835190))) (node (node (node (lf 13221666949) (lf 7896125303430559924288) (lf 13221666949) (lf 13221666949)) (node (lf 8412670170696942895236) (lf 765696601867157530) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 25233924184) (lf 864785690750517292)) (node (node (lf 101165137297544) (lf 9150548943038434689100) (lf 101165137297544) (lf 101165137297544)) (lf 119311307415701) (lf 3539301) (lf 100059450884148)) (node (node (lf 15436529831) (lf 137998641659924) (lf 15436529831) (lf 15436529831)) (lf 1004422578034032798) (lf 981890281211904064) (lf 119853881704500)) (node (node (lf 4228341787) (lf 1114144) (lf 4228341787) (lf 4228341787)) (lf 62129856929895) (lf 8412634117704157593628) (lf 1116998268757737530))) (node (node (node (lf 6346382602072256233604) (lf 963875880487796800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 981896882577490058) (lf 999917870841004064) (lf 981896882577490058) (lf 981896882577490058)) (lf 3514795) (lf 8486322023603420708908)) (node (node (lf 1286173) (lf 1080980466318524500) (lf 1286173) (lf 1286173)) (lf 1108007568553951382) (lf 3391859) (lf 125351036928052)) (node (node (lf 97318390292621) (lf 16845684768) (lf 97318390292621) (lf 97318390292621)) (lf 15504007363) (lf 8486276978811053899804) (lf 136347898544180)) (node (node (lf 69823350956091) (lf 1071975467697684568) (lf 69823350956091) (lf 69823350956091)) (lf 974947) (lf 900814488306286632) (lf 1035940071326974010))) (node (node (node (lf 12013707411) (lf 1080969472141819968) (lf 12013707411) (lf 12013707411)) (node (lf 14966972619) (lf 972881984257458238) (lf 14966972619) (lf 14966972619)) (lf 3522871) (lf 7379562415175108132908)) (node (node (lf 10671579287) (lf 1080983764853407834) (lf 10671579287) (lf 10671579287)) (lf 16711885015) (lf 3473791) (lf 105561572507700)) (node (node (lf 132504104607889) (lf 1130525563669954602) (lf 132504104607889) (lf 132504104607889)) (lf 1612353545167495266) (lf 85770363109404) (lf 864791191127326774)) (node (node (lf 12953567408) (lf 855760899175350284) (lf 12953567408) (lf 12953567408)) (lf 2056419) (lf 126450682724392) (lf 1117010363385823290)))) (node (node (node (node (lf 1335443) (lf 131949851967546) (lf 1335443) (lf 1335443)) (node (lf 117111747322053) (lf 8781623037976501747732) (lf 117111747322053) (lf 117111747322053)) (lf 7986667575) (lf 105560230330408)) (node (node (lf 118209782210711) (lf 8855473093253559795784) (lf 118209782210711) (lf 118209782210711)) (node (lf 14698569875) (lf 118760007204926) (lf 14698569875) (lf 14698569875)) (lf 3473755) (lf 981879283881033772)) (node (node (lf 55528894308389) (lf 138003608567902) (lf 55528894308389) (lf 55528894308389)) (lf 14832804045) (lf 131950724382772) (lf 1035944469373550644)) (node (node (lf 7010591510958326464662) (lf 1130534361910591562) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 61030076604459) (lf 7527136358968959959068) (lf 100064014712886))) (node (node (node (lf 109960827576452) (lf 8855355995265201438784) (lf 109960827576452) (lf 109960827576452)) (node (lf 119310502109321) (lf 7969732114849716273178) (lf 119310502109321) (lf 119310502109321)) (lf 1121531563521802424) (lf 963864884029063212)) (node (node (lf 118759605059720) (lf 981896877409255500) (lf 118759605059720) (lf 118759605059720)) (lf 9002984002601856041108) (lf 3457383) (lf 954863182198259764)) (node (node (lf 58827831877675) (lf 16845684886) (lf 58827831877675) (lf 58827831877675)) (lf 778329) (lf 864776894657396764) (lf 1035953265466703924)) (node (node (lf 532539) (lf 118758396985432) (lf 532539) (lf 532539)) (lf 132507192058063) (lf 9150503880653881835548) (lf 963880277192015930))) (node (node (node (lf 7527046286980775231620) (lf 8412697187890150195264) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 5167947789) (lf 828759099465662500) (lf 5167947789) (lf 5167947789)) (lf 3293467) (lf 864785690750566444)) (node (node (lf 15944730714125) (lf 8412697199984778100822) (lf 15944730714125) (lf 15944730714125)) (lf 66526426882133) (lf 3408249) (lf 136347495383092)) (node (node (lf 792728653582860428) (lf 138001460477984) (lf 792728653582860428) (lf 792728653582860428)) (lf 195719848542244) (lf 85765799706652) (lf 954863182198292534)) (node (node (lf 106115691372703) (lf 7010429357724455305228) (lf 106115691372703) (lf 106115691372703)) (lf 811059) (lf 1026915279751708712) (lf 112158642372666))) (node (node (node (lf 7748434236364146507923) (lf 918844282260521032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 630857) (lf 8781505956480817807402) (lf 630857) (lf 630857)) (lf 3547567) (lf 864785693569187884)) (node (node (lf 14966841503) (lf 136347898544234) (lf 14966841503) (lf 14966841503)) (lf 16711885001) (lf 918820095219302428) (lf 981894675969933364)) (node (node (lf 131954281685136) (lf 1130525564072607792) (lf 131954281685136) (lf 131954281685136)) (lf 1108016365720846502) (lf 7527091322972686172188) (lf 8486403093894271664182)) (node (node (lf 15235326147) (lf 882806691430170636) (lf 15235326147) (lf 15235326147)) (lf 1859763) (lf 100059450884136) (lf 119853881704506)))) (node (node (node (node (lf 9463472261) (lf 7896107289032050409536) (lf 9463472261) (lf 9463472261)) (node (lf 125907571875973) (lf 909820593284137002) (lf 125907571875973) (lf 125907571875973)) (lf 16577781975) (lf 963886874261880872)) (node (node (lf 14563860629) (lf 9150666034429723279432) (lf 14563860629) (lf 14563860629)) (node (lf 46734814781461) (lf 122060286967896) (lf 46734814781461) (lf 46734814781461)) (lf 3440993) (lf 1026915281496997932)) (node (node (lf 125905692565637) (lf 137998104789004) (lf 125905692565637) (lf 125905692565637)) (lf 1826911) (lf 112159514787898) (lf 981902372551442484)) (node (node (lf 9076653869361651826838) (lf 693631317556019212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1630361895557480490) (lf 8486367050803601473564) (lf 918839882200645690))) (node (node (node (lf 1663115) (lf 8412670166292385923136) (lf 1663115) (lf 1663115)) (node (lf 1663051) (lf 1507360) (lf 1663051) (lf 1663051)) (lf 1941725) (lf 94565113954348)) (node (node (lf 155035032059931) (lf 8043744303011894837332) (lf 155035032059931) (lf 155035032059931)) (lf 1540295949653041234) (lf 3457387) (lf 1080963973643681844)) (node (node (lf 11476942986) (lf 2007190) (lf 11476942986) (lf 11476942986)) (lf 193520355442720) (lf 774704901304713244) (lf 1080990361923141684)) (node (node (lf 532533) (lf 118759604944984) (lf 532533) (lf 532533)) (lf 16040902862) (lf 981870489130188828) (lf 109958276907066))) (node (node (node (lf 1302667) (lf 981890280339488832) (lf 1302667) (lf 1302667)) (node (lf 112713566560397) (lf 999900283352629284) (lf 112713566560397) (lf 112713566560397)) (lf 3457321) (lf 963864884029112364)) (node (node (lf 86322065875085) (lf 981902374967394390) (lf 86322065875085) (lf 86322065875085)) (lf 8120901717) (lf 3506553) (lf 954868679756480564)) (node (node (lf 1062946280693858444) (lf 138004682096672) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15369789637) (lf 954848888547082268) (lf 1035927976698921014)) (node (node (lf 12819284126) (lf 747682209934295052) (lf 12819284126) (lf 12819284126)) (lf 2056437) (lf 3892740136) (lf 116555346772026))) (node (node (node (lf 14295408787) (lf 954873079279550536) (lf 14295408787) (lf 14295408787)) (node (lf 1728595) (lf 7969876242132420296752) (lf 1728595) (lf 1728595)) (lf 3375445) (lf 7896107278036934131756)) (node (node (lf 11476967587) (lf 137999716253732) (lf 11476967587) (lf 11476967587)) (lf 52232909840411) (lf 11543150636) (lf 1117002666804314164)) (node (node (lf 12282388643) (lf 2056376) (lf 12282388643) (lf 12282388643)) (lf 16712081639) (lf 900805692213379100) (lf 7896125297933001785398)) (node (node (lf 1613893) (lf 6051225691885624573972) (lf 1613893) (lf 1613893)) (lf 2007269) (lf 109955995090984) (lf 125351439925306)))) (node (node (node (node (lf 10000375941) (lf 900825485704495168) (lf 10000375941) (lf 10000375941)) (node (lf 125908377182341) (lf 122058139943006) (lf 125908377182341) (lf 125908377182341)) (lf 2039929) (lf 125352782102568)) (node (node (lf 12416360585) (lf 8855392030659290234956) (lf 12416360585) (lf 12416360585)) (lf 1531270608053633044) (lf 3391845) (lf 1080958476085968940)) (node (node (lf 125355869642884) (lf 1130507969470382092) (lf 125355869642884) (lf 125355869642884)) (lf 69825364451415) (lf 868410) (lf 1117010363385823284)) (node (node (lf 16711622839) (lf 1228936) (lf 16711622839) (lf 16711622839)) (lf 15906676941) (lf 864776898818342940) (lf 1026926274868150330))) (node (node (node (lf 112710479126669) (lf 954868682575216704) (lf 112710479126669) (lf 112710479126669)) (node (lf 120410416455883) (lf 972885277557686304) (lf 120410416455883) (lf 120410416455883)) (lf 1720444884563640382) (lf 819749694074175532)) (node (node (lf 8043492070650799079562) (lf 981901274113589332) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 999917878962176150) (lf 3441009) (lf 112155286782004)) (node (node (lf 26941055131661) (lf 138003608682590) (lf 26941055131661) (lf 26941055131661)) (lf 7181492323) (lf 7379472334386467536924) (lf 136347495776308)) (node (node (lf 434205) (lf 13154451524) (lf 434205) (lf 434205)) (lf 132507192107185) (lf 1080949679992946716) (lf 954875276826345530))) (node (node (node (lf 9731940489) (lf 9150620994035402981440) (lf 9731940489) (lf 9731940489)) (node (lf 1062962225558880396) (lf 1507494) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3506485) (lf 94565114003500)) (node (node (lf 120956816408724) (lf 1080981566769725526) (lf 120956816408724) (lf 120956816408724)) (lf 136903762043093) (lf 3359103) (lf 1035933474257109044)) (node (node (lf 62126769446953) (lf 1130500274902138922) (lf 62126769446953) (lf 62126769446953)) (lf 130307497435301) (lf 1035913683047710748) (lf 7822284278442500816950)) (node (node (lf 106115691389105) (lf 84671790792716) (lf 106115691389105) (lf 106115691389105)) (lf 2056439) (lf 116553870114856) (lf 981902372551442490))) (node (node (node (lf 14295408773) (lf 8043744296414825070664) (lf 14295408773) (lf 14295408773)) (node (lf 14430150867) (lf 972881985465417790) (lf 14430150867) (lf 14430150867)) (lf 3490133) (lf 9150503889449974857772)) (node (node (lf 12013854883) (lf 16845832328) (lf 12013854883) (lf 12013854883)) (lf 120410684874907) (lf 9328607284) (lf 981896874993221684)) (node (node (lf 1387137825643986964) (lf 1130514569895690302) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16175112393) (lf 981870486714007580) (lf 954863183674900534)) (node (node (lf 55531042086981) (lf 7010456383720266088468) (lf 55531042086981) (lf 55531042086981)) (lf 8121147495) (lf 125351036928040) (lf 126450951569466))))))
set_option maxRecDepth 524288 in
private def p19335 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b44b7895503ba248a1b6c435086210cc00c80171262007448982630afe161411c8578827f256c22781e70a3e2c5421a8433124a016402a826b027e005c1b6802f024a08c407a825b0b25147e58a88fd169e2d14490444f8a3e25fc4ad8b1512c2113c198838f1202018c4a7891f002e00bc11983351301147e28f898692970234161451f92b6113c4a581ad0a3e0e3c4c5494b962a258a227c44f130a2622249c1ad0925248e218879d0f460bdc1c789929243244447d88f5071e06b45a3491d86f200ba48dc4310f3a1ea418d898c922f25944b684331241164e0a8804a827f10d4219815301c2164c0d6891b027e0bdc4aa8b41124504fe218879d0cb2077409f8916923710c44a5891d12de032c17b857e8b2710c44af891b1292259c06581dd05ee164a5a7c43111f623f447a8329035a2d3a48fc97f086a10cc48f826101c2093406585aa89270e3c2494b51813e037a5a6c569039215d24abc2f7169a255a4c1c98312cd237e18c88de969f07743ce4b4d886206b421d87f4848b00dc122416582ca01724abc33312ad2d2e0c681d6969310c4124c03704912d1e0ee87a2968b09ac492444f84d6113a5a1c05502dd2616199895086630cc44c249219242054c5a0c13f1681013609d804c962f018458b4b4183ba06b43274b3f87be0dba263c4dd098e0f4a2f7c1c70bdd2cf6199897a93070ccc4a444b9835e1fd2235c4b908d51e3e199898289271e3c3d14471899611c2236c0f702a5113e1e083b2816f073405b846d0926113a59dc1b10aed2c5601a8b14967301840b4493f81ea24fa59bc1b10ff12cd637c81b10f792cce3fa81b10e592cc613e831905f52cbe07481d4965b09ec14d4b2b836e06bc365445788ae2bc239ec73d0362201a22bc4d50986115c0944b2995ea01940724b1b806610d42188003004a008458d4b278362202a592c1b10cbd2c8e219813702a92c860d881b70f4521960d78864963f06c42c24b1d8986115a58dc0e501852c260de865e93230c6c17d497783420792223c44708fd251e0ef81d289bf137c578448b89ba122a393c31b0e4d137e26684e109be0c6c57544d189a6134223cc4dd08f11e3e0ec878f128e202a3c7c78f038a072c432478f8f1e071c3b3494783921d624a1c407063a11024a0c0e903ad031607380c4925300cc218806501ae030a479c4e109be2baa194c32911e501360268976924f01944ae404d82b224a421a8b0900b603a41db804d01be027c0ac89291612016c1db836d11f124961b683b6923303d408c404d809a14dc48ac1b10a75013602d805300ae013448a8919124a032c1b68946924b0db44a1491986da246248ac05300ae2642026c435086210cc4898047009a001c011824904b5244e49389251226032448a492581a6032c4924927924e2504067891696330ccc4874b0983ae066c0ea4afd8cbe06c431b4939836218f2494c9291272026447c4939925224ba26dc05b03ad113626d844c926b0f4c584849c92670ea42de4931886a005c00c80e2925b0ea434d40c580660312494c331126624a40f4892d03a524a6586818903ae048c07a80ed00ae04cc4948930926724cc07a893f15fa03b449a4933926624e257dc3ad0c6924ce49980ed126a24fe0c48122926700c458a8331127224cc07689309273075457d81d6926710cc58a81511252075c0c4892d831a24d2494c00f12ba004c218805b01de03b41248933125a24a449c893f02760e3c17b868e962f014c57e4b1581fa04da589c18903a52c461ba811c961f066c0f44b0d8866054c0ab803501ee04da060c03301812c2e0ea805302d125760748af4866325f4198895d0312075a584c4e1098904ce01a8132956f00dc55b44b389c6047e26e84b2818b10c4062411b8236001408f4b078066031603480c49323007c023433181de24444be8957132602941988990960b014c0eb4b0381ea048a580c0f50249130627383bd088b11142604aff805e0294029806315fb07a40ea4afb831207a257cc3fd15ce10fa57bc0070026046257ac43115e700cc0624aa987fa2aa2578c3fd0845112e26f844b099a108a233c3f9041e0c3c15544498892119a080c3f905be10ba07fc0ff02020fca563c313158d2bbe14e847f084a111e22384d695cf2b9c26f4aed811a0652575c3fd08812ba6267845b89ba116a573c44b099a1092572c0ef03a92b8e32d81b10c652b861fe842495bf057c1de4add81f6005256dc33704f2125c23d829c95b31024220446389c2118a56bc07d01bd2b561fc827f05c20c4403e82ac95a706dc3194ad184f60a72567c30b0871132626483d288f7134c23d448989c21222566c48909c21332221c44308ca0612565c2b508ee120627084809593079c0b3805c958f00fc0704ac587ce0f645584ac3861e0e7c10c825a958310240e48182957f0b3455ec27905352aee001801104452ae602c801481f703e407d83f2956f099c1244ab588260c92559c063005d0b16118802e857f0b141f182be8653242417b890e864b0ca402d832487b70fa41ed8ab1862610e2557c423069e2ab6267849f89ba127a555c3f107c6039c074819285fb08e417e4aa9884610fc553c4cd154b138426f406d80da02fa45cc2d305ae22e2551c40308492a862cd81b50f492a7e141828500292a7618c827d05f12a6e16982db102d) (ReplayFast.packedGroup 6 0x11e424586b108722a561888313061a1b0435f84410d891abe15486b50d7606f432781bf0aea104c3cd8411158e0fec1ea83df063a2a5421e84e308f2122c3578439073a0e8c3d28ab584e61e5a54ac3ad0f451abe1888313061a1e643cb879d088309e4165829b04962a72154c41307f601c422086af05521ad454a8ab5037e06dc2ba879b0f4a01f41d5879914d60c7423b8b3d954a10f255aca950d5e0aa435a844100e2105420983fb0d861a9c36686bb03920eac0dd843f0a9e138c03e847914d61b0254ac6af05521ad4038841508262a5436186a70d7607240dd854f00fa264c3604a958d5e0aa4038841307f60f541ef81bf037a06dc2ba864f0f3601f41ce8799087209e4186879d063229ac1658aca8d6b1ea40db86d089831b440de866485530aa40d081e5082a07a40eb80ed00a605640e1807d00f61abc220807108260fec21480af005e0e0c1c084c10fd21f7436886050ffa043c59e44c189821f945a087d885530684357807108260f541ef82a9037e06f42be858b0a760c745a0857b05da1ad42bb82d104ea161c1ce843906122ad454346b587c6119c1c1857904e6161a154c1a10d5e01c420986d10d86153c0e0862505522d0436042a98d5e0f541ef82ed055210e4358c39d07461b3413986be8553104c36186d1063a0c2418782a9156a1afc35886c704e61b341c186bd05a207ec54a46b18d7e0df413986cc8d5f110420a841307f606d40d881b30d5e01f417685370ace15642a681cb02ea250c271849f0d620c24187855b0aaa09f4263833b0aba0df413985628d630f541ef83e308720aac1d081f70ac2157419f834c8d5f11045a281a1036201c420a841303ca07a40e181d700b603bc35a86af0d72264c35846b5882606c40d981c3168e05d435a4b478c5e18b44c9863c8d6b05640e18415082610441fd8163076a049c35a872109821c7235ac3fb0d6a2d1c19f8b4e89830eac260843e969f264c3a046b58e2a1c4418e86b4968f09e41e9847714d52d160d881b5035e01c420a84130d52154437386d9039601f44c986d695b70b2c56d4b419326070c0f24b3d932629ac3fe847d09462bd619d834e94d709e4165829c8d6b0eac5354441882a104c2088441036206d4038873b0e36157c35a807d03961c3c4c9c2790596250c14e898f88f61392220c4110d9206fc0db85830f4206844c7841108261f84402807107f601f40f287d5038609e414e8477154a264c220498f8822263a563c4150d9206fc0de81b70b0619743d08ab3834207940f4816103ae03a407680dd0156029c02082ef005d264e20987e1063a20124c7c99310060b5c16987d50fc22b544c749938592104c3f082cb0faa264c03e898e93270f8c1568311131f1b240df8582931b0a1c181498b80ca02f24c4c3a9087d261e1ef8438930b0a04233498385020aaa4c0c34d08ea12d2114c431087108861108007045125fe1f3843892fb008c12b81eb044525c61848281055925be23c849f069a0f3414d496d87ee10e24b5c281056125a6046841b058d259e109896584fe0aba4b1c27f0559258610c836092bf135c2124957899e10924aac0810561254e1a283430029253e16b829b03ee09924a6c3d50871252603e82ac928b058c0f3493d8146037a498c163078924be26884b492572cc4492c48d09a21092491c003023111361898ac700ba00c407040f386160c1a01dc0f3089a00ea490c0230091246e012811c922f005c024491386420a1c18049098746098a480c063058b0074162478f861e0fe421c4593862210e2270c27b05f1114616e827f08cd1136226845089bb0c3c15644d380260472265c0fb023913260098224898b0fd421c44c3861e10e20f7c1ef03da0fca235c31101c1065e13d81f90535063e0c783e5032d116622c846b039912b601281188943134c264449b89a612b2242c4d309091196269846488eb134c250446f89ba11d2229c4cb08a5118623784608933126c24c449189361242243c49b090d11fe24d847e896f130c25b44af898612ba251c4c309450f4e27083d28953138425443d3898a0f4a080c4130201013e018804e809700c40254243806e090a123c037048d04d601a8134855b0fe4156430388620c0a182c43106090c1e2188306860310c4180404980620122023c031008d0d861fb836085670fe415942af87f20aba155c3f905550ac61fc82b0885f0fd4217406d806601b205fc033017d02f601980bc818700cc0614137806a04da28fc01b1565113e1d1815086630cac1968287060d04fe1d48aa8816b04fc05a80c507d60f7c19881930246003c57a80eb167a2532198c44f066202d2227c0b5018a23c209fc13f01690cc605280c506610eee0878aae866324ac19a893c827f031449740b5928a04fc4bf895b162a2584227851f06620e3c4b58901086a10c421983c50776201c47380b512e22d442df451f929e2494135878e827f113c0f3895b162a04fc484896d12a6259448b81dd035a005c02f87a90f46246c5a2898f07520eb43d2891d0f41124e07a811c86db0214037413f92b6113c0f3851f162a04fc48981ad06da164c2498431123f014c02a832a89272c540f389130b2610c41ef83e9005e247c19282c301320234249897c923f10c41728324922710cc1e2895f12d225240ee83bb034e1e922c9c98312ae)) (q (ReplayFast.packedGroup 6 0x43c1a7447588ea0d3a54ec401124b249454e4b6f85ba0aaa5b6c2e5057d2dae0868af496d3003c001811c96cf0fc40ca4919803624625b2c0ef06550ade1678279056d23b62058401080e23b25b1c88d11220e9c44a488d87560ea44464b6180c605ba48bc05f122d2d7e140830295cf0d2400a47fb8e6606c43fd453187fa2b9a294c5290a6214dc08785448a63042c086855c8a5314a429881110a552d761d5843f09ca119424d8183079e0d9a5adc3e107b20f9c1f680ff81fe0492516ca2d08452d6618980e496af0c3c1584ae795ce10f2193c2f3064d2d5608c8360888f09ec2234b5383fa0b345494b51861609825a7c40112bf0ad4243895e968f106c0cc4b4587da0ac25a0c24915852cf626a842695d30eac1b24447888e0a6a567c8f315e123ee1ce8438809b013447d4a99884228b61e984cc93d3117458e812a93bf0e341c5834106c126861878962933b267451680cf13d1267606980c913bd266e1fe843c93330e8c0228264932f0c2421c4995932e26744ca80cb1335265e4cb8999019e26824cbc0d30192265a518c33b069928ae0b181e8926b05cc19d8af5081a24d2504c27f058516ce186843889870e6c261447387462b3a11dc2d30b650806125823b040211c62388472940f01541db49ff83e60fca489c30b047e244a4fec05f005d27ce0db86cc891f12dc24749dd833607924ebc41b07e5119e174846693a70f3c0bf49cd867a0d324e5c08d08360a1c163498183f60d321e5c3cb09460d3c1e383cf08462ba40bf43cb88ba13540bf83cb08450ed618d83b5079a0f2448dc391096610f21dac31b076a144228cc41b0579144e1d4833d13020e42288c31b05f1142619f83908a0f0e8c02281528a0b05641de44ff88ea12fa27ec07102fd13ee176842e835b06b451584fa8013002402b84f983ae0792279c10d06a906b60d981ac89e311fc14d44ed873210e2275c23915391366189826085830b94160400b940e27f406589cc8013282400481a10a2228c426c800b035b06c427c400b89fa13b400581df035a13ac4ee891b158d13ae00083a3036a100c01b8031006613c427784f308460cf4267849f069a093c4f981a713a500060188001006a002c08e8154835b13b4005812303be00c401983f7074210e427f80dd035a13aa27fc0710a0a100c235830d1682109426784790362141c5688508835b272c28c81ad13ad13b6018803502a6053c1d0851a89b306842888513146213ec26c89ff09d913664ee8109158e01c427f817302fe118426c8a2694e310dc0a94a31836628aa235c031006611aa515c1bd09fd289e2018422944b105c16149c99406032c4e44a1783962aa2502c037006209824f1c10d139f0cf41a749cb806a273c4e580cb019e28124e5c9cf006200d44e580c913c5282602b803703ae02d24f3c23905f10e5609783948a4700dc019830913cd1446288852293f704bc11c8a1693cf0a0418349dd806200d40198b3d02a92766000800b0231275e0188033144a27e406989d6939f00c401a803313b2289c06989fa8a370004005811c8a3300c40198519139e282406789e68887110c272451993ba28aa286c51f03d1002600485190a0b06d4275c1b109d506a601b8033050e0c1a004c51b0012015c54c809115aa146402c803100661134070830d035113f60d884fc835306c428385050a120b5c2868037006a00cc11c8a71035228c25a0c2d70362141a59ec43701c1146e28c800900ae2a6404880310066037404a8ab30a2306c428845198012015c04889ff09da2a6459e80950a322acc291451993fe13b40048057167a01c40488ad50a32144c018803308060384186851b04f60b5c5774b3d93fe13b4563c03100660372559c413085d2a660188033012e037254ac05102d9298e20982e7085d27fe0df84fe93bb27fc06989dc939f032406589ce948b03f409241058046012a081c103020a0fca4f9c24b049e27ca521ca4515320ccc5214a45865e0cd452248f391e61332497c33d155d1ac613d82fa8d5f2ab4211453b925e0e4a274c3bd088a135225dc02906ba0472027c361073e0e84027449180aa0494002802e8883039c0348090876b1244274848f096e0ea41c883c708790aa6189804501c9078e20a82a903c606bc0da81b103660ed4209841107aa0f7c25d86d90aa21aa431381cb1286138c23c848b088210e41ce83a30dc609cc36a444186220c4c18686d70daa110436d44bb836606c40da81a10a7612ec29b453b834206bc0da81b103660ed4559855f0ab215340e5894309ce11140f4815902c62d042b143b58dce18f4559856683c70aa420a86af076a06fc0de81e30b162acc33243b58da2078e35781a1055210540f181bf037a0ed429d84bb83ca075c02980e901da037c06e80a70626005c02543b583c606fc35781a108220aa4563841508262acc2be831d03d2058c2c381270756298c532826b0769078e35781a108220aa4563841307f61b0c18e86b1152a153c0e08625168e078c0b18b450d9a12ec1d58b3c968f153c0e086250386250c273844503d22d160ac81630d9a2d061d583bc952b07940e1894309c611e42458a948d630aa435781a1082a0f541ef84390d6218940e0854f03ca1ad64a080de8d5f105420983d507be1ad435781b9037606dc312854f0d861a9c0e4894309c6) (ReplayFast.packedGroup 6 0x326a638c1b718e1326664c86e2993f0c6c18e88d2993b01f417682ac98cf0c6c633466d875a19b264dc33d072524b61d6892c993306f43384c9784f6307264ac33f081a0e9c1b34c4b812a037a611c20f18d107c613481f10491123e2478390830b118c0c2448d891a312a569cad318461b72625cc4b0da512360db848c992707f43744ad383722b4a648cbdf06a924ae200892a991f0eac63d4c8d851207d2133c2670489322e14483f299130ea4632448d837218a223dc48d08f62cb2410c27304de2082643c27304de21e2642c3a917cd112e1fe844b18d5320e1338242957f07e455f4c818e0e09bc37b4b47811a2d1a61ac0050026088a4c8c27b132114ee29d84228ce719cc61a4c7f881210fa5d1c313073e010c5d14c7d85b621f263dc15d18c92d762048b5c98f30b543b94c7782e6100c0c14b8b87fe1cea45dc8bb0dee0b5438948bb97160b6c375488185b6205243dc9fd014d21ce440887311760b4443d4c7587fa100c1ff878c96ab004c003834316a91d0613982750dd11c9e393874098e70b4c37647178e2e1cb418c87208e2f0c7418d871698e318e40dc86e2947b0cbc19a8a3c947728ec1998a9098df01540b64c6d83ea0052276c3f709d931ae1d4899a876b08e41da4c5d86223172444c27304de2222449c27304de224a634c31100fa0bac1594c67863a210217ec0b305f92dce5b984be98cb13a45784c63863a0b4c2984c61863e10f262fc0fb02313176176856098b70e7c5584c5983d6091a62bc1bd0d1d2f8613f8be08ac301f415945498a92158231bc39b0989158631b856098ab07244a14be185be2f8261acc350dc9314e20c834907e53146088810f0ba5313e1888b7698930fb41f18c48989b0c3c021821b04c9312e0de86668b9b04442e64c4982420dba623c10d0bd93116556842098870bac1564c4186120a0461fc029004a0ac20f9c39903e530f61cc8245048e09a449881f2983f0e744984c19867a0eec3054b7587fa2dd460d49258d5e2732278c2d3124912ce60d84b31875129627884a48a7b14f460c45c58222043c2e24c199832307a29ec1b7037e14f22a2c1bf0a8915260de81bf0a9119ce0db867298770eb4202843c953305cc54c4c3983fe25ba61bc10d155d307660e847d053519ce0de8672986b06e431d4c33986606dc0de8674986718f40dc86e68aaf18b40e085569863043c2ea4c2f83821532616c1c10abd30ae0e0855c895312a42664c2986760ffc5574c2782e610341e94487890e101c13c831d056930960db855c984706f43354c218e8e0eb439c4c1198221b9a57dcafb0c7914f60de853c983f14dc0dc8550983b128c4e649ff874a0f120f8c1f113fd07ce009800703e5306e19f83ad072130660dd8c188a8706f42a14545837a151231bc1c10c6d30660e08626929b25341b741f383e607ac5aa4c1786c20dfc1114c1580420122609c15902a1134626884e498230eb436f4c0f836e165a606cab90485302e2aa81bb0da93026087852e980f07fc55e4c0584f628b2601c0550491300620b836e97b72e140df8b3a8b3b16745ed4b8798022e1a4aac30f04362552600c1b703621e525ffc1b10f6d2ff60d887a497f709ec022894e97f306bc36447db83621f6a3d3c1b10f4d2fde0d887a897eb06dc5f9c1b10f392fc636281af0db51fbe0d887ee97df05cc0bf4bed84222e0a5f5c08d16d9253e16b894f084d2fa618984c497cf10240e4843e97cb07cc124494f8626133c23c894e8ab706d42ad4be3882e0af2516c33f07fe28b25f0c41305792f7e23f84a497bb157c0dd86de974b2e9427244d189a22b822cec1bf036e16725edc56503761b921d9c26907652f66267842297ab133c2134bab97aa2eaa2dec1bf0b792f5e20283ab08792e6e0df85ba96e30cf45b8402b805a00aa460c8c1118d16662cc8b9a91830eac4604bd5837e06dc2cf488f87520eb44474bd387520eb446148b786360c7445b4bd187520eb439b487385a60b6c4394bcf84f614425e6c6db0dae1b943738acd84f614441fe8acc97970a2c1f942c7810e0b1a5e4c1fd178f25bc2674bc5837e16525e1c33d07752f06003811c959b2b342114bbf84d20f125dec1b110112eee0b0815697732ee40d881b70f312ee636081af0dad2ede0d786d091e70e9c462442591e6109258fc1fd157d1b2e58f86ca976b0c2c114488d911a224a5d9c21106c12ec61d48af8975f00a41324bad8ac606ec3714bab8ace06ec3734ba9843a2e9e08b8360974b13445784ba3843a099223ac47509692e861fe8aae971f2e545c74b9f836a15425cec0ab045e029a2c8cb9d037e06dc2c84b9d8aae06ec36b4b9b8ac206ec3704b998d9a06d42b1488185aa0b5c16588808af72e640d881bf0af52e662ab81b50d812e5e39b83ad0e892c7e0df8b1e972b06dc0df81b10ae916660db81bf0b312e4e1fe84030d712e4636381b50ab92e3e5c68b888e3f0b5c165871e971b06ec0d7854e97170b5416b86f68d971b2c0da8560971315440da86ba970f1b4c0d786bc970b154c0da86bc95d3101457442b788020ada1dac3a907692e0e1898998969703b45a54b818862030c00880c100b6092407480b496b70dac5ad49fd802e27f25bfc1a114c52df61228243050207ac1584b7b867e0e5a5bcc28116ef01f41584b75896a2dce268842296e3))) (q (q (ReplayFast.packedGroup 6 0x1ac1238345008200f41b889fd00620e641fb813702a20f040f78b5b01b6036403782f1064a09b402e808914c101be1f783ed00620054043806e815b0c3405d406b995a0e640788361022a07d41b883f700d60bec056430394fe2a1c21d8a8885f710c42d940bb851e02ec181822999060c1a056c14b00820114056804505f502b612380310f2a02b41458014815b08a44fe8031086a0fcc20d81d3034628e42f9801480d70e640788361022a07d4020804513fa00c4223832105e20054422806700d6068c0564303861a3304181824301762ae2190c30d07d600c444083210646090c19880bb002922061f283f1108e0b1c606444785f6111c3ca803111020054422806b03a6068c6638a1891030f941f881db062e0b1c00a41f5995a07d2114c8d5078907d61fb839901e20dc41a18361029607d411488809493292453d81dd155127ee05c83029103011444041f5808a0c344fd81f505120bea5e5c9ff15510c7e18f81c703f20c743e042fb8f2a12640db871705f50ae65fb8cd3062e146418e82b8977f0c74576c6fd04de1bb217dc1db05f527ee1868bbf0489184e4fd86129103111c3ca888115da33440d8873f98421cfa576c1b703b61c9e393831b075a1c92440caed0ee72aa429881b7038e0c6c362444797ee22042238cce8ed71dac16b877293f709bc30a40f186e203c2477c81111de22d44fd88ea8c23106442283f28c0b0c743f345f385e2021c03a8ccd00dd0c7e63381c7063d17c62f98605038a18422f7c715165a1cb225cc4b90bde17c215dc2bb19ad29d636b81b10f3129b616d87ac94ab014c0ea4a07940e0f12310ca7514aa04ec536412f94d2042c310812f0c0529a6367812f0e7d19a6477812f102106465a382f080d306440cc8069189503c60788b390cd125a620d8bca8d23199435286a10d121a4434e864d02ea3012334c0f107320fdc4b4897d03d6095c08280551692164a333ca690cce09bc3344a69835e29a2573c1b10c4d29a6328826f0ca521160bb884492d30e644b483c49097074c4258a8914fe19b40e3866e8d0f19ec16a86868cdf19741d6865e8cdb19b4337496981e20e641fb8023140e012c18988d5876e016c0ea80b50871212e35286a10d3a0cfc5734847850e3302078c35d01e121160bc8014897307240e585f485f712e40db826f0df103c6022839907ee03c44be81eb062208a412342b9908a211c5ba884a83df04944ad843883db0c7446a40f187320fdc078831100fa10e405a8b2f01bd03c61cc8023008a33241fb8223002604944ad843901b2036c1868435004601141118013024a07b401e89fd006207bc18b826d00ba03c465e41ef83de0bc4439832514d107be0fb82fb19b607b40098abb12d20ae466c81ee99b7336c4118cd71975336e15d849885f7233417d4cd982f6023405482c919b21e563ca8acc99b30bec0ed8499835e33120edcaf109ae12640ed833699af14c45678cd50396304266ac767075a1d92372c6e519a714c437081b118231e8c1d687a08dc3304437042bb95e22b3c26681c703922a943ac8c3b0ead0ae615c82bb0151076e0ed8ace99a320241d68802999f06bc4084ccd80d2029a665c0b901bd33261cc8cc907820542664c39907ee0edc09b805b04d2004c0ea80b50b26088a3a9c43f0ea610f2659c311153e005403c82ac8f771eec0d781b70bad31f60d886048f7732cc2ec46f78f7606c437b4aed836e2bb2466c8cd05ae31f265ec089016132b64118c79836e22ea044c1a3011202a2576c72b063632f23a9cbe7038e0c6c3a947db8fb61c4a451c0a101b9226e20d8aec910312e40db8cad03f21be225cc1b70e11111e21384b9088e32b2078c2f1011603c441e81d285f70bec213887d913609bc45a42fb899e11e417d8b2d10fa09bc45142fb85f622ba41ec96905e10c7e3d8831f0f5d1d460e381c90ea11e0663c87809047220441182d51079220616b8880919b226c16a88cc947329fc53a81dd14711e9e37281b7035e1b3a372c7a70dc9136602284d88ebf1e640e5875e998f07240e3875c998b1f3413787ba90ab0c6c42a4bf797ee1b9a232c46509c9330e18880e4832305e40c8490986262422660c30d06011e560d8879504de1e5a65fc7bd04de1f3a657c741195d32f63d48857190132ee411826f106132e60d887ca959b1b4c13786d48f531be413787088f3b06c43ce8799159a1ea265bc3ff11b92e2e2118af1171532d60d8880c996706c42fa4cb18d52072c35d4caf8e0a2e9613786f494b309d4444886a90af2e944cd44b98972215a529c6d3149b0cf44c04397825a08dc1cb438f949a29641c78a5299330cf41c848d384f609e44694c7198e23262274c3a909d22b82656c83f036e1c52655c1bd0e1132a60fd84f2994b0c441564ae7994a1a221a3c41707e60d1c573413d875204f261bc33d186d10961fe8424897b12f41a744d189a2250a495c2d31255329e0fb8c68994b1a4413d863d153219322eac5ed037a1752651c1bd0e2912860b9840909412cf624486b0897b128c59e413d827a12f424f811f139e050464d4a9988062a62556c421155a273a650c04316b1173608785cc881f05cc20784a0988f0b7c4b14c318d2e06f439a46378c6e06f46234637986218f223ac3130c6d0bee137888a828702cc17d413d867a0ef409e814308ea) (ReplayFast.packedGroup 6 0x320c134805b03aa0ae40ed8237032209b421d89cb00dd0ae6070823705fe0aec41e82b88c272b9c3274605863a2efc28cc1b10f3513b60358197159a06f43334197836e06bc0dc862481f3071435c40f181e2061407c40f180d613b40788185009a0e640cb826089db01ac58580f1057a02d40c284ec86630a1c4eb430588722ca4070430386620c1215ec1f304850aee15d831703460af414382f1060512b641e8518830b0c440c2806b195906160358313061a025e1b88c330f2a025c33981db087606120b4c1c3155103c602a816880d701341cc83f700d60c4421c84ad07320c44078419783e60922078c3f708720f9c223819706c101ae026839907ee03c40358439032e12b60b18b0c832f038407281f5095901ae078804d00d60e640b18153022a04da035c06b032e23320a0c0e915e501ae189830d06e201ac0f281c3028101ae189830d033601ac346887c8a63003c49140f1809a0e641fb80f108720f9c1b0844781c2039401981f500ca249c01380b5072b07ac00a41858a620c6c0c2866f036618c2190c2d714d9088e123834303d60d82078c313061a0e64026806906e203c40f281c30282233445d8185088d05060a08097812e2b8457c84cd154a2bac18d8727037a0c82078c04d01e223341cc8069032f0c3418983711176061404b40f1809a03c41cc8069061a0c4c0a0c87d084e133c23c8197026b06cc49c40f1833603c2082c0050026305a035c30d062601aa078c399009a01a4186831306e201ae035809681b71cac0d887f280d71a1c348406982c6055a026c06907ee0e640358311087210c41f380db12c230f403483f707320c4421c80b507ce0d840118961009a28ac58b804a809b01a41fb8399062210e44fe80b511ee0dc40ef88fd009a054452288f881b70fdc1cc806b062210e456b83e90622035c1ae82b0812f0e540d98cc480d701a41cc80f106e21814186831301b601ac0118223002604bc1cc8097020901ae1cc837113fa0d841f78343068a04bc03581e516b602c4178889b014e022c0eb412f82c604dc0a8406b848e27f409a806b03be0f141db805b0336075a035c1e707822d6c0cd814101520b24035868f0cfe1a443098395025e042c39f8a6e8d232aa456781850e4d1a3e34688ef0d491a3663a8421099e11e40cb81b30d2119fe3438613072a042c6404395872a19fa343c1850cde072c0d9862280d7284c0358687135501ae03585ef18ea255a343c6870eb206940de86628d0f06140d2866f8d7a09bc35f4185836206f433786590636215a0a0c19b013a1a3c0a088cd11761a340c28447837a1a1a0c2c8cd18ea2bc422384cd02e606120a0c9b1137a05040d28cbe82831d4c0a0475994d218ea0a0c141034a18923a9c14102fa06943378a0e8d1f292c466868d066a28ca346c68d0f02072c662468d888e0b5c16d81cb0f5918161cc89fd07ee10e41f388ff11ee0d844be80b503be23f434680df012a1812026c133009918161ef83e901461812346c97d016a25740fa8abb008a04d402640f193fa0e641fb80f101b6035c21c88ff07be0fa40518c4b0c0b2434161887281e30dc403489fd0c0a0c4c078816303ce0e64515819b03ae016c1db89308bdf11e40cb81b10bde1c5437c81f90e11065e3ee87f50f7a065c3e740f1873203c2302c02107320fdc21c843111fe181408c8045187a02d449f88f88c0b037c0fac013001e10c4579895d00b606665a480b481e300840fa406980d20c44078839907ee18140cc83eb087119ee5fb81b7176d19b639387728c0b0c441cc83f712fe0d820ccc069062203c401880210332045430280d70cd32a7c1584621953e2dda0ccc02100d203c408c800f01ea12cc302831113fa035c57982b1056603a407383e30332029a302c5b300d117ce1f484388b670c4456b450986221582259c31116f106660cc81a2888f0b6c3b5439584de19ea190c68f075a1a320ccc09d03310c7e092889a858f035c0584191863e2be433940f9886213b2034c069073202ee1fb82fa80df2aa40e381b9063a195a035c6690d4901a6163831300d20c8403580f106e20e64619806f011208dc12d408981761e745e6406f9866008408c80f501f2003c01f831304b6092455b805b04d205a40ea8af318f2037c03782f1147202240d183950322299a037cb47034601bc51c42c780d200840358371073207d6025809780c2281a037c097143e07d4532406980d601bc3ca8313007e05a41fb839901e20d841f383ef07c2111c021806b068a0c841b8813507c20fbc1f6825b17ca2adc02d8ab9024a075403482c7034621cc1788621109501be1cc80f106e201ac1b08345096601bc1f3896c863f06bc0dc866e80df0f841f783ed06262ce403741ed863607b20fac43b14b901be1e283a5024a0edc02d826b03aa07d403786728323071c302406f83b601bc57c81910a3222dc18f8a3f03ba29da259c06b1865111e0f8825a872b0644533808908762922190c06b01e20e645aa42bd85760c5c6608237057a19b40d98c10857b2bc4267811f057a1e8428487a2857b2bc4267811f142e1d9c1ca864084db07240e3875916ea1d5a0fac2c9057a21ca05dc85510c612cc42f4089948e2a440ee8a7880df0ff45788aa70ea501ae656806b068a07d40208045006201bc056801480df01ac1ac804503ea)) (q (ReplayFast.packedGroup 6 0xcec4f443378916125406a833692c7258c519c0950585198e0d886629453126c4764a238c5a287e0d8865494330b4c556422f845e0882300c1b10c0117fe0d885fe942f32d43a14a138e8a06c44074a0f8f7206c437a42a781020a9c6364a0b84f2100457743bf877e10e2503c0bd018603ac1804a038de2280637489fb83fe1baa4fbc3a9193527b6012802101c501261ce84e6803f007c02449eb85ca0b0a3b0c7510ec1222652c88891159274e1698a9c869f127c22d89d3069d27a60ff834c93cf0e8c0ab49e5993e23a24f0c3e307e2064a4edc28107fa25c415882c903ee144a4ebc27f11011fce10787f293a30e841b049cb844a008c07241438286037a4c5c2cf180d261e492883583ee2e0a1eac3d5130d13661d184d884af095c62c40dd81d203723c6c2d305ae20d23c5c0fd160605523b2c103026d1d8e07781d68eaf0ab4343898a865f0cd41978a348bd70b5c41b41b9936206cc0dc86ba801717ac00547558eca20140e2878c8ceb1e2c42d81c50ff9193e327876303961e7a327c1c9038e1d52320c7650392071c3ab40898112190432781cb0ce90226044864d038a1992352c6a505ae1a224e4c62b137b06c432949b7861a27ea4d8c1b7037a06c4327449387ee124a4d5c1eb044d21363c187dd038a20fa306c7e90f0e071442645d98bb2171430642b584fa0ad24cec81d036e1bca4c7c98f1659266e00e802e932f0014009822680030e74000448f84f20b3c14e4303873e0c3c10c826285f3084c41e40598472123c17c40578862016402b803700660c0a4c1c3a3156125fe4e489f6819f278451180cf1405032e4ce80ca92fb27a40bf4969875231ea4b0c013002205ea25ac39d0989103e13e8239081e12d41c8495d861e08645a285ee8ecf004414680f30ece0c02289cc4513990986132826103ee08dc289494b80fa0aa24a4c3a112d924fe1d0821f174d24e60aa893180c20122493c345022a17ba2ddc5bb0e25248e38e82750dd916ee0ff87068a6b16ec087853489a700a42698226921330041c2418788c6061a47ec10d0c5923de0be8c2891df0cec61348ed881a0d9a29dc33f074e14ea46ac12d182522de0ac84b68b270fe42c9489b92de255a264c00509912206187821905550416082801490fb0c2c180486384fe218620d894a89cf0fe4218899688e30c6c4cd423d8622139a101c23d08e2080a037c01700dd217e32d8625021e170a0ccc19903d602d242acabd04f22b2a3fac27d13cd1e8e1d483928bd71fd42f587a290970c44158483d84fe2dba3fac0d30f451d9643087a103961d920c6c0f5031a048a3f9c30f0565032e4e88a0b019628023d1c9e50192276a2f5c0cf1451174e30e85eb0222174a399c10b021a1cca322c7a30d66042c32247a3821e0434311479d9676154a05fc2f3017d1e5620f838c8f0308dc180475980061d623b9c6390ed706c4330476781d602f23acc01104491d4e51e8a3a81fb03f4091473f96b62c041b0472b873a0542057c08d015d1c9e18c833689a30b4c268443d87fe0eb421e46e588620c3426246918756285a333c3a9124a092c64c44e7953e0aaa0f0c1cf03c1116625784e686cb0a2c16141ab87520ff419f8af109aa12bc1b241318356116409844b7867a128c25b8667069d05a61d4816903ce0564632468f893e11e41aa817d053d1a361848b5e8d0f0c444a4467f862201f4621467382ea060a282c4450a0919be5b983bc88cb2f9c2328ac08cdb127c08f8af50ccf326c084812d02a118861d08b4506c1184e02289088c0b0c4464e45f587462ea22f7c39f12c115860db8b8c84bf0c244c1425d84be10dc12e44ed80362b7224cc49f06a90e6616b82db10ed0db609b815486af0c6c56c4285807a2eea131c031006e098a082c84512d10216042819480df017c025404d86e20132035c281050a2bca026c06f009a04141b6811500d611ac08b83110c41091e12380b4820b01bc035804d06220e641fb835d02aa10e4522895a80d70dc4026806b06260e64132806f009a0d5c035c10500d6126465d4105809a0e64082831304ca01bc026810506af0d741ab447b83621bba1abc31307320fdc1b681ef888e10e20edc05b048a02d2082c06f009a076c082811507320fdc0f7410586da0e640aa803507ee0d5c0828b23087110ee1a28104872b06bc0e486a6857724044db41db84d201ac18682bb0f2a0c340db866d03b509a613488ba86db0e640aa8361068a04da17fc41b19150af603a836c857723342f78bd4857323b465b426d88f62f3a134c1b1064106160d7862480df01ac0c2806f09da0b2465682190ac107ce384819783621f3a0c8c20d05060ac2037c06f030a01341cc84ed028b0864132406f80de01ac33941058732041204bc037072901be037809681e310c40c8409780d630ca044c1c9038e18fa037c19700de0614026839904c201340c2806f073202241ae826481130614026806b01e201bc04481f3006e0e641fb826517460d5c04b8613028a042c0d986ba828b06cc2fa40978c26025c17889ed028a294204bc431012e06464228330812f184c0d18a4f028a27aa044c3710732022411b826080df01ac619826900d6025c1b8826d03b60c5c42381db032210ec037426d80d60dc413480970dca0c5c423860484d301ac04b8371030a01340f982bd1866) (q (ReplayFast.packedGroup 6 0x1302548ca91036606c43114a918c7e06f4353478385ae1e0a076c0ef01da0afa543c65b0c671b1c0d986329363014c02a81d7159106164d881b9030a189a312c1c1036a1892540c2eb04bd20ce0ff883294ff06f46174a7b93ea286253cc3a30f1d27c64f88a608d6f1adc0d8875a94c318e40d986cc9473192c0d9875a943b2cb4394418d831a28740e085628cb706c40de865a8b9f173c0de85e49443028c0f24025804200940724a1d837a063250cc63503661b224fac1bd036219724f8c1bd0ed51e0660d83170f01275e029816c8c0318042f4461785ae185a4e5c079109526ae1098c68931b1b640d786c28fa30b4c3e845198a321b6245ec2d3117925be10f895292a30b844eb47fd835e06dc3634205840a32ca34ec69d0366201207fc9e101fd0c8e14383228b871ff40d881bd0b851ff62eb81b30b811ede2e685e28f3b0fe454f86108c2f0b4c30b43079642142a104c30f04360ab4155820912cd086e1878283153e259c10d82b281d70cb407583068e9706cc40046b1863a2982321c73509a306c43fe408582f2021223dc1bb037e1b7202ec1cf00b900a626c8b83005226aa212c289068d0f2e6438868866f01c4425426981721e740da833701732e1c1e580b904d20b2403e868713960fa42614269966a2b842668aa504d210940e5835708f601244ea4425966a1ecc3db833d07fa2542134c74b04d201240d9864284d32b842668aa50eda11c40d983a5183e190a05cc26907962e1c4f88b350172072c57c83a5036606c460f862881730f2c5c389f1166a2b842668aa50d62070c21284d106ae0c5c3d787b1061a263405c81d68d63251435847bd861a26323d6c045062603821e5c6f717b627c43d689d5079606c437c86f50f7a0b2403e88ba8f7b072c3de43cb93aa1ecc1e586bc9177272c0228cc2879722ec03889f5079522ee154818a8f5b1bdc3d681b10df21bd435581cb11761ef65d8850a8f5b27543d987ad0f721d2c35e87bd081206fc5788577099e0c8408f895712de1eac0fb8613046e1edc1d48c98916f0ea445b495192a21af24f8c6ab03621d2a477c27d11dd27be54f82ac849f10dc0ab424d849e093412589ee849f2a0412789f093970c4415682b30506272a252c1b10949279e42281948bef279c2fb406182a20554030816e942303a406f456d837e15b2506c1bf0b4114fe29f81bf038218a229fc553037a14fa501c4ab11d91636501858d037e1b4a501c1b70376154a2d1c6f3037e168a283c12d02b2141a4fac10f0bed27ae1e689e8894b06f432843c9874613121a6c1ff11360f1c1e484a50699141626a850503cd255e61c8956926b043c49a49d593aa1ac24f3c1b10bb527560d981b10c511ac632881bd0d790cde2bb81bf0d79034618c80d115a22b6c23b80cd1679034606883370d6126161d1804502a922de22288b7077925fe0d8850a92d71eb40d886ea8de306c43784951877617da458c2091475128625084e4913b0c244b5454b8742164a249c3ff074e19ba1b5c04513cd0cd62a28c2b0c6501b6140806c831b152c0df86388317062c3d582730f71062e13782750f95041618882b281eb0b5c31640cf819e25fa069ca030e1a07e438040cf819e034c06489d48077006c07a8b01023a0dcc0c6803b003622c40178b0100a203d4091836b0832124c5088951031604120c6c3350077227401d8a21014a287201dc8b10a3e27f40c680930132026c51c8a0d13ea2904069803a820b0fcc0828a9f10e5260620089ea85ff072c3d2410585fe0412458c0f51162049248cc967055d22c600d88b0922b100450c428f851e0a3400a48b181ea2c4244ec139123113ee00d811c8727067c20a84fa8277108c267811f0cde04ec1c9453b87fe14ea2a8c5610aa1163e60581b70b1d21b60da81b10ac915ae436889d03fa22c20e2c56b038a162a1a8c33b021e0d42441c31b0632220a1c8c24b07211fce0df81bd122918f6086810f0c79105e19d898085170bac3f940ab85d62612041c2df13ad019e172808d0156020c007828b00ce105c18f459f82122742041c08d015602bc00c808280e71b442c580730fb915ae5a681c5838a167c0e5856a81f303e43684a4982de053a0e2c1c7038a15ca51ac3ef1469258e16b87be8b1f06fc2c7467592c604022dfc1bf0b7d193e327867487bb0f941ee83eb07e21d922c3cb99036206fc2c34a07940e0c1a2bec57d0d8606d42ac457d837e06c42be49eb88060ff43c344c387f2130a4afc40104fa0c644af48eb83da23aa4b3c07700fe0052243c40514910b361668486882f105c4f5476784821d9a001c00f000508561758214837304e40dc472b82c61caa431c2e110c507860cd81e085730b744b3412f883e0ae2034c39d00d1039e0738b06815b0e740974003800602b253bc07d19850cc6218833085730ff415c4a71861a332a445c17718a521fe43f831d111503de08d811d01ee29c24e0c3e316cd26fe4e0822b137d29be1188b82913707fc16b889a94db2f1c2134a69873a164a339c40d0ce5299e0d08a2a94cb0c4441e4a6184f2100416b895e94bb0e6c2734a59850219fa10ac07f042a0aba083c121020d294610282aa94970cec4764a49867e0eb41b34323864626da523c10b021a1cc251fc37f009928f619d8bd708b22ba251dc30f055528d607f8194892b) (ReplayFast.packedGroup 6 0x133c1a3884f17f620da1a3c49f106a27320b2c3230002244c0b2836b0212100c21184cf093e273c31242f9867e0eb447642b9836e2eb46428baa85430dd437c410590761b8c42982f910b901de03b83470a7901de1a38561068e163c08280b908060b6c16b858d0b2209fc10a848d130a0ae41098375054201c403b85950846133c22d811f0a0e08e460d8baa891b0d1c2018423091a133a280c1b1173d123624f89cf0c1214021a3c10501722b5424683468a4f0b5c37d448d85ae06bc0db86c0868f041405c8ad508060d1c2118ad5083e208c16b84d5095e2b542f94347880617ac16b829d98321b5a082c29d0ac2041217cc33f04f6309a14ec29d020a2a8c26a84af036e0be41a387050e820dd440d434785f2041438582f9020a06dc14e8aa3099a2a941ba82730a9d0be63d0829d820a02e417c81af036e0a7435f42f9835e06dc56a86c0853b100c4ab87fc820b061414e858f020a09bc2c642b78742139a082c29d0806108426a84af020a0dd41bf848c85430c2417c429d880610842678479099a041405c82b702ea02ec0d4827b165a0f4c19f8acd06ea2e1c0fc86d503621e5a0d4cbf30db502ee1d080ba82f7135425784cf08f2116c1fb807100ea01ec150829d15a207dc13b83cd0a0e10c418681a912a62744084811502f60d1c5f786e10dbd141e36d852717de254c2cf42b795aa29d2082c0b90806041415b89850b22255c2c742b78c4a100c21084cf093e181a082c0b915aa2b6205cc6d3056e041405c86d905b631cc4d5859a856f041405c8507056e1b4c201842309aa12bc5d681bb04ea154c1ba8c950abd0ade15b8559020a061420f81a317da0bc415dc2bb09030d745c142bb86d60aec5c142b78a0e15642018423099a12043698815056e205a40dcc950e05205e37e82730e39205637d87f584e61c42283c7f5020a100c05c842309aa12bc36983710376141a3fac1050f43107c51f479993fa24040ab45598da6041405c85590f321e840dd853d175a086c13a82eb0aa51e863cc8219061e26623ccc799175a09cc2c7479993561c2e0d7818a8ab31b4c08280b9083e189c2ac45078a0e157a2acc1bb0806108c2668aa50ab231542b3462793560132082c0b9020a189c0db86d985ae0b4c38546278172189c3698b8c8c4f189408284030172108c26781b7155a042428981f7023e0cf40d78185072e189a369c1b7017113ae6348794820b02e427585610592100c21184cd154a01f408281f7124a1b4a275c0b90ac2100c21184cd154a13ac369c1b714a61c62275c07d0806144c0fb81b709d6313c44e82770e2e2d3a2cdc1bb05a61562275c1af036e1b0a246c4eb037e1234371421b8606249c10d88808b2f086444e40b981722b62275c59b192a165a246cc950dbd02e636c84eb0172107c3cc86d3073e01342468045129e09e440b827510911236638827509191b4e05c878d0db213ac3cc85190806108426a84af099e11e413c86d3157e257c415837115d51b4e41086d306e205cc516881c8f33107c40a804d04ea20ea36cc4eb017229d428c827906ea1b6413c86df02ea28b236cc37502e606c451687a08be70dfc41d8375192a20e2275c403017213ac3c681850842133c08f8767008a0e8c41b884304f2253a275c0b90f1a18942018421099e11e424f89cf0db205f40d887990842133c23c8957091e209a05cc40301722a6c2758bd884530a04114868c89d731a40fb8a59093e122c4e684ea8173100c21084cf091601f42f98971020a07dc28980b909d7308c4d58829108613ac42745f385d602e618883f9083e02e40268aef04320e7c2f98c4e817301f43fa80b915320aa456940b9883e02e23fac4030842133c245831100fa1fd454c826f10511fd640b881b1026209418e89db0fea20624ccc99903092bbe410826f15d709d441748219042204a54cc4030842133c24f8311067a249452681f7189e09dc0c28a9913321b52573c1f700e204120bac17302e92b765f6804c95b706dc2954ad9972a2e22532c08100f2254a04bcb83012e1362529cc550e69189e36089570d7d182e0dd85288c1306fc6044607939a07dc19e84030c0e299430483bb0daa226c36b46098c16255c3044607867a181c1dd8a530da9181e3048a4d0c0d17162e285d9021a189a36cc6d90daa262c36b46e18dc223b256bc7f712ae1f222a7c54f17ce1d12566c8bd0dbd05d60ba86ba930b2f1436e495f8806141a3b3caad067a144c29dc10903ee0e5a283c33f06d1124e29d850709250d3616b834c8eaf0b4c4af40c181d20302223c30b0ecd000e0088002854f10d4223401988660db200bc435002e006407242a385460a9a309c06b0ead09a620f8268872f26141cb8612959722dc5d5492f925e142a560caf1116e135255dc03f16b12ade38881b10fb1287e50f862d03661b0250fc1bd143d27ce4f98bfd0dc527ce0d789f28c4b1ff43cf81b10db9153e5cb850a8a6f18942a7853695630b5c2ef4a7f8e1e0b3c38d454f8366153a2a1c1bf0a8514e60df8a7f0a71234e469829a8f0b100420187848b2b2f740df8c0e88f711ec612859494a30b744b2496785d60ab41758a5112cd2a9e16b870c953b2fe436f48bd836206dc3d0475585ae22f2320c6410ea9272e1f689cb12a51b1e0de81b30d8d231616b88c489830b5c3874135826a))))) (q (q (q (ReplayFast.packedGroup 6 0xe841118423099a118c1624339935606f416982db15aa19da190c77701820a142d580ad0806108426684630ea20e8411182c58f42152a14dc31113a2299431042858b5602b414281b106410a163ab85ab015a0a144e88341053606c42fd429b8806108426780ad02e61d5c14289d10672131c1a087770f0209ec13988ab095222a2142c7810eee1d5c20185ab0742030403b8285058a0a6c3d18375079609d443443cb84e20f2a3d1c41f07160ec4221822d138d0a6e0fb8421099e047c23c83a105362cb41e68273115622bc27488d50f451e063ab80ad0eee16ac2018421099e05cc3c081f713a20ce41a087d1098d1e062018421099e11e43c085f28fa3100c21084d5095e1fcc13d88cb0fa2227a3f9c8e911ce0be447245f38be622b23c0c4030842133c23c878109aa12bc3e88b2d11ce0be447287d586ea22223e8c4030842135425788c705f2230c1ba8c868f4302d40e18c768f13133c23c82730f862cb43df478191d22cb4465477f8fe22cb43ec432186420dd416b85fa8ef70e841a2895300820db23bbc7770ead1de60d8859e8eef02ec060476b837a1daa32cc1b10cb11dae13989bc8eaf02b40de80ad0eae01dc0d8813502d2197a3abc5ab0ed602b23a8c1bd137a06f4139876a8b571e8406045a5837a2c922b7c40308421354257856f026902b628580ad0b4a02b428582730806108c26a84af0b560dd45d245a58e0a12a42d287408d5b09cc355ca1d0e2116ae3a282f90e6d16a613985698c5606cc35f443b8c6206cc36240ad8182107c3138077087602b41b885378a162e2c26a8135143212bc17c40c1971e03042b4843b0b5202b429b45a98ad20dfc0d881bf0aee09bc2bc456f85f227d22b4c5870ade15a40df80cc8adf15a4139856e8ad315a42018423037e135425782730b5632542d4837504ea16822d6c1b10b0515a62b482730aa915a628584a9036a15a43a045a586ea1c0a2b6c2730bb915a61ba86c88a8306fc0d885688a67161c0df81b104e615e20e0c52b025b06d42eb40d58df62cb437f40cd84e61ab2060c0c1042603341d089d107da0d0c1a282150ea2035207ec1bf0a6503360668539185e188a066c0c106ea0dfc3e880cc81ab0bac48c40cd8a1606342548a18818307045c780c1019a058c06a81e7038604b42018541084503565c781c1019a1cac07e806913fa058c02480c1135e0b840f3856d01aa1de43ab87768adb070c2138541899a118c63b412d85b615b2066c0cd018204b413a8a0c825b06fc2d640d584de15b2066c0c104de06fc13985a481830304356826f0d5503065c781c10806108c267811f01821e0406683710e5601243bf812d0ef6142c11c8b7a819b1d043c440c1971e070465780690e5601244fe80fd135e26b417080a3134a251406080cd0dfe1d5c37e40cd819a09bc2a940cd819a03544fc453f836214b20e0c7d50a7e09bc0e085408fab06f429b47d1831a06f40df82730a81155e3f985368a87150c2ab478985b61bd23c0c2db0dd11dfe16d86f28ef70b6c37741c1838206fc315476784de16b2030ca4500c11936254864c8ec329144d6468385ae1a0a3afc035006201445244751806a166a3a7c2e112c91d3613987c68dc309cc3e445fb8faa1f5c3ec84a90e9d17e62fd889b0bf11b6e139874c8daf1e243bf834d0ef5186e56b87d68953289c2548c948c2f09cc2fc4597867a19b450140218b2e0082165c6170c360b2c30c46d382ba19ba347c05b017918363c08c3a8c0f101c20288d88be72cb444f45eb86760d9a101c2750405167e16b87d080970394025805315e5110e2cf8bd3118110fe2f5860c88131024221843e8bd71d840e587510f35167e46588f31191166e49c8150838f21343af81c703921d3a2cac2750b2907b60f688eb063223821f2c3e507e20b022c8cc750845066621a8431086602d40cc85908b2b225c13988708ab328ec1818a9e8a0315642804027804e089a2c8c2650489163e441887e8ab32d8c2ac456187520e9c46e4559911e22622a7c26f116514ee1d389328a0f327c46f89e48a03223444a449383d212360f289d703ad0d1e16b82db10f10aee1818219139506462548422804325741818219061e0e7c0c88265004219a4493804700aa2d0205cc0b90c4101de03b82bb0d5206c43a442bb836e0ae60d786a6853b0bac109836107da0aba0bdc3cd053d01de03b830682cb27ac347410592ba086449380b9822e19a203bc18500ee059420180b90846133455282b880ef02e403b810502ca06dc0d786cd09261b241ba8275170d05960bd853d0f4205920bdc0770172059420f8add0ac105d601a803102a905960c2810580ee02e42b08403130e189205cc18515b201dc1898175017210c44a440b982f602e403b816502ea0a7420f8951020a0dd441181a3057505ee20180b900ee05d414e8423059205ec154429d92a229d20bac07702ca05d4201898515420e8c2118acb09a905d605c8077080605d414e4295867a249429d89ce820b100c21184cd074604142498bfb10a105d62018423099e047c0ba8625067a24943b38295098d0a7656a829d106d05960c28165083e28fc56c4165868e02e403b8165080614044c2859105ae2ab430486ba868f02e403b816505c20c3c13f82ab03ee114420189850b1a0b6c289416588062b540b2839b0846) (ReplayFast.packedGroup 6 0x3320b0c02301b306c40df85808057036401580230e6a1c240b0834d0e2a16cc56a80b30e4224ac396804904e61d120b0c0d9026f159c0da86d081eb2c140f340d981b200ac57884cf093e047c09b82070a1627340b0829301ea1c1422583a9063609d41008c9881eb2bc4267849f139a07dc08f833d149a03d463486f482c3058428142078056058c1ce81e703862f2a09bcaf1099e142c1038503093e142c4e6833d026d081e57884d5073a05de0b189ff096d05be36481b50abd05964ff847082c309cc0aec34d0e2104de08f858701eb0ea41c840d980560364011870101ea039e0b18b0e81b3008c38080230056036407380f584e61cc2073c6b315e21334552816303ce070c4a08acf06ae250c18b87230f7a1c6206cc023172100ae09a80f50056036409b81bd137a155c0de815d04de039c2e3415d8aae06f457884cf093e06c4087835503f6039c328413781b200ac57884cf093e03d409b816102ba17720b0c55702c209bc07385da82c32bc4267849f02bb278c28541378c5609bc314855701cf0bac07340d995e2133c07a8137037a03640de8af1099e127c0d8810f06aa19540ff8652826f0ff409b815d0bba226c2ef415d95e2133c0d9849f09e61b040ff856882a31c0c0ff870e826f0ff4315889b0c5903d60118ae300461b1a015c5c3005604d2037c1bd03661b42015c023150e0ff401581bd186e142a015c9c9004600ac2ab831115aa01f453b806f01be110405482eb04de09a2056c10f0c7100ae011802b0baa2bc42e784cf01b206f42ee834d0bbd00ae011802b186202b4651834d195502b6340834d0d1100ae011802b15e2133c07a8137037a0434056815106f21c140ae845682a306f41fe8af1099e0434056889b06f21fd209bc3fd1446226c4e440f58d8e19f4139869304de0de433c40d9893e17242e085cb019b07fc0b240bb884606f45c940ad893e06f41aa80ad19261bea056cca913f500e60ff83548057170c011802b186218f4614869c805700ac011841f0072033405d8af109aa12bc267845b015a14e40de810f037e2fbc47b8546815b127c05686350c460be42a440cd8046107c19a80bb95aa01f453b80df00de110405482eb071100e657884cf093e0c4419a8039037a02b65b58c2c807313dc08781bf1852151a015cc75004600e4357802b00cf019c030c06105ae2ac40de85ca80cf0d5457a84c1118a2bc426781bd069e0a643424061821a043c07a4039952214dc0de856f164900ae55381bd0d05008e0568039005605dc1a089d107420dd4011893f041a0fdc030822300ce1e642a580b511fe2c4c47c402380560d040bb89d107420dd41b88039186a0db401181370b36054401e816e80c310c429182810c2100ae033816102ee00ac109846b053500ae033817702c200e40568231005605dc1d08231007202b403081610ebe02ec16480d9042e081c42280cc81b322e43c68755036e0a1205dc23100ce05dc0b08039015a02ec015c9d10ebe0f9c4a489d1068a0fbc1f683a10056254c15e80d906d902ee0bb8067046207dc05d40cd811a0afc5728b46817702ec066842684630dfc0b0402b808201ec0154177807206120b0c067083e28fc1c540d584fe0b8448c4067971e00e601c8375007203544d58066825f0fb4532884a81ab02b4033803902ee08c41d080d503860b140ac80bb02c20a940fb829d025e108426784d5099a11e42228aa504a10a961d0819b06c21cfc1f08345010a0db4018877a84a304bc1288b2d157a234c46b898911a105860cd83f705ca106c04680af02c2051a14ec8b90eaa167c0d882858a1606ac53f425188860ef455b4231850a05de1bf803880cf00e41ba803900ce02b40cd81770742155a0bbc2eb04260fdc14e836107c20584049823482c30fb41f38a34828f08c41b04067858a05640568039028e0dfc033812f0b0e19bc3658443059e15820a3c55700720dd4162816302b2051c1fe83ff0b7a1cea0a3c42109aa1b2c2c3844502d20ef41d3853b036a201206ac9dd0159019e0cd8066807300e416480ad083e0b140bb804d04a20e840b089df1336035410f820d054a00c40a38cb3001e11ba128c039059205dc20f804d015a039c20f8347073205a446640e7833601f453b806f016100e60bb82c5015a107c026803907960e840b089df13360944073446f8ef60054083838a854b0a941c540e7833601f42d980e7014d09461d089df041a087c1fb84310006148c140877b0c220e2a040c311010203920efc0b503be23fa01cc41f02ee0134162815907ee0f2c1d089df03ee30d41b6803905f609443d481b1197d0c86593850a84a32b84267846f08f2094427483208797107c0bb804d058a05644f8813509d20ee62d2850a82ef0b1405681770682155c0b089d112420ee4152c3a102aa0d044e8841907ee0db458a895b054a040a1dcc557074205dc1a089d1058a0584490813702a905de162841f0aae058c1c54137986a04da083c177020d0a1614289f0867309d44ea42c5961e02b2152c2a5087103561648873015f066c05740cd899e035423c81b1058902b605685ab0d6e03340d886da8643142c19081b10f910c861dc889284a30d1c2f98251112608e444442c58f121dfa142c76b0b51035626784790d5a0352060c169026902b620180c1015a0a143bb83210672)) (q (ReplayFast.packedGroup 6 0x2b6c297406b8de606c43da406782c2176436e810b0cd5010616182bf050e247a000c0f30832019c07983af06960004020802a8003019c03e83af06960f2c1648427099e127c000806b03ee0622035c311056201ac06f400180ce01f407983af01020d2c1e582c9084e133c24f84d500020c4402d8a1116fa02d41df818903ee0ac46248668877f0e7418883f9074a0efc25b830687970de445d43af8696046c015818483130d544e681090a1600ac04ac1b7021e183a033ca5d00ce0f544aa839b06220d2c50280f3075e025426183cb06f202d457f88ff0312256a1e5cc4f04ae29da1d7c01302420f2c12483af06dd0f561cd831107f20d2c1f483f1189a28140798a9f02420f540f8c1f106dd0f561cd8c4d0622281454f83cb89b204cc08d8106878326d44dc82f713450ef61cf8bb28773132425d439195aa2684490438985de21ea191c4b90be10b9619283b10a02163c54540b985460c4403e80b8855f0c6c17242a387420d1408a836082070fb449f8a9e81f703ec0814285850210c41fc8c4118bd09b64b7812e843b006c04d89e684170c4c1cf8304839f082c10e884482bf2aac035415b970613640fb823704d9044608788fc821b057c0ad8638815b043405685d0821b043408885e8831f1edc2e6810d0c6103fe20a83f501fe063a047c1cf011e063a134c1cf03c908fe0fe86fa844b137411282ae847b21b436781bf0b1108b6116863b03661b3a116c1bd0cc5089e38f8712840b0d2c2b581ff054507862ca854f112d040e081859a835b0c3c12d40c981922cc20b0c34b0b89054e5e8850a806b00d4018815280830fe453b85b30082052c08e81f503c201ac445414193fa0992040c041010104fe02d83b68277081411e40f3809201da077c01d044d010e1898043175d030645e8a9c81771ffc0d98698812b0a0c659406186262d6407080750281012610b804900c2252c04a806115aa085a04ac0bb00c2012410b80950736130c27383db016a01f453b825716ad0256024809501760ee409a813b0ee60ea428240bb842e0124189806100fa037c508898100d6184c15882c903ee144c1dc40a9821a170a04acaf1084e108c201838880c3085c0248061012a0f641f38982812b085c0248061008a0e8c04a841f069602a40ae878b12120ecc26c40a9871a29bc054890d1216260a054c22d17050256022831301c225044a24061842e01240308067077203044f8406787362b12030c067077227c403081c3027e04d2030c06713e20ee420f809500c2133c57880bb0d49018624f8061139d025619e8427097a14141d4863680cf02540e18067074a2aa409a4067842e02a4024839b07b6025407789b70626016c033807b06960de40b08313073603ca04ac21700920e6c054805b00ce01ec0f380950782085c189839b07aa0d2c1bc836f02c3048c0098249044e096a04ac21703ca0bec1918a7102ba0254510893a8153085c0248067069606b44d881d700f60e6c1ed8313083e079456483af06f2247413480a901e6048c007801315e6089c49e89be81e72cfc4a640a9847e244c5a880f308820bc406b80a880cf019c63a8421099e127c0b082850b8505864e7850b037a0582142c34b0c8a043c29b406798ea1abc033407b80f632820aec7790db101260158109042e0e44164815d00920a1410b8aaf15aa2602142c3c70846133c1a78ae7093101260ae83910362258c0ae802b0212012414283c70846133c0668292850b2e84142415d87220b240158109042e2e4c21184cf093e0d540fb850900920e440ae82730a4d0e4601581090092109c267849f06aa0e440fb8217069613aa1c8c02b02120d2c21384cf072212f41e381b1093e273c30d439980262f021c8c02b054b042421384cf093e065e4e7850a8093085c1a5819700560e445b481630092079c0a085b2832f0e640b1802b03ce04240e1819706962bc426784cd093e118c4e7850b18ee1b5a0cbc19705490e661a58391823600aa1c4c78305b60b4c3ba84510f0d085e10b8b8e868f06fc29a4223844604da10bc347042e088a1a4c1bf0ae50d1e09b82178aae2bc426a821707461b2c45b8587042e0c861d1817682772bc4267849f037a142c19e89cf14c20ff41d4813a85cb0c742d84285955e12f42018782802300441424217842e06fc10b82c5021206d449784030d4d085e17282c50212085a172c54d08060b14084892e853f07fc14f42c580562e3a15ec5e10c5e2dac38d42a58e2a0d3438442a383f621d214ec917124208d214dc2190ab108a61848228820f0d240834283850622c214cc07905450a16006842482bb05743824217842e108c267849f04a3273c36542178806150206cc0d91721081e0df853e82c330a434c402b8056008c1038161042e134463e810f03620c8448a8ad50fd1085e103802b042e065e0cb81b1069a1f72111c1bf0362162a10bc2070056008c26842078056008c57884cf093e05841038285042e09cc111421795e2133c24f86010532094410b429999722bc4267849f04de06c430087b9021e329c1aa429384e62ada142c28503621f12142c273166d094657884cf07fa03340d885f917861f5a118c1b10f8505860158533005605840df81b10a5a15e4137810f0aee30a41bc858282c30584015422389ea085e0d8810f0403273c3e440cd893e) (q (ReplayFast.packedGroup 6 0x3dc02680650682105c05181b1020a02e61ae80b8820b145428b82710a4103de0518371005a0d0420b81b1083213345528285037a0a7432b865f0cc2100c09a40af87e205c427e82b081470dd41448741068202bc181830f073e08640a08339127e249c0328105009e0a6c3ce80a3088e1c5c19289b881630c140c240af86ea107c1a080af06e203dc058825703d102c61ba841f05e20dc407b80b100e205844918275059e1baa07bc19b015f02bc1ba8371030a01940b082750b1902be01684cf08f202bc07b828986e2058207bc0f704e61ac437d40f784e61bf2057c7210e2a1c2455f82a0805b03dc431829f011a066c21382c908460ffc1fd8af1083e23344628a2517d60d94143828913c227045b28121157200b405743538512218214fcaf10cf5066652a8198828b0e7c0a2417b83fe043c0bd83cf07a20d4c5ef829e87b3028c4d94385870a04f41c34257871a018c4cd851f13a2095a17fc2ff10cd0ef642d8833107d08fe45a88a7132622820fdca0103f608fa1c8c2ed00fd0c563f7850a85bb0a7421d42bf8e5206c43f842bb97ea2fc214ec1bd0cb1085e0d887b0842b008c5d182bb082d06ee01e84fa82bb2bdc298815c83730ef4011413d85de01fa07bc047084d03b636a81af0d7d01be0d881b70f2d000e03781b9000600ac09c834b0235000e00181390aad000e57884cd154a06f40768139000606cc36284710a1604f41d686cd000229ea001c1bd01da297407b800281db04e420f806f037a2bc426781b3143e0b5c24f842501da076c07bc13d0a1503b62eb8b6b06f21b2201ac86315aa00d206ac3910e9d00f62368156806b167410b847a803f0b74228886304fe2b5410a80ed107a2944540843707b206ec01a803d01aa0a8c5c78437003e03dc07a8c14803f055c07a801e807b10dc18a839902ae00f414e41bb84fe08542288ad512620b740768a5115020f644318235013e024c08082bf0ec6079403b824d03750f66133823501262db2076cad505ba114407682c507b201fc11e43d995aa2e3a076c0ed042609fc10a83f90996104c56a886304260f5e11e80f301b103b616e845110c610d441e843118b202d407681d6823b30fc08e43cd87de2e3a1c4c07f171d0d0e11886fe815b02b434941dd94e629f40ee8a36862b0d0c646430580ca2e3a01ec03d00be0c5416e8234803b0acc00e89ee85fb0c74182407f834201fa0bfc9e9079a0a7a0bdc10f03fe05fc22e845f094605ea169c1b10fc1061e0b9840d030d090e47c823b802e0f620afc1bf0b5905761218a0680ff078c217404782ba0b4c0af4021861e0a0c0108219073e01fc12f804682bf0b6c0c4815f13560f5a0afc2db0312057c07982c911b61e1438c8423037a06fc267868b0476122c188868700fa29644a58277119e037c17e88a482bf0b241c4819b08820f5c188815f0d0d110603e83d785a615f21c4c2d3131a06c40db879a860b0c642db40c981921c9a163c19d11fd072e0e58c7e854b0c4c06f8b5913fa0b1c1c482e708810416181810483b705843a1411987ae2e04219843503ea04640a5830501d210c458d811d054a076a167c2cf141511160db8608848f10c4003824688871bc43d9443d80d21cac4fe8760884b109c4ea8bc9143d057e0af80de820b0c3c08244178bde008a1dfc3bf139d100658f8bdf082d05a60b4850a87df0df451f43cb977a142a16cc3ad05f211645f341bb906206ec2d742a5809e2522132cc3b08b2121a085c6370c3e1a5c085873482ab0c4c1d18154835b1df4139879082c329840b0874515e21334552800308e21ca20b0c74515e2133c23c82a504ca1c44001815306ea1bd416c86ab03f21c14008c0650b0d000e132871105ae0a940d6802313e2109c267811f0a1e045408b828f0a1610c41fb841f0b0e000c0b087450d621c741e58317108e08dc60d873706ea004425689608797099438882d7084e1334552850b035a1c14152843d04de0f2c39b436786160e7c218896c854b099438882d70e620d342138705099e047c152836703ee142c19e89f1072e161a1b3c2650e220b5c5368730854b099438882d7054a1cc2132c5870e8a09943988367035a1c14631826f02a60f2e1ba8a0e84cb09941b3cad50e3909960d6870504ca07dc0fd8c69141d09962008261924a142a0d6c58704c21d12023c265008e300c0d64361880213c411b8ac284c32bc4267811f093e0ff428582610e62273c14a80ac84c301944f8419187fe06441b3425782da07a2061c3ff018503ae0758324844f0f2c1c6421184e6283a0f7c6d9044d0556022826082930fdc62d404f886a0e84027815506ba05241324155809e2c541f583e707be0fa41d083ef04221e6447c404f87ce17d42188065074207bc0aa804f089e095c48080b512b62d2c47841ef92b600ec48340658902109418983f7008a0e8415487ad00ca01ec4a981ef06c1109601b84d8880f101c401417b86a611fc0bd4421931e0d5a203c1b10e71100e20383a918c10fbe1fb836108660fca061c40d080a1e4a025c04b01850f86179832487b70f6c2e94119804a04621edc3db0e66314431d43db8c3a1ccc34a4007800e0f6447c801302450f664fe802f00aa2c140cc43d597fe142a1e5c42f08220e1a1dfc10900550ebe0e5867283131bb40d887ae82c3045c08a80148103) (ReplayFast.packedGroup 6 0x12c19289c304ea141a025c25f07b22272012c0db031e009423580b8804b0674188818f01b601f401280df0a620a14025419d833a036a0d4c07117dd063e06d8023031e067603281490535063e03582750292161a0b2c30b00c1052606d8149083e01342ab414984ae036e07986250292036c024865a8293036c035814902ca01240df826f0b4d059603580db02920b6c0248b9b15c2133455283a3037e15c40b2806106ae09d40e189450b7105961028bb48293036c02484d100d60b6c57084cd154a035c3ca40db809201ac3ca82050e6a2bc42668aa501b6058c1ce816500c210c421c830b04de1c0206dc73515e2133455283350e6a18cc06bc20502c60e740b282fb00c30aec03080db014709bc0354061831e0d0c051822b0292036c0d08977054a018424980d70f59063e051814903420ddc093c12714bd052611580a301b60aec00b818f0292067411880a301b6063c0ce834b00d609c40d8823a833b08ac05180db0576005c0c7814906fa01ac39482710dfd063e06d806b033a063c051822b0576005c1b1838708ea09bc37f419d814608ac06d82bb002e063c1b1838708ea06c43f587c3033a1f4c534829c833b028c15d818f01b601ac2008b7f0fbd063e051818f06ee0a420c7c18f057d005e0ce807f058e005c57f81e4831f05a406dc0a3031e036c171807f0a49063e0518381031e2ccc06d80a3027a0e0c420837b10a60c7451e8850831f036c051813d109d05a613a806a8147036c05181a881b706bc0db86c48147036c599826502d2028c15f80db04ca0124073818e82d30b3c0b480db04ca012401684cf093e08ac14a802b0212273c47388e31156000406688be852b0b3406d8265009200b4267811f093e2ccc1fe822b052a0c52167c2cd02d2036c132804901ce1ca2166c0db04ca063e0c7804882d305a4166418f805a133c24f818f139e315c0cb416982d2036c1328049005a133c24f8b710fdd0a4639281b10fd90996132829105b905a606d816916650a4606d8b33052208ac0328105059e22ac0d587d511510b3e1398290859b178c0d885fc8523041415f42658fd606c4391424384e201aa0fec1fd00d508ee3f5837d0fe108e61ba806a845708ac0d8855a845715fc0df86c4840b25d41028904842f08ac03542118c3207fc30a409d813a267a102c099126d06261b7838482b7204440683a91011034605089fd001501ae03580d107260b32035cb3512d60624108821704222754166806b03622f6c102807f0592056c0c5420580d6283c10889d5040a110c0c481b704760b62035c06b06ee0b32108c9d500d6081422182cd06ee1af45078caf036a154c0aa850a840b08e4035c21100d5062616982cd07ea0bec5ed40d185a60b341fa820506ee283c06881bf031210c417d84c5061609cc2d0418981a20b341028b8703420dcc22185f70722043c5bf841107ea163c192897b14ae146c5b48399052213b44dc40d1859a08145c381a106ee2dfc0c4839100fe0b2437c86eb063a32bc12186ef064a25ec132831301a2154a132c2d3098a0b32121c2cd05a60fd417d8b848477055440f423986e60b32102c211133a08e422182110ede08ec10885a3059a2dfc1088891059a0fd416982fb110a0c6c43a807f0592090c19281a112ee25ec0e18475040a108211dc391059908e6166837d047608e4121c2110b460b340d082d307ea0bec172423b859a2dfc11cc99d04232f6c11c821113aa08ec5158b868477067c166423986c627541c38065059d08461b1823907621404108823b1221084616982cd17d20b4c1218239141e2cd41328593042221bc43586e910d20cfc18d827b09422f5a16cc81f10320ed4409426585a61b9416642438472283c59a82d3059a0fd43b882f10ed20ed417d876c84732cd416982cd0dca09943b6831b059a0b4c37282650eda2cd412183ad06c60df4221833b024e101448d823912b611d43b44265966a090c1d682cd13aa0df422182d30dca165c16c826502c60c6c40c4243859a0d8c4ea85f706fa110c16981270dca1dc4443824314d221dc13d89350a150bc65078b3513aa01940aa844285a727541668433086e12d41d182ce859b0b341788bda859b1bdc16980f3005a133c24f86f9112a0b344e742f185e20b4c37b80f3005a133c24f83d5139a07dc1fe811f13aa0a5437481fb0cce283c62783e914d10bc616986f707aa0cf41fe83bb0bed0b4e5ed89d5088601945c38105059f062c0d88cae859b043c2fb420384061382158c62501db2ee41a6806f80de03b2157c27301d90a863df81b10df50a7e13a8bda85370ce44f84289829600aa114c7c503621c020aec30905022bdc298815d0d1e08a2142c28107ee0bec1af8c4e848f23fc4a38246843b0bf415785b4814b029410e4257820a0f320c8c02d0b2104160b18b0f020905c61a486b8827f27f403441058742058c1e28371027e075c4a240f785a61c6a051c3ab06760642039c0a303620dd40518073020a03dc01684d700ca06f42528a1f0cae0b3409a410581ee0dd4051802d09ae06c408287ab0f7e1f0416687ce820b028c01684cf036203dc1ba847904e60dc43ec87e5157e283a039c0f706ea028c01684cf08f2135c0d8857b17b615f424782cd00e503de1a0841701ee0424051802d0362135458e812b037e14b207bc41f06ea)))) (q (q (ReplayFast.packedGroup 6 0xeac1d481b10ffd036613a8a8900d608cc4d940a9835602a206bc0cd006a04141f78556816f00b4267848b0302137c05b8990819b03341e68034819b00d40c289f3171e01941578065036206dc55a409580aa066203bc3a70da501361ac841f0716276457b80db00e501260248367006901261848431006a252401a841f0092189c25982130535012601a815d004500d601a800101b1010e57884d5163a00040df81b5039a11a42298113025500d600080350a1606c43fb4035806a000402481b100861fe2024c001083e076c021c273008500d6024804d01ce00d2026c39d000201dc0b1818f00c2079c32181c309bd01260008a86806b0004312402b800200d42ff8035040e00ac20f8095009a0124300409580920dfc3004049806a06c430b4035883e00d402481c10c4e180404a802102d102560248035083e0704313856d0c01012600085e4806b00042f280350bba0124037c2730c0101262f68ab115c21334552812d0a561eec06b85c2806b04b4295802b80ca170a001c37f02910006079802d099e127c001800100de0b12000c0f3005a133c24f803500020c440158049032e0d3c0388095029a0392024c10901be0c1c079802d099e127c0248035149a2734653806a805700ac1f4859300690256015803504fe0c44079802d099e122c24f828100c209dc0cb834f036e01c406f85190632050a015c0f30006038c162803500fa033401a800301c60b14015802d099e127c42581f7139a025428540e3805600b4267849f006a04241aa81f7189e2e3a066c02d099e127c1aa81f7006a273c0158197069e0cdc2cc402b805a133c24f8035000600ac084835503ee0334425819700e20d3a066c02d099e127c001802b00df0424128404980de012401684cf093e000c0158109139e038a01cc09314d100d60798003069600b4267849f08f203b406680fd021605fc4c5803902fa00d4361410b81fa01be001806e81fb03b401684cf08f2127c07e817f03fe27a401c83c702fa098207ec0030056000c01684cf093e0334084820081bf000c01540cd81da037c01684cd154a133c08f800301fa042c1fe80cd022206bc4178989034a27da088c1af1059033601684cf03fe0334130410b81fa219407e8003005a133c24f834b139a06bc1de40fd92fe00b4267849f00060efa076c0ed00060a82076c29301bf000c06f80ec81c725fc3e440df81ce0002054c7c703621c0a001c00301be000c07180a901e600b4267849f0215037e06f80e3815203cc01684d500020c84365400381e602a4001802d099e127c07180fd16e21b2a07ec0a9000603cc01684cf093e00041d1834b01fa273c56083468217273c2cc40e38152000c079802d099e127c300810f139e16fa06fc0a9088a000a054c00101520aa200cc313008a038c1d1819d03ea0062054c001000603cc01684cf008a01c41a78109029603d2001c0f3005a135400083a30a16000c0bb80f30a1600041d18161158200b42858001099e127c4e681f7032e042408f833d072e04da001c0f3005a133c24f81970212047c2858001067a27340fb8397171d000608c8185009200b4267849f0696273c085800301be01840c28049005a133c24f89cf01521334552848b0696217c0da8529036211c426f85c115f6069c00089910221037e0548185009200b4267849f139e0424015839b031e155a054c185009200b42668aa5099e047c24f818103b202a406f8119067a273c084802b0c6e0ff41d4844b13ee262464c8317026208dc1e9827705ea21f4030411981522bf206fc0a90cc206c40b040c586020182054c185009200b426781bd093e02a40cb40b58d1a018201ac41f006a0ac2053c179063d025e0fc806a812710c421a80610232024c1b58b0f03ce07a426d894116ca091406f809f0651024e08c814b008a024c47a81571631024e08c814b008a10cc1f389fd028e10d404b80df013e07940e1813d014216cc049807107be0fa4144897905861fec3ed823f059605ec0f740978232052c022816307ce10cc1f48929018a029c4fe813d0cfe051c05a819b12b22e7404b8972816b07d41f383df0246250405a83b30311029e062892908620f7c1f48157014e243c0cd81a10512091c16081ec829710d4219836d03ea038208cc43502322c3c58188f9086a079c58781e9013e1ad208cc14b023203820abc43104ce077a04bc10900561fec2dd810f0421010e1148a870a3a06d40d8855d0362010c0ac8c890e69010e02283a3007a055c0218b69012d07c64df823500d503ee10280fa83ab081410541a3840a23ea0c7c20505f50486102876481eb08144c140f1840a0cc206dc20501e102ae102888a80b708141f9404b8b1630ec2c140218042083c62e802105d201fc23383e90f1e0e8c29e402188a202ac0308c2300b6012c010405b984608f2010cc2300420f5a025c3610af900861078c690aae0bac1078c6900420c3c155828305162a041d1804b04b608d4124809f0126016c4f080db1456075206dc38503a9012e102820f05d62a0418783a304c6082415583f107da0fa41f1812103e2096a012c205086211ca00dc18f0096006c28f8025005e036c2868b8e81b7107c07a81a28043086c010404b831e036c1ae804a833b081421c40b980d632bc0df82750ecd012e035804b05c226fa025c14900d6) (ReplayFast.packedGroup 6 0xb4075826b0036048408e838f014a01bc015404b80360cf407b8058808f00e4053803506ea01da01cc001061e008401c82190282066c4d9403980020084053838c806b0234000803900460e2c01081b1010600d2016c00901e50006046802300f200040388035011a06c41548082800300b404680350362012c0008087016e05ec02381550035021e01a8065010709cc023408182d2076a012c31100f1007e56a807904fe0b7c03f8087194a009400f853c804b021c62380d505be104c504808b004a039c5f040258106021c08080bb070e104c16f8a09011601fc06f8c47086e0f140ac80d504fe32944d089650eb202fc04c8055004a26540fb847b01f60204087855081f703ec051855481f7126422a81b7025214ba06fc413010e0b7c504808b188e035407e8be08177021c13f82df144a022c5f189a106ee259462380bb01aa329403f80e700aa2d0c012824f0a79021e13f841305be28cc080408384fe104c16f867504fe1814041841305be01fc21b843501be087c106835d1412021c29e817501f6005206fc2df0826040413f8a330e9d031606f80c4809b01340ed40fd84d6039a06dc0db033903de0d880ae81e7035406240a5816e043c01180a481e3002406a82ac80930c6c18c804880d70b4403540ed85aa01aa073c2f30655038e1798af280c3090403040df851a018206dc30d00c103561848060818710c403040bb86ba0ee202dc30f028900d606180a8804b0b8406a40238046030c0ed4023804a018401a802300350096139802500b50136139805a80470ed402d804d00ca02ec011404d816e0ed402d804d036a055401140d980d610fc0e38b530c9d035e51b842d14810336305806680e70e0c061403b808e00ec2078072818f011c0d8805a8187023c053c0390119027604e83770119027604e8377007102761bb808e8073058c03c81e9014e041401c809301ea0884001809d03e1000e082839d000604fa05dc1b50099029e00d8c1f06f2058c0f4819b020a02dc1d2839d014e19b425580c30bd500e601c8078805b06c4016400180021f6a05bc0010ff502be000815a8153000450b40a78002101a052c00107b5023e00087a6811b00041164079800208f203bc00103c101ce00087e680b70004383404d80021b3a025c0011021012600088e0808f00043e640438002203201dc0010eb900d60008746805b0004301402b80021852011c0010ac9006e00083ca802300ec052400985020182001c9fd0a3e06ea000c001006a0024001886300e500260008049006a0004004841f0c4e018400180350002002410a802d099e0c442668aa50916006c4f68023022a01940238011036209f44e983190286062c11b846b00f204ec1368298804704d42388153036206f4496808c803701840018001005a133c245841f01662cc400880210715004602381b110c603dc3f287e903561f8a004c009000200d415b8009006a00441b380228023000401a836702b9002611180610012000c0c080cd03b200ac2ab81390086137a004c557000600b42668aa50002033401a810510c6087442b81530362012c2c240038002033401a841f0036084c01080230212000c0088105003e029c20e8191099e116c2998093062202bc00482a3025e040c02d4011806a000400d89ab000600d4000801b06fe0132001c03500020dd400d4001806a000403b803500020dd401a80cd0006023c0d88105002201ac13787ca811f00d4001841f019a04140ed807700010236584850a8007000c000803500ef09d411c4003806a00041b889f08003000401a802b00ee02340018191099a02ec34e8aa5011e1d2c34d408f92d20ea432e81cb0c8d023603b808f006a01940af816e80ef023c00080cd006a00ac03b810500ca161c04686ca80ef31d4001819109aa13342578463016e031c03b80a90c960ebc35140c78d3e1a8432486910cbd02de05b81b3100e323c40540b7832213542578c7500ee28e40d980b6811f000401a8003011d02a633282f90c7d023e05381b1018e023c05440c7818e1d6a047c08f0dc1031e0c884d5095e02a406386e10e79031e04780b785f2203a054c74d1001029e20f81db0a1609cc381808f835612a40d6408d835612a40b8407780ee06ac326404d826a29ec2a481ab031900060008223006a035c000808d0b0e1b2c0d5804d02bd023620f81db0a16088c0d5816f009b0dd414f4001819a066c0004047883e076c2858273015207ca000c0010592011c026828710c1013601a8001009a2e8c01181170119013601a8001011e011c16483530099023e16d806b068a06e408a808d85ae287a026c001008e00d416d806b06ea013406681251572023c195808d08360f940ca404d801e029a000c0c701ae03340ec8035009a018406d80d9143e04d401684cf08f22cb413d84cd154a122c00080b70a220c6c1258c6b040503661d88061018e076403280d9016d036e01a837500d6018413a80c701ae03340ec80b782c206c440780b70fb1013606b80350056036c1a0807306ea03c4035804d04ea058402bc1b1031501361868057006a107c1cf8065039e277c5d1804c81b7036c4f8813514f606ac6478afc81b70c3402b802d099a2a94267811f00ca008c08a8117051e036c0b0873d142606c4306880081b70ec406cc0d904e607ca06cc0d902a6)) (q (ReplayFast.packedGroup 6 0x5e0938023008600ac009801701520274164803502d202340fe810f0059008e093809d010a004c02681688043291c0564013818e01c2007c9bb13860c6407e4003807203e40404001802602c4000810701ae2c1401180b100aa000c04f80d7160a017c029800f003e03c4661832d017e032c07487528007000404e80550162018c083807107c6000c00d82ab09920e6c1db83c4800702c400080d7018a2c14009810701de000a000c0d70001000e0018020804703bc01080db012e03b45494021804a2a3a000c0b10042026405d80230001009610b8a8c80030154029808b00820cb43a980db01da2a5c1998000804302c402f809500aa014c007802100e20244059832d0049008e0078053004600f400f8055065a02f405a403d804601f40784023807a01f4058805f0046016c05c402581a603fc012403d8162006c159802306b6017c070402380aa02c400d8053003e0c9c009805f000a0364264803d07460954071822501ca01b408d8023019a033a011c11b0a52008a071c0b1013e089a070c095033900f6058801b00a6003c071805f00c600f4070855681b302c400d82ab05660f8c04f807081af02dc06b40b180a6015408580d903e2007c0588c3481b3014c06c805502170cb44e18333134d036600f899703e1035e0238070812f036c0fe80e68127001c0fe8097012501760d8805c8003035c000400380060362084c0031599033600180cc812b000c04a40b1800602c2083c37d0001041600182fe8207000c59740c180060302080c003064503fe07f800081fb000c21f40fb800622f207bc0030c4903ce00189f281d7000c0c240e980060712073c0030c9d037e00186408113000c04440dd800619ea033c00300cd036e00181c681ab000c5b040d380062952068c00319a903263028000818f078c00040c59566000205dc42b000102de20a80008167104400040af85d20002055c0030f2d02a60018518814f000c41540a5800620ba049c0031051023e00181d2811b000c42c408b80060742043c0030dbd021600186e28107000c36e408180061b9a03fc0030c1d01ee001885c80f3000c3544077800605aa03ac42d000101c6217800080df000c3354069800619c2030c0030ae90176001874880b3000c35d405780061e7a027c0030f4901361778000809701f400a404987020002023c19f0001010e00187ba807f0bb4000403980060e54658402194c6000200bc2e7000100560018b8e800f2ee4001c0010342005400382070002000c1be80168007000401f813d004200541c2800300721514003403f800e043c000807f000626a404d8a148073008421e4003800200841c2813d0236000c4d94021804200041bd8015053d00b66488abc804300041bb80150b0d005e00a80210b0d005600b8049002a015c0034015800204f400081e9008e04cc03d8b7f0626005c637816d13ae2a542268abb007e01d40ea80e3023600b41c3832d020e005403080c4805b011c0f4848d002f00040f483c300fe10a40248377005a005c13480db0072010c04280e3007626ca021c491136500ee4fe88a2807300040f4816712ee01fc02e89b301422b1a016c00112ee012403f81d7136627f405080dc800f000409e8001000e00b41be8cae805b001c0258caf0072001c01680a30df500b60008377005a00ec03f82c90086001c01d8aed00020684003807f05922af423e84a309e6028c515862a809700040168039000e00ec03f82c90bba17842ef85e5157a11f4251804b06ee12542f3404b82d21802016c007007207ec0694007800e00860248168800f00040248021008e001c00b847513e1001e000802100f625dc02480470626001c23a8a60800f00040d0807f0866001c57f802c808f024c07a4021800204f40238021006a2e42023c1690aae0084023873114ce0002023c001008e155c01d807f05920df4027871d0ac61cdc3a283c908160c740b282b50906121423c848b092e032453540478002008401c870d06fa05a438840438e321cd4303804280430004024804b03fa01fc16480210aae0f242858c970185008600081a10092012c0fe803b02ca0f8402380211505011e000804b00fe0b2402481fd02ca2cb423b848908fa128c023803b07c206841bb834b0072134c129825900d20af418c8b3101660f0452b80d10a51012e0238001007206845158542809304f40004047800204f40b48001007200ec03f82c90e3a1c4413c81fd183a142a021c31d10a900ee5bf800080730e44000402d8002131426d8763005a030c5a48328806b0dcc000402d81d213e2015c37b0001006e188801a804b000403f8753087e01ac5424023865e290c52d82f7145d008618c831b0e41006e1c48001811e006c00080a70362020200dc001014e05a40214001800200840158025014e00d400f801b011a008c1ba80b7067a06c4057803a8057000401580090cfe01e2015c08d014e008c0d8818b0002030c53c4025804a00ac1d1808c8057029c0638273015100960538001003e00e402380b7033601340168025005609dc00480490096031a012c025000100b6000801f018601241f0897a8057029c01c819b008e00d4000801f015600ac02483e1023a031c52b80a500dd00ae01a80ab014e00e403b8001005600dc4b3402b806a02ac01c80a70336011c20c8001003e) (q (ReplayFast.packedGroup 5 0xc0d88056801700340058015020e01940248018801b06dc001400b801606f4001400b801627c40048003036e05a4024806e8017002c0048003020e1342005c00d00162a42006c003037a000c004800d03020222006c00d02e611945ae81bd00de041c03440098002001c001800900160042004c003008600241a881870939002649a810f02e60a5c4be400380860024001800f009200ac397400f8006003c01a80c0801f002400781690e61003e0018009020e027439740038006041c079800f02d1000e00180090e6a003400586b30392004a007c049001d004e5f3840909ca0f3c514400f81ee0026075800901e60374285800f02aa0052007c001001e037428583a9067a000c56f84bf093607ec0158ae900020542007c0dd0006142c1d489cd09fe2b7a004c009176e000a004c00b000200840018073013a004c5f384e309ca127c24d8a4b0e1e07f44e6850a80070204004800f010e02740018084801f020c006800b00f2292c2588449075e0162004c107010a01240b44003805605a2000c00b0002007c1f0800280030004001c00901920052000c00100560124047801f001e03f407380df04fa000c0808935002d003e0578752800300fc000808f003e003c1f08752801f023c078800513750006000804b01e1000600f80fd0046006c1f08319004a003c4cd805100020072007c01f07c2023c0074025803e03f403580051389008e00d808f003e0aac1598009000a0f843a980fd00d60c644e24021813a003406040178022004e15c8078802306dc02e400d875a0034005836316560342006c00d075a142a006c1b70022003449a8042801b0034008834b075609dc00b8007003e006c05482ab04fa07dc0618a31002603cc0d18066802f00441d683ab04f202a419d8173080a061c1b4849d096211240c18105002e0d4403f4017803e01cc0fe80068027127425388ef08c206a40784011875606dc07b81070362013a002c09f0009003603a80048017011c002c9b3000a0274009800b005600d401f809b014227f406a803b16b208bc08181dd0126286a005c013009a001401a8013014200fc0088033001a00c401b800b01de093412e84ee8023001404e801101aa0a7c0104011802e02dc009839900210086002809d0c0227f4009809b142a00840a78017016e2c541ee8194800b26cc00b8013013602dc002819307d603fa002c0d3002601340178005024a297a00cc1690146029200bc0430046005c0938015002600fc04e8169004e00d4012801900ee008452781b70219009e04e870a8033006426c8b8303d6009a012c0290235008e0158126802f004c00b803f000d) (ReplayFast.packedGroup 2 0x401a80090181000600181b7000203dc0038009000a07f40158108800b002c075800d01ea011415482a7000a240a006c003037e06c4030400b8016000c0d880aa8017002c1218009000600ac07d400b8012002c006802b00f50036039800b80120064051809d014d0026006800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19335 : (runProg 6 (evenMask 217) (s19335,get4 s19335 0) p19335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h3 h28 h30 h40 h48 h64 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s19335 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5578 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7061 u35 35) u99 99),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u57 Z3021 57),(R (R Z5112 u84 84) u93 93)⟩,⟨⟨Z484,Z5678,Z484,Z484⟩,⟨(R u121 Z2115 121),(R Z7742 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3716,(R Z5267 u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5996 u4 4),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2342,(R (R u3 Z4261 3) u90 90),(R Z5367 u90 90)⟩,⟨⟨Z1341,Z6588,Z1341,Z1341⟩,(R u116 Z2706 116),(R Z4973 u93 93),Z5471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1759,(R (R (R Z7274 u11 11) u35 35) u99 99),Z1759,Z1759⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R u76 Z587 76),Z5715,(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R Z2162 u46 46) u58 58),Z3778,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z958,Z6080,Z958,Z958⟩,Z2438,(R Z4412 u93 93),(R (R Z5389 u90 90) u127 127)⟩,⟨⟨(R u76 Z1439 76),(R (R Z6764 u4 4) u80 80),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u126 Z2816 126),Z4991,(R Z5516 u93 93)⟩⟩,⟨⟨⟨Z290,Z5617,Z290,Z290⟩,⟨Z1902,(R (R (R Z7470 u35 35) u80 80) u99 99),Z1902,Z1902⟩,(R (R Z3234 u61 61) u64 64),Z5209⟩,⟨⟨(R Z649 u93 93),(R Z5779 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,Z2238,Z3829,(R (R Z5330 u90 90) u93 93)⟩,⟨⟨(R u30 Z1081 30),(R Z6236 u80 80),(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u121 Z2535 121),Z4926,(R (R (R Z5414 u90 90) u117 117) u127 127)⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z6865 u4 4) u35 35) u99 99),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u116 Z2911 116),(R (R Z5057 u84 84) u90 90),(R Z5533 u93 93)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5646 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1974 u104 104),(R (R Z7593 u19 19) u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3570,(R Z5232 u93 93)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5816 u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u76 Z2272 76),Z3881,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨Z1222,Z6460,Z1222,Z1222⟩,Z2611,(R (R Z4948 u90 90) u117 117),Z5434⟩,⟨⟨(R (R Z1653 u80 80) u94 94),(R Z6932 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u121 Z2955 121),(R (R Z5079 u84 84) u90 90),(R Z5554 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5582 u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1743,(R Z7073 u80 80),Z1743,Z1743⟩,(R u57 Z3031 57),(R Z5116 u84 84)⟩,⟨⟨(R u76 Z525 76),Z5684,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z2123 121),(R Z7765 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3733,(R Z5276 u127 127)⟩,⟨⟨Z864,(R Z6008 u4 4),Z864,Z864⟩,(R u126 Z2380 126),(R Z4284 u90 90),(R (R Z5372 u90 90) u127 127)⟩,⟨⟨Z1372,(R (R Z6644 u35 35) u99 99),Z1372,Z1372⟩,(R u116 (R Z2716 u84 84) 116),(R Z4977 u93 93),(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5602,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1764,(R (R Z7297 u28 28) u80 80),Z1764,Z1764⟩,(R u116 Z3105 116),(R Z5196 u90 90)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5727,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z2180,Z3784,(R Z5314 u90 90)⟩,⟨⟨(R (R (R Z992 u19 19) u28 28) u52 52),(R Z6172 u11 11),(R (R (R Z992 u19 19) u28 28) u52 52),(R (R (R Z992 u19 19) u28 28) u52 52)⟩,(R (R Z2450 u112 112) u127 127),(R Z4904 u84 84),(R Z5394 u90 90)⟩,⟨⟨(R u30 Z1455 30),(R (R Z6796 u4 4) u28 28),(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2827,Z5007,(R (R Z5520 u93 93) u127 127)⟩⟩,⟨⟨⟨Z295,Z5622,Z295,Z295⟩,⟨(R Z1923 u117 117),(R Z7485 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3339,(R Z5218 u117 117)⟩,⟨⟨Z653,(R (R Z5785 u117 117) u127 127),Z653,Z653⟩,Z2242,Z3837,(R (R Z5335 u90 90) u93 93)⟩,⟨⟨Z1108,(R Z6304 u80 80),Z1108,Z1108⟩,(R u121 Z2548 121),(R Z4933 u117 117),(R Z5418 u93 93)⟩,⟨⟨Z1560,Z6887,Z1560,Z1560⟩,(R u57 Z2940 57),(R Z5062 u84 84),(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5653,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z2019 71),(R Z7627 u19 19),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3609,Z5236⟩,⟨⟨(R u71 Z745 71),(R Z5836 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2282,Z3885,(R Z5352 u90 90)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),Z6492,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R (R (R Z2637 u19 19) u35 35) u52 52),(R Z4952 u93 93),Z5443⟩,⟨⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z6939 u35 35) u80 80) u99 99),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u121 Z2959 121),(R (R Z5085 u84 84) u90 90),(R (R Z5558 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5586 u93 93) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1750,(R (R (R (R Z7195 u11 11) u35 35) u80 80) u99 99),Z1750,Z1750⟩,(R u121 Z3046 121),(R (R Z5126 u84 84) u127 127)⟩,⟨⟨(R Z545 u67 67),(R Z5701 u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z2131,Z7791,Z2131,Z2131⟩,Z3739,(R Z5291 u127 127)⟩,⟨⟨Z882,(R Z6028 u4 4),Z882,Z882⟩,(R u126 Z2393 126),(R Z4308 u90 90),(R Z5379 u90 90)⟩,⟨⟨Z1389,Z6700,Z1389,Z1389⟩,(R (R Z2740 u54 54) u61 61),Z4981,(R Z5507 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5606,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 Z1860 116),Z7384,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5200 u90 90)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5738,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,Z2187,Z3792,(R Z5318 u90 90)⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R Z6188 u11 11),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,(R u48 Z2461 48),(R Z4915 u84 84),(R Z5405 u90 90)⟩,⟨⟨(R u62 (R u30 Z1507 30) 62),(R Z6825 u4 4),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z5021,(R Z5524 u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5627,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7518,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3470,(R Z5223 u93 93)⟩,⟨⟨(R u30 Z658 30),(R Z5792 u117 117),(R u30 Z658 30),(R u30 Z658 30)⟩,(R u48 Z2247 48),Z3860,(R (R (R Z5339 u90 90) u93 93) u127 127)⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z6324 u35 35) u80 80) u99 99),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2584 u52 52) u58 58),(R Z4939 u90 90),(R Z5422 u93 93)⟩,⟨⟨(R (R Z1600 u87 87) u93 93),(R (R Z6894 u35 35) u99 99),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u57 Z2947 57),(R Z5070 u84 84),(R Z5542 u93 93)⟩⟩,⟨⟨⟨Z440,Z5661,Z440,Z440⟩,⟨(R u40 Z2042 40),Z7674,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3635,Z5244⟩,⟨⟨(R Z754 u80 80),(R (R Z5964 u4 4) u11 11),(R Z754 u80 80),(R Z754 u80 80)⟩,(R Z2289 u112 112),Z4100,(R Z5357 u90 90)⟩,⟨⟨Z1235,(R Z6536 u28 28),Z1235,Z1235⟩,(R u116 Z2693 116),Z4960,(R Z5450 u117 117)⟩,⟨⟨(R u65 Z1703 65),(R Z6995 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2963 121),(R Z5089 u84 84),(R Z5563 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5590,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1755,(R (R Z7248 u11 11) u28 28),Z1755,Z1755⟩,(R u121 Z3059 121),(R Z5155 u84 84)⟩,⟨⟨(R u76 Z580 76),(R Z5706 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z2151,Z7837,Z2151,Z2151⟩,Z3762,(R Z5303 u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6052 u19 19),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u48 Z2402 48),(R Z4384 u93 93),(R Z5384 u90 90)⟩,⟨⟨Z1393,(R (R Z6716 u4 4) u80 80),Z1393,Z1393⟩,(R u126 Z2809 126),(R Z4987 u117 117),(R Z5511 u93 93)⟩⟩,⟨⟨⟨Z247,Z5612,Z247,Z247⟩,⟨Z1879,(R (R Z7449 u28 28) u80 80),Z1879,Z1879⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5205 u90 90)⟩,⟨⟨Z629,Z5758,Z629,Z629⟩,Z2221,Z3823,(R (R Z5326 u90 90) u127 127)⟩,⟨⟨Z1076,(R Z6212 u11 11),Z1076,Z1076⟩,Z2507,Z4922,(R Z5410 u90 90)⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),(R (R Z6845 u4 4) u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2878,Z5044,(R Z5529 u93 93)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5640,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1968,(R Z7530 u28 28),Z1968,Z1968⟩,Z3522,(R Z5227 u93 93)⟩,⟨⟨Z687,Z5802,Z687,Z687⟩,Z2256,Z3864,(R Z5343 u90 90)⟩,⟨⟨Z1182,(R Z6364 u28 28),Z1182,Z1182⟩,(R u116 Z2590 116),(R Z4943 u90 90),(R (R Z5427 u93 93) u117 117)⟩,⟨⟨Z1606,Z6920,Z1606,Z1606⟩,(R u121 Z2951 121),(R (R Z5075 u84 84) u90 90),(R Z5548 u93 93)⟩⟩,⟨⟨⟨Z473,Z5669,Z473,Z473⟩,⟨(R u57 Z2086 57),Z7727,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3708,Z5252⟩,⟨⟨(R u65 Z845 65),(R (R Z5980 u4 4) u19 19),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2316 u46 46) u61 61),(R Z4192 u90 90),(R (R Z5362 u90 90) u127 127)⟩,⟨⟨(R u121 Z1277 121),(R Z6556 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2698 116),(R Z4968 u93 93),Z5456⟩,⟨⟨Z1723,(R Z7055 u19 19),Z1723,Z1723⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5104 u84 84) u93 93),(R Z5574 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5579 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1735 u2 2) u33 33),(R Z7068 u80 80),(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩,(R u57 Z3022 57),(R (R Z5113 u84 84) u93 93)⟩,⟨⟨(R Z491 u90 90),(R Z5679 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z2117 121),(R Z7745 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3718,Z5271⟩,⟨⟨(R u65 Z854 65),(R Z6000 u4 4),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2344,(R (R u3 Z4269 3) u90 90),(R Z5368 u90 90)⟩,⟨⟨(R (R Z1363 u19 19) u28 28),Z6592,(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,(R u116 Z2709 116),(R Z4974 u93 93),(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1760,(R Z7293 u80 80),Z1760,Z1760⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5193 u90 90)⟩,⟨⟨(R u76 Z588 76),(R Z5716 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,Z2166,Z3780,(R Z5311 u127 127)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6092,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z2440,(R Z4416 u93 93),(R Z5391 u90 90)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z6769 u4 4) u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u126 Z2818 126),Z4997,(R (R Z5517 u93 93) u117 117)⟩⟩,⟨⟨⟨Z291,Z5619,Z291,Z291⟩,⟨(R Z1920 u117 117),(R Z7475 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3333,Z5210⟩,⟨⟨(R Z650 u93 93),Z5780,(R Z650 u93 93),(R Z650 u93 93)⟩,(R Z2239 u99 99),Z3830,(R (R Z5331 u90 90) u93 93)⟩,⟨⟨(R u30 Z1087 30),(R Z6244 u19 19),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u121 Z2541 121),Z4927,(R Z5415 u90 90)⟩,⟨⟨Z1553,(R (R (R Z6866 u4 4) u35 35) u99 99),Z1553,Z1553⟩,(R u116 Z2917 116),(R (R Z5059 u84 84) u93 93),(R Z5534 u93 93)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5648 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1975,(R (R Z7594 u19 19) u28 28),Z1975,Z1975⟩,Z3572,(R Z5233 u93 93)⟩,⟨⟨(R Z703 u94 94),(R Z5828 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,Z2276,Z3882,(R Z5349 u90 90)⟩,⟨⟨Z1223,(R (R Z6468 u35 35) u99 99),Z1223,Z1223⟩,Z2613,(R Z4949 u90 90),Z5437⟩,⟨⟨(R (R Z1654 u94 94) u128 128),(R Z6934 u80 80),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2956 121),(R (R Z5080 u84 84) u90 90),(R (R Z5555 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1744,(R (R (R Z7075 u35 35) u80 80) u99 99),Z1744,Z1744⟩,(R u57 Z3032 57),(R Z5117 u84 84)⟩,⟨⟨(R u76 Z526 76),(R Z5686 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z2125 121),(R Z7767 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3735,Z5279⟩,⟨⟨Z875,(R Z6014 u4 4),Z875,Z875⟩,(R u126 Z2382 126),(R (R (R u3 Z4297 3) u90 90) u117 117),(R Z5373 u90 90)⟩,⟨⟨Z1381,(R (R Z6652 u35 35) u99 99),Z1381,Z1381⟩,(R u116 (R Z2717 u84 84) 116),(R (R Z4978 u93 93) u127 127),(R Z5498 u127 127)⟩⟩,⟨⟨⟨Z87,Z5603,Z87,Z87⟩,⟨(R u40 Z1829 40),(R Z7298 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u116 Z3106 116),(R Z5197 u90 90)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5728 u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,Z2183,Z3786,(R Z5315 u90 90)⟩,⟨⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52),(R (R Z6176 u11 11) u80 80),(R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52),(R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52)⟩,(R (R Z2451 u112 112) u127 127),(R (R Z4905 u84 84) u90 90),(R Z5395 u90 90)⟩,⟨⟨Z1458,(R Z6797 u4 4),Z1458,Z1458⟩,Z2830,(R Z5008 u117 117),(R Z5521 u93 93)⟩⟩,⟨⟨⟨Z296,Z5623,Z296,Z296⟩,⟨(R u40 Z1925 40),(R Z7497 u19 19),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3341,Z5219⟩,⟨⟨Z654,(R Z5787 u127 127),Z654,Z654⟩,(R u48 Z2243 48),Z3854,(R (R (R Z5336 u90 90) u93 93) u117 117)⟩,⟨⟨Z1114,(R Z6308 u80 80),Z1114,Z1114⟩,Z2560,Z4934,(R Z5419 u93 93)⟩,⟨⟨Z1566,Z6889,Z1566,Z1566⟩,(R u57 Z2941 57),(R Z5063 u84 84),(R Z5539 u93 93)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5655,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z2023 71),(R Z7631 u19 19),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3610,Z5241⟩,⟨⟨(R u71 Z746 71),(R Z5837 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u76 Z2283 76),(R Z4060 u90 90),(R Z5353 u90 90)⟩,⟨⟨(R (R Z1230 u84 84) u87 87),Z6500,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,(R u116 Z2643 116),Z4953,Z5444⟩,⟨⟨(R u65 Z1692 65),(R Z6949 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2960 121),(R (R Z5086 u84 84) u90 90),(R Z5560 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5587,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1752,(R Z7203 u11 11),Z1752,Z1752⟩,(R u121 Z3047 121),(R Z5136 u84 84)⟩,⟨⟨(R u76 Z574 76),(R Z5702 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z2136,(R (R Z7799 u35 35) u99 99),Z2136,Z2136⟩,Z3756,Z5300⟩,⟨⟨(R (R Z889 u2 2) u17 17),Z6032,(R (R Z889 u2 2) u17 17),(R (R Z889 u2 2) u17 17)⟩,(R u126 Z2394 126),(R Z4316 u93 93),(R Z5380 u90 90)⟩,⟨⟨Z1390,Z6708,Z1390,Z1390⟩,(R (R Z2741 u54 54) u61 61),Z4983,(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5607 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 Z1864 116),(R Z7402 u80 80),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u126 Z3197 126),(R Z5202 u90 90)⟩,⟨⟨Z599,Z5750,Z599,Z599⟩,Z2188,Z3803,(R Z5321 u90 90)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z6192 u11 11),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R u48 (R u40 Z2463 40) 48),(R (R Z4917 u84 84) u117 117),(R Z5406 u90 90)⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),(R (R (R (R Z6841 u4 4) u28 28) u35 35) u99 99),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z5023,(R Z5526 u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5629,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1955,(R Z7525 u28 28),Z1955,Z1955⟩,Z3491,(R Z5224 u93 93)⟩,⟨⟨Z663,Z5793,Z663,Z663⟩,(R u48 Z2248 48),Z3861,(R Z5340 u90 90)⟩,⟨⟨(R Z1126 u94 94),(R Z6328 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2585 u54 54) u58 58),(R Z4940 u90 90),(R Z5423 u93 93)⟩,⟨⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z6901 u11 11),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5071 u84 84),(R Z5543 u93 93)⟩⟩,⟨⟨⟨Z459,Z5663,Z459,Z459⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R (R Z7690 u28 28) u35 35) u99 99),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,Z3665,Z5245⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5968 u4 4),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,Z2295,(R Z4108 u117 117),(R Z5358 u90 90)⟩,⟨⟨(R u57 Z1239 57),(R Z6540 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u116 Z2694 116),(R Z4965 u127 127),Z5452⟩,⟨⟨(R u65 Z1704 65),Z7003,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2964 121),(R (R Z5101 u84 84) u127 127),(R Z5564 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5592,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1756,(R (R Z7249 u11 11) u28 28),Z1756,Z1756⟩,(R u121 Z3060 121),(R Z5163 u84 84)⟩,⟨⟨(R u76 Z581 76),(R Z5707 u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,(R (R Z2157 u46 46) u58 58),Z3763,Z5304⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6056,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u48 Z2404 48),(R Z4392 u93 93),(R Z5385 u90 90)⟩,⟨⟨(R u76 Z1426 76),(R Z6732 u4 4),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u126 Z2812 126),Z4988,(R Z5512 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z5614,(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u39 39),(R Z7457 u80 80),(R (R (R Z1893 u5 5) u33 33) u39 39),(R (R (R Z1893 u5 5) u33 33) u39 39)⟩,Z3231,(R Z5206 u90 90)⟩,⟨⟨Z632,Z5759,Z632,Z632⟩,Z2234,Z3826,(R (R Z5327 u90 90) u93 93)⟩,⟨⟨Z1077,(R Z6218 u11 11),Z1077,Z1077⟩,(R u57 Z2509 57),(R Z4923 u93 93),(R (R Z5411 u90 90) u127 127)⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z6849 u4 4) u35 35) u99 99),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u40 Z2888 40),(R Z5046 u127 127),(R Z5530 u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5642 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1971 u104 104),Z7561,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3564,(R Z5229 u93 93)⟩,⟨⟨Z696,(R Z5803 u117 117),Z696,Z696⟩,(R u48 Z2259 48),Z3868,(R Z5344 u90 90)⟩,⟨⟨Z1193,(R (R (R Z6424 u19 19) u35 35) u99 99),Z1193,Z1193⟩,(R u116 Z2598 116),(R Z4944 u90 90),(R Z5428 u93 93)⟩,⟨⟨(R u30 Z1609 30),(R Z6922 u28 28),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R u121 Z2952 121),(R (R Z5076 u84 84) u90 90),(R Z5549 u93 93)⟩⟩,⟨⟨⟨(R u76 Z477 76),Z5670,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z2089 57),Z7729,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3710,Z5256⟩,⟨⟨(R u65 Z847 65),(R Z5984 u4 4),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2318 u46 46) u61 61),(R Z4200 u93 93),(R Z5363 u90 90)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z6560 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u116 Z2700 116),(R Z4969 u93 93),(R Z5460 u117 117)⟩,⟨⟨Z1724,Z7056,Z1724,Z1724⟩,Z3018,(R (R Z5105 u84 84) u93 93),(R Z5575 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5580 u93 93) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1740,(R Z7070 u80 80),Z1740,Z1740⟩,(R u57 Z3029 57),(R (R (R Z5114 u84 84) u93 93) u127 127)⟩,⟨⟨(R u76 Z522 76),Z5682,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z2119 121),(R (R (R Z7750 u28 28) u35 35) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3719,Z5272⟩,⟨⟨(R u65 Z856 65),(R (R (R Z6002 u4 4) u35 35) u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2345,(R Z4272 u90 90),(R Z5370 u90 90)⟩,⟨⟨(R (R Z1364 u11 11) u28 28),Z6600,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u116 (R Z2714 u84 84) 116),(R (R Z4975 u93 93) u117 117),Z5475⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5597 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1761,(R (R Z7294 u19 19) u80 80),Z1761,Z1761⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5194 u90 90) u93 93)⟩,⟨⟨(R u76 Z592 76),Z5719,(R u76 Z592 76),(R u76 Z592 76)⟩,Z2167,Z3782,(R Z5312 u127 127)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6108,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R (R Z2448 u112 112) u127 127),(R u3 Z4437 3),(R Z5392 u90 90)⟩,⟨⟨(R u30 Z1449 30),(R (R (R Z6780 u4 4) u19 19) u80 80),(R u30 Z1449 30),(R u30 Z1449 30)⟩,Z2825,Z4999,(R Z5518 u93 93)⟩⟩,⟨⟨⟨Z293,Z5620,Z293,Z293⟩,⟨(R Z1921 u117 117),(R Z7476 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3335,Z5216⟩,⟨⟨(R Z651 u93 93),(R Z5782 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z2240 u99 99),Z3833,(R (R Z5332 u90 90) u93 93)⟩,⟨⟨(R u30 Z1090 30),(R (R Z6268 u35 35) u99 99),(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u121 Z2542 121),Z4931,(R (R Z5416 u90 90) u127 127)⟩,⟨⟨Z1554,(R Z6878 u4 4),Z1554,Z1554⟩,(R (R Z2928 u104 104) u128 128),(R Z5060 u84 84),(R Z5536 u93 93)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5649 u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1976 u104 104),(R (R Z7596 u19 19) u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3575,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5829,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R u76 Z2277 76),Z3883,(R Z5350 u90 90)⟩,⟨⟨Z1224,Z6472,Z1224,Z1224⟩,(R (R Z2634 u35 35) u52 52),(R Z4950 u90 90),Z5438⟩,⟨⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z6936 u28 28) u80 80),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u121 Z2957 121),(R (R Z5082 u84 84) u90 90),(R Z5556 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5584 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1746,(R (R Z7154 u35 35) u99 99),Z1746,Z1746⟩,(R u57 Z3033 57),(R Z5121 u84 84)⟩,⟨⟨(R u76 Z529 76),(R Z5698 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z2126 121),(R (R Z7769 u35 35) u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3737,Z5287⟩,⟨⟨Z877,(R Z6016 u4 4),Z877,Z877⟩,(R u126 Z2384 126),(R (R Z4300 u90 90) u117 117),(R Z5376 u90 90)⟩,⟨⟨Z1384,Z6664,Z1384,Z1384⟩,(R u116 (R Z2718 u84 84) 116),Z4979,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5604 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u116 Z1858 116),(R (R (R Z7300 u35 35) u80 80) u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 Z3117 116),(R Z5198 u90 90)⟩,⟨⟨(R u76 Z596 76),Z5729,(R u76 Z596 76),(R u76 Z596 76)⟩,Z2185,Z3787,(R Z5316 u90 90)⟩,⟨⟨Z1023,(R Z6180 u11 11),Z1023,Z1023⟩,(R (R Z2452 u112 112) u127 127),(R (R Z4907 u84 84) u93 93),(R (R Z5396 u90 90) u127 127)⟩,⟨⟨Z1461,(R (R (R Z6808 u4 4) u19 19) u28 28),Z1461,Z1461⟩,Z2836,Z5009,(R Z5522 u93 93)⟩⟩,⟨⟨⟨Z297,(R Z5624 u127 127),Z297,Z297⟩,⟨(R u40 Z1928 40),(R Z7502 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3373,(R Z5221 u127 127)⟩,⟨⟨(R u30 Z655 30),(R Z5788 u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,Z2244,Z3858,(R (R Z5337 u90 90) u93 93)⟩,⟨⟨Z1121,(R (R Z6312 u28 28) u80 80),Z1121,Z1121⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4937 u90 90),(R Z5420 u93 93)⟩,⟨⟨(R (R Z1574 u15 15) u23 23),(R Z6891 u28 28),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,(R u57 Z2945 57),(R Z5065 u84 84),(R Z5540 u93 93)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5658,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z7648 u28 28),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3611,Z5242⟩,⟨⟨(R u71 Z748 71),(R Z5868 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u76 Z2284 76),(R Z4068 u93 93),(R Z5354 u90 90)⟩,⟨⟨(R (R Z1231 u84 84) u87 87),Z6512,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R u116 Z2646 116),Z4954,Z5446⟩,⟨⟨(R u65 Z1694 65),Z6955,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2961 121),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z5561 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5588,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1753,(R (R Z7205 u11 11) u28 28),Z1753,Z1753⟩,(R u121 Z3048 121),(R Z5146 u84 84)⟩,⟨⟨(R u76 Z575 76),(R (R Z5704 u117 117) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z2138,Z7812,Z2138,Z2138⟩,Z3759,Z5301⟩,⟨⟨Z897,Z6040,Z897,Z897⟩,(R Z2396 u112 112),(R Z4376 u93 93),(R (R Z5381 u90 90) u127 127)⟩,⟨⟨Z1391,(R Z6713 u4 4),Z1391,Z1391⟩,(R (R Z2743 u54 54) u61 61),Z4985,(R Z5509 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5608,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z7408 u80 80),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,(R u126 Z3198 126),(R Z5203 u90 90)⟩,⟨⟨Z609,(R Z5752 u127 127),Z609,Z609⟩,(R Z2210 u35 35),Z3805,(R Z5322 u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z6196 u11 11) u28 28),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u48 (R u40 Z2472 40) 48),(R (R Z4920 u84 84) u127 127),(R (R Z5407 u90 90) u127 127)⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),(R (R Z6842 u4 4) u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R Z2876 u87 87) u127 127),(R Z5028 u127 127),(R Z5527 u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5630,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1956,(R Z7527 u28 28),Z1956,Z1956⟩,Z3509,(R Z5225 u93 93)⟩,⟨⟨(R u30 Z664 30),Z5794,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u48 Z2253 48),Z3862,(R Z5341 u90 90)⟩,⟨⟨(R Z1127 u94 94),(R Z6340 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4941 u90 90),(R Z5425 u93 93)⟩,⟨⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6918,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,(R u121 Z2949 121),(R (R Z5072 u84 84) u127 127),(R Z5546 u93 93)⟩⟩,⟨⟨⟨(R u76 Z467 76),Z5667,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z7693 u28 28),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,Z3672,(R Z5246 u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5972 u4 4) u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2306,(R (R u3 Z4145 3) u84 84),(R Z5360 u90 90)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z6542 u28 28) u35 35) u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u116 Z2695 116),(R Z4966 u93 93),(R Z5453 u127 127)⟩,⟨⟨(R Z1706 u99 99),(R (R Z7018 u35 35) u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5102 u84 84) u93 93),(R (R Z5565 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5593,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1757,(R (R (R (R Z7250 u11 11) u28 28) u35 35) u99 99),Z1757,Z1757⟩,(R Z3069 u127 127),(R Z5181 u84 84)⟩,⟨⟨(R u76 Z582 76),Z5712,(R u76 Z582 76),(R u76 Z582 76)⟩,(R (R Z2159 u46 46) u58 58),Z3775,(R Z5306 u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6060,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u48 Z2407 48),(R (R u3 Z4397 3) u93 93),(R Z5387 u90 90)⟩,⟨⟨Z1427,(R (R Z6733 u4 4) u80 80),Z1427,Z1427⟩,(R u126 Z2813 126),Z4989,(R Z5513 u93 93)⟩⟩,⟨⟨⟨Z287,Z5615,Z287,Z287⟩,⟨(R (R (R Z1894 u5 5) u33 33) u39 39),(R Z7458 u80 80),(R (R (R Z1894 u5 5) u33 33) u39 39),(R (R (R Z1894 u5 5) u33 33) u39 39)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5207 u90 90) u127 127)⟩,⟨⟨(R Z646 u93 93),(R Z5760 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,(R Z2236 u99 99),Z3827,(R (R Z5328 u90 90) u93 93)⟩,⟨⟨(R u30 Z1078 30),(R Z6220 u11 11),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u57 Z2512 57),Z4924,(R (R Z5412 u90 90) u117 117)⟩,⟨⟨(R u62 (R u30 Z1518 30) 62),(R Z6852 u4 4),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5050 u127 127),(R (R Z5531 u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z5644,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R Z1972 u104 104),(R (R Z7588 u19 19) u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3568,(R Z5230 u93 93)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5810 u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z2270,Z3875,(R Z5346 u90 90)⟩,⟨⟨Z1195,(R Z6448 u19 19),Z1195,Z1195⟩,(R u116 Z2602 116),(R Z4946 u90 90),(R Z5429 u93 93)⟩,⟨⟨Z1614,Z6923,Z1614,Z1614⟩,(R u121 Z2953 121),(R (R Z5077 u84 84) u90 90),(R (R Z5550 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u76 Z479 76),(R Z5671 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z2095 57),(R (R (R Z7734 u28 28) u35 35) u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3712,Z5262⟩,⟨⟨(R u65 Z849 65),(R Z5988 u4 4),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2320 u46 46) u61 61),(R Z4256 u90 90),(R Z5364 u90 90)⟩,⟨⟨(R u30 Z1305 30),(R Z6568 u28 28),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u116 Z2703 116),(R Z4970 u93 93),(R Z5463 u127 127)⟩,⟨⟨Z1726,(R Z7058 u28 28),Z1726,Z1726⟩,(R u57 Z3019 57),(R (R Z5107 u84 84) u93 93),(R (R Z5576 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5581 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1741,(R (R Z7072 u28 28) u80 80),Z1741,Z1741⟩,(R u57 Z3030 57),(R Z5115 u84 84)⟩,⟨⟨(R u76 Z523 76),(R Z5683 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z2121 121),(R Z7763 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3722,Z5275⟩,⟨⟨Z859,(R (R (R Z6004 u4 4) u35 35) u99 99),Z859,Z859⟩,Z2346,(R Z4276 u90 90),(R Z5371 u90 90)⟩,⟨⟨(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R Z6632 u35 35) u99 99),(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,(R u116 (R Z2715 u84 84) 116),(R Z4976 u93 93),(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5599,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1762,(R Z7295 u80 80),Z1762,Z1762⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5195 u90 90)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5723,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z2177,Z3783,(R (R Z5313 u90 90) u93 93)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z6112 u80 80),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R Z2449 u112 112),Z4440,(R (R Z5393 u90 90) u117 117)⟩,⟨⟨(R u30 Z1450 30),(R (R (R (R Z6786 u4 4) u35 35) u80 80) u99 99),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2826,Z5006,(R Z5519 u93 93)⟩⟩,⟨⟨⟨Z294,(R Z5621 u117 117),Z294,Z294⟩,⟨(R Z1922 u117 117),(R Z7483 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3337,Z5217⟩,⟨⟨Z652,(R Z5783 u117 117),Z652,Z652⟩,(R Z2241 u99 99),Z3835,(R (R Z5334 u90 90) u93 93)⟩,⟨⟨Z1105,(R (R Z6300 u19 19) u80 80),Z1105,Z1105⟩,(R u121 Z2547 121),Z4932,(R (R Z5417 u90 90) u127 127)⟩,⟨⟨Z1557,(R Z6880 u4 4),Z1557,Z1557⟩,(R u57 Z2939 57),(R Z5061 u84 84),(R Z5537 u93 93)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5651 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z2018 71),(R Z7601 u19 19),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3579,Z5235⟩,⟨⟨(R u71 Z742 71),(R Z5832 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u76 Z2278 76),Z3884,(R (R Z5351 u90 90) u127 127)⟩,⟨⟨Z1228,Z6484,Z1228,Z1228⟩,(R (R Z2635 u19 19) u52 52),(R (R Z4951 u90 90) u127 127),(R Z5439 u117 117)⟩,⟨⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6937 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u121 Z2958 121),(R (R Z5083 u84 84) u90 90),(R Z5557 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5585 u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1749,Z7169,Z1749,Z1749⟩,(R u57 Z3034 57),(R (R Z5123 u84 84) u117 117)⟩,⟨⟨Z538,Z5699,Z538,Z538⟩,⟨(R u121 Z2128 121),(R (R Z7778 u35 35) u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3738,(R Z5288 u117 117)⟩,⟨⟨Z879,(R Z6020 u4 4),Z879,Z879⟩,(R u126 Z2391 126),(R Z4304 u90 90),(R Z5377 u90 90)⟩,⟨⟨Z1388,Z6672,Z1388,Z1388⟩,Z2735,Z4980,(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5605,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1859,Z7316,Z1859,Z1859⟩,(R Z3120 u128 128),(R Z5199 u90 90)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5731 u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,Z2186,Z3789,(R Z5317 u90 90)⟩,⟨⟨Z1032,(R (R Z6184 u11 11) u19 19),Z1032,Z1032⟩,(R u48 (R u40 Z2459 40) 48),(R Z4908 u84 84),(R Z5403 u90 90)⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),(R (R Z6814 u4 4) u19 19),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2857,Z5010,(R Z5523 u93 93)⟩⟩,⟨⟨⟨Z298,Z5626,Z298,Z298⟩,⟨(R u40 Z1937 40),(R Z7512 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3447,(R Z5222 u93 93)⟩,⟨⟨Z657,Z5790,Z657,Z657⟩,Z2245,Z3859,(R (R Z5338 u90 90) u93 93)⟩,⟨⟨(R Z1123 u94 94),(R Z6316 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4938 u90 90) u93 93),(R Z5421 u93 93)⟩,⟨⟨Z1585,Z6892,Z1585,Z1585⟩,(R u57 Z2946 57),(R Z5067 u84 84),(R (R Z5541 u93 93) u127 127)⟩⟩,⟨⟨⟨Z436,(R Z5659 u117 117),Z436,Z436⟩,⟨(R u48 (R u40 Z2041 40) 48),Z7659,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,Z3620,(R Z5243 u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R Z5871 u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u76 Z2288 76),Z4080,(R Z5355 u90 90)⟩,⟨⟨(R (R Z1233 u84 84) u87 87),Z6524,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,(R Z2665 u99 99),Z4955,Z5449⟩,⟨⟨(R u65 Z1695 65),(R Z6993 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2962 121),(R (R Z5088 u84 84) u93 93),(R (R Z5562 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1754,(R Z7232 u11 11),Z1754,Z1754⟩,(R u121 Z3058 121),(R Z5148 u84 84)⟩,⟨⟨(R u76 Z576 76),Z5705,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z2145,(R (R Z7827 u35 35) u99 99),Z2145,Z2145⟩,Z3760,(R Z5302 u127 127)⟩,⟨⟨Z909,(R Z6044 u80 80),Z909,Z909⟩,Z2401,(R Z4380 u93 93),(R Z5382 u90 90)⟩,⟨⟨Z1392,(R Z6715 u4 4),Z1392,Z1392⟩,(R (R Z2744 u54 54) u61 61),Z4986,(R Z5510 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5611,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1871,(R (R (R (R Z7446 u28 28) u35 35) u80 80) u99 99),Z1871,Z1871⟩,(R u126 Z3207 126),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R (R (R Z620 u5 5) u9 9) u15 15),Z5753,(R (R (R Z620 u5 5) u9 9) u15 15),(R (R (R Z620 u5 5) u9 9) u15 15)⟩,(R (R Z2213 u11 11) u35 35),Z3806,(R Z5324 u90 90)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z6206 u11 11) u35 35) u99 99),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z4921 u90 90),(R Z5409 u90 90)⟩,⟨⟨(R u62 (R u30 Z1513 30) 62),(R (R Z6844 u4 4) u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z5035 u127 127),(R (R Z5528 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5631 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1957,(R Z7528 u28 28),Z1957,Z1957⟩,Z3512,(R Z5226 u93 93)⟩,⟨⟨Z683,(R Z5795 u127 127),Z683,Z683⟩,(R u48 Z2254 48),Z3863,(R Z5342 u90 90)⟩,⟨⟨(R Z1128 u94 94),(R Z6348 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u116 Z2589 116),(R Z4942 u90 90),(R Z5426 u93 93)⟩,⟨⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z6919 u19 19),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R u121 Z2950 121),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z5547 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u76 Z470 76),(R Z5668 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z2083,Z7708,Z2083,Z2083⟩,Z3707,Z5249⟩,⟨⟨(R u65 Z843 65),(R Z5976 u4 4),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2310,(R (R u3 Z4189 3) u90 90),(R Z5361 u90 90)⟩,⟨⟨(R u121 Z1276 121),(R (R (R Z6544 u28 28) u35 35) u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u116 Z2697 116),(R Z4967 u93 93),Z5455⟩,⟨⟨Z1712,Z7054,Z1712,Z1712⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5103 u84 84) u93 93),(R (R Z5573 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5594 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1758,(R (R Z7254 u11 11) u28 28),Z1758,Z1758⟩,Z3071,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨(R u76 Z586 76),Z5714,(R u76 Z586 76),(R u76 Z586 76)⟩,(R (R Z2161 u46 46) u58 58),Z3776,(R Z5307 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6068,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2413,(R (R (R u3 Z4405 3) u93 93) u117 117),(R Z5388 u90 90)⟩,⟨⟨(R u76 Z1430 76),(R (R (R (R Z6757 u4 4) u11 11) u35 35) u99 99),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u126 Z2815 126),(R Z4990 u127 127),(R Z5515 u93 93)⟩⟩,⟨⟨⟨Z288,(R Z5616 u127 127),Z288,Z288⟩,⟨Z1899,(R Z7464 u80 80),Z1899,Z1899⟩,(R (R Z3233 u61 61) u64 64),(R Z5208 u93 93)⟩,⟨⟨Z647,(R Z5764 u117 117),Z647,Z647⟩,(R Z2237 u99 99),Z3828,(R (R Z5329 u90 90) u93 93)⟩,⟨⟨Z1079,(R Z6224 u11 11),Z1079,Z1079⟩,(R u57 Z2518 57),Z4925,(R (R Z5413 u90 90) u117 117)⟩,⟨⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z6856 u4 4) u35 35) u99 99),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2908,(R Z5051 u117 117),(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5645,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1973 u104 104),(R (R (R (R Z7590 u19 19) u28 28) u35 35) u99 99),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3569,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5815 u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z2271,Z3880,(R Z5347 u90 90)⟩,⟨⟨Z1200,Z6452,Z1200,Z1200⟩,Z2605,(R Z4947 u90 90),Z5433⟩,⟨⟨Z1637,(R (R Z6925 u35 35) u99 99),Z1637,Z1637⟩,(R u121 Z2954 121),(R (R Z5078 u84 84) u90 90),(R Z5551 u93 93)⟩⟩,⟨⟨⟨(R u76 Z481 76),Z5672,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z2112 121),(R Z7737 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3713,Z5266⟩,⟨⟨(R u65 Z851 65),(R (R Z5992 u4 4) u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2339,(R (R Z4260 u90 90) u93 93),(R Z5365 u90 90)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z6580,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u116 Z2704 116),(R Z4971 u93 93),(R Z5469 u117 117)⟩,⟨⟨Z1729,Z7059,Z1729,Z1729⟩,(R u57 Z3020 57),(R (R Z5109 u84 84) u93 93),(R (R Z5577 u93 93) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19335 ok19335)
