import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s38094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 999887084515278880) (lf 57349)) (node (lf 55528088969251) (lf 100066027552796) (lf 55528088969251) (lf 55528088969251)) (node (lf 114362699776136) (lf 963875879145439290) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449927727) (lf 1130517866685792292) (lf 7449927727) (lf 7449927727))) (node (node (lf 900799099506311300) (lf 12214255623) (lf 8191327239711350259754) (lf 900799099506311300)) (node (lf 4228243499) (lf 864791188308672552) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252525584) (lf 117660629778496) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 136905708208312) (lf 6124949611188743929864) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14026940553) (lf 15436144742) (lf 14026940553) (lf 14026940553)) (node (lf 34638710399019) (lf 136347495776296) (lf 34638710399019) (lf 34638710399019)) (node (lf 48934106505241) (lf 1035944469373599828) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162395) (lf 936849886690279432) (lf 3162395) (lf 3162395))) (node (node (lf 51129505521677) (lf 1035933474257109016) (lf 51129505521677) (lf 51129505521677)) (node (lf 1017928978064244931) (lf 1026915280154820652) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 107598678076773038304034852) (lf 1130525561388253192) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342667) (lf 738672809240461334) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597573) (lf 1138712) (lf 855774096133701668) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 7527136358968959959068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112163810721930) (lf 13690830906) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 1130507971483648042) (lf 974947) (lf 974947))) (node (node (lf 42333143932933) (lf 125351036928007) (lf 12348883014) (lf 42333143932933)) (node (lf 1581231) (lf 125351036928040) (lf 1581231) (lf 1581231)) (node (lf 14430150867) (lf 8486421118188385828936) (lf 14430150867) (lf 14430150867)) (node (lf 7449862207) (lf 7969669054559328321544) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295474323) (lf 864776894657298456) (lf 14295474323) (lf 14295474323)) (node (lf 4362575901) (lf 11543199788) (lf 4362575901) (lf 4362575901)) (node (lf 136354006204616) (lf 126458199326806) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 7969876220142187741192) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 116555346771992) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 7527136373262611120182) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214755541699262988326) (lf 1130525561656688652) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473755) (lf 8191210135125922136086) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 100064886702120) (lf 101166210400294) (lf 2483134469)) (node (lf 1333122667058069512) (lf 918820093004709916) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 121510062301381) (lf 737338) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 1130511271360757822) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 13422878792) (lf 7969876249829001691198) (lf 647185)) (node (lf 1515685) (lf 1026930672914726952) (lf 1515685) (lf 1515685)) (node (lf 14832804051) (lf 13422641224) (lf 14832804051) (lf 14832804051)) (node (lf 3350935) (lf 7231844327605877866504) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 918828887084204056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935550638) (lf 7822320301741961707564) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241820701) (lf 136354743648356) (lf 6241820701) (lf 6241820701)) (node (lf 3424567) (lf 1071931485487693832) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 819740897712603164) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 7822338321638029361206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139051561) (lf 1130491477735243802) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457383) (lf 7453250302382673575962) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 819749693805658123) (lf 7969930279830390702118) (lf 581639)) (node (lf 1417261) (lf 126454307012636) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8412616123096857378880) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 16845176902) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695903) (lf 14362402902) (lf 972891874627551302) (lf 1695903)) (node (lf 135802102669463) (lf 14362001448) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 1026932871938129996) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326221) (lf 747672309632122888) (lf 3326221) (lf 3326221))) (node (node (lf 50029725442067) (lf 105557411708952) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526433) (lf 116559775957036) (lf 12953526433) (lf 12953526433)) (node (lf 6913040483) (lf 138003608412254) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 999900281742016524) (lf 3506497) (lf 3506497))) (node (node (lf 2617548835) (lf 7527046286976412385308) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 9150548930943806783542) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 138001058627616) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 8191102054232423186464) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548869) (lf 3506559) (lf 972865487422292000) (lf 548869)) (node (lf 11611185315) (lf 864776894657544220) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1035933474257109050) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 1130496976098770982) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1138699) (lf 1026920777309929483) (lf 999903583229689918) (lf 1138699)) (node (lf 7449600047) (lf 963870381587218472) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 1035933474257322048) (lf 14027448525) (lf 14027448525)) (node (lf 761917) (lf 8190984947447971807240) (lf 761917) (lf 761917))) (node (node (lf 1204243) (lf 1138794) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 7527091331768779194412) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865689) (lf 14227947604) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 1071957875511640072) (lf 3293467) (lf 3293467))) (node (node (lf 10478164998020239958028) (lf 13422362648) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 55530505183301) (lf 864791188308705334) (lf 55530505183301) (lf 55530505183301)) (node (lf 129757741858980) (lf 1130488178260787212) (lf 129757741858980) (lf 129757741858980)) (node (lf 3342675) (lf 747680006213517334) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597575) (lf 819740903416971292) (lf 936838889426518052) (lf 1597575)) (node (lf 127005875364007) (lf 8412580074508629049372) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 1117004865827602490) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 1130517867088445482) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 126453166161978) (lf 999910180299456586) (lf 81000834017446539126980612)) (node (lf 1581201) (lf 900825483422728232) (lf 1581201) (lf 1581201)) (node (lf 14430134419) (lf 8412670170690432434248) (lf 14430134419) (lf 14430134419)) (node (lf 210014103650366) (lf 6272586614173472079880) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1745053) (lf 963856087935844376) (lf 1745053) (lf 1745053)) (node (lf 35738356244527) (lf 1116987273641410604) (lf 35738356244527) (lf 35738356244527)) (node (lf 51133398212635) (lf 9150611998930776129622) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522857) (lf 936823494653034504) (lf 3522857) (lf 3522857))) (node (node (lf 6375596059) (lf 737304) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 105565330604086) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857387704486) (lf 1130493676490096662) (lf 130857387704486) (lf 130857387704486)) (node (lf 3277151) (lf 82470351978518) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122437) (lf 109960223064104) (lf 999900283486847014) (lf 1122437)) (node (lf 32438747488291) (lf 8412670146501176623132) (lf 32438747488291) (lf 32438747488291)) (node (lf 121509793800333) (lf 136347495645242) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 999903578733396030) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 13691314252) (lf 999903577189695550) (lf 1187979)) (node (lf 34638307581975) (lf 112156226453544) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368581) (lf 9150611991234194735176) (lf 14564368581) (lf 14564368581)) (node (lf 3383707) (lf 720650714149552136) (lf 3383707) (lf 3383707))) (node (node (lf 963857191810515078) (lf 11543085080) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015575691422) (lf 8486403088396713525292) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 1035953265735155812) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 828747003226963980) (lf 3391803) (lf 3391803))) (node (node (lf 35736342732825) (lf 918820090991149084) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 8486421108292781178934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930564976683) (lf 138001058578458) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441003) (lf 972878684917268506) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 94564040146955) (lf 999890383721447462) (lf 1122313)) (node (lf 11068316684945203691532) (lf 9150611967044938924060) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449731143) (lf 112163071557696) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 138002266128458) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140957193) (lf 1117010364661170262) (lf 1071975465952673862) (lf 1140957193)) (node (lf 135802505322647) (lf 125351037190184) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 126457528238156) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 747672311913824264) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 6040272920) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 963864884297777196) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1130488177992351752) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 8191327223218675843084) (lf 3195205) (lf 3195205))) (node (node (lf 6644129827) (lf 94568469331996) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 1116992771199811638) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 1130514567882424352) (lf 1941733) (lf 1941733)) (node (lf 3506553) (lf 101165807747104) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 9328459800) (lf 6272640672762163413028) (lf 286739)) (node (lf 15369347237) (lf 963856087936090140) (lf 15369347237) (lf 15369347237)) (node (lf 58829979607107) (lf 963880277192015930) (lf 58829979607107) (lf 58829979607107)) (node (lf 2105583) (lf 137999849930790) (lf 2105583) (lf 2105583))) (node (node (lf 614411) (lf 100064887128118) (lf 909834889216999492) (lf 614411)) (node (lf 1958063) (lf 1035927976698888232) (lf 1958063) (lf 1958063)) (node (lf 14027432081) (lf 12885770304) (lf 14027432081) (lf 14027432081)) (node (lf 2056413) (lf 6124994647185017716744) (lf 2056413) (lf 2056413))) (node (node (lf 1237139) (lf 125353654567012) (lf 1237139) (lf 1237139)) (node (lf 11584834534455804051482) (lf 819749697295401004) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762043093) (lf 9150611997831264501844) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178785) (lf 7674701293364533772296) (lf 3178785) (lf 3178785))) (node (node (lf 14832345243) (lf 963882476215304216) (lf 14832345243) (lf 14832345243)) (node (lf 97926090784102505085681668) (lf 963870381587251254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1130494775330652172) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 7453250300183650320406) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 10470088732) (lf 1071946878650482724) (lf 1335443)) (node (lf 1035927981531652230) (lf 7822320292945868685340) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 1026937269984591930) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 1130534359763107882) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 9329000506) (lf 114361558171728) (lf 112711552835717)) (node (lf 3959840787) (lf 12885426216) (lf 3959840787) (lf 3959840787)) (node (lf 51133264076869) (lf 117661166649416) (lf 51133264076869) (lf 51133264076869)) (node (lf 3162371) (lf 7453178234893030866952) (lf 3162371) (lf 3162371))) (node (node (lf 30238247673875) (lf 105557411561496) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576148527) (lf 7896071249239915102252) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287955625001034) (lf 868442) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3309867) (lf 1071931485487415304) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 136347495645208) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 9150449851752004452406) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 1130507970141470742) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 999881587628425238) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 9328869416) (lf 855775193363628070) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 117658213859356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 16643981370) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147479) (lf 138001863196740) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 112159515033676) (lf 972881980096708670) (lf 1695889)) (node (lf 11437512784544503578646) (lf 112157300195368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106587207) (lf 116561923440716) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260681) (lf 7969732104954111623176) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 1116987273641295896) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047702560) (lf 918828888023990316) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12913148743045081579550) (lf 137998105485324) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522875) (lf 828753600296828940) (lf 3522875) (lf 3522875))) (node (node (lf 106113677910173) (lf 10469310492) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259987013) (lf 8412670160794827784246) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164705535475786) (lf 1130514567479771162) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3482023) (lf 972862188887408666) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 11543863340) (lf 936849888971980842) (lf 40134926082057)) (node (lf 11611234469) (lf 918828887084204072) (lf 11611234469) (lf 11611234469)) (node (lf 16040730831) (lf 7896161332227578953792) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583272) (lf 138002668781648) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957257) (lf 125353654517850) (lf 972888577166475338) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 15435874344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270019068054) (lf 1026932872340865100) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211543) (lf 765686708141637640) (lf 3211543) (lf 3211543))) (node (node (lf 711654513434574986) (lf 136347495383064) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 1026915279752085548) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1130496974085505032) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 8191048005539336503318) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 136351656640566) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 1130534359092019232) (lf 15906676909) (lf 15906676909)) (node (lf 3375485) (lf 101165808025632) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 109960223064088) (lf 7010528450110397169700) (lf 1106053)) (node (lf 1368103) (lf 1035913683047759900) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1035937872303685690) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753462198480) (lf 91267317694502) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1663115) (lf 9328869434) (lf 107764488405060) (lf 1663115)) (node (lf 12819226791) (lf 109955995090984) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1035933474525855808) (lf 5839167571) (lf 5839167571)) (node (lf 140754267504860) (lf 7231799291609604079624) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10403111059) (lf 1117019160754192486) (lf 10403111059) (lf 10403111059)) (node (lf 4362575931) (lf 918828887084318764) (lf 4362575931) (lf 4362575931)) (node (lf 119311374647496) (lf 1035945568885227606) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326241) (lf 8781505937789120135176) (lf 3326241) (lf 3326241))) (node (node (lf 990879889489084556) (lf 116554273030168) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571876035) (lf 1035927976698921014) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 1130511268005314572) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490135) (lf 101165136936982) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 85771235967004) (lf 765703203097755686) (lf 1089541)) (node (lf 57727112241161) (lf 918820091930968092) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 14362001466) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 138002669437008) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 12885426187) (lf 122058139566174) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 918844280247222312) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262509879364) (lf 1035937872303833160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3252619) (lf 6125039683181291503624) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 7113867288) (lf 47832447049751) (lf 47832447049751)) (node (lf 96111964126363120197550110) (lf 8486367059599694495788) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869909) (lf 1117018059967332442) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 936823496263729160) (lf 3457325) (lf 3457325))) (node (node (lf 10671579287) (lf 16643981336) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 8412616117599299239990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 1130517865746268182) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539301) (lf 6272640667264605274138) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 125353654517800) (lf 972868784883286054) (lf 13221798021)) (node (lf 783720904639398026) (lf 1035913683048022044) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 126450951569466) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 1130534361507938372) (lf 974903) (lf 974903))) (node (node (lf 1302663) (lf 14228217940) (lf 936856481612562500) (lf 1302663)) (node (lf 105015777091735) (lf 1026937269984591912) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470535) (lf 9150539935839179931724) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195149) (lf 6272640657369000624136) (lf 3195149) (lf 3195149))) (node (node (lf 1261056276323049480) (lf 100061598367768) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 106115691389089) (lf 918828889097732140) (lf 106115691389089) (lf 106115691389089)) (node (lf 14966964382) (lf 138000118751274) (lf 14966964382) (lf 14966964382)) (node (lf 3375425) (lf 882806691430170636) (lf 3375425) (lf 3375425))) (node (node (lf 864779649745649808) (lf 6715389547731715719196) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453641) (lf 117659958689846) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355938164155175485482) (lf 1130534358689366042) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506547) (lf 7969732118148251156512) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79791760605869319544422404) (lf 100064886734902) (lf 7453340383171314171946) (lf 79791760605869319544422404)) (node (lf 15906218149) (lf 1026915279751708712) (lf 15906218149) (lf 15906218149)) (node (lf 1071978771065200842) (lf 8486457142587358347328) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 141303956054201) (lf 1130534363252768862) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187981) (lf 9329000538) (lf 1187981) (lf 1187981)) (node (lf 16711622839) (lf 125351439925288) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 117661971955796) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 855785093397463048) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 963875879145439256) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 126455380754476) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 137997836664840) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 720658410730946582) (lf 3195211) (lf 3195211))) (node (node (lf 12013887651) (lf 7527091322972686172188) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 1035927976967716918) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076833871) (lf 1130507971080994852) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473789) (lf 7969876233336327274528) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 87967910117408) (lf 90117)) (node (lf 55528357404707) (lf 8412535038512355262492) (lf 55528357404707) (lf 55528357404707)) (node (lf 118760746287240) (lf 105559156588602) (lf 118760746287240) (lf 118760746287240)) (node (lf 13503516619794991923246) (lf 1130525563267301412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900799099506311300) (lf 12214919222) (lf 972870984980430890) (lf 900799099506311300)) (node (lf 7449468971) (lf 900819985864507432) (lf 7449468971) (lf 7449468971)) (node (lf 1513254010252492816) (lf 9150548936441364922432) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140754200232120) (lf 6272523563778688778248) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1319057) (lf 15435874315) (lf 1319057) (lf 1319057)) (node (lf 34638710399003) (lf 819749694074175532) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882073) (lf 116555346821204) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 972878683709308936) (lf 3195163) (lf 3195163))) (node (node (lf 10478164998020239958042) (lf 105560230330392) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613893) (lf 9150611975841031946284) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 137997836943368) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 6272640665065582018582) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138823) (lf 125353654517784) (lf 936838887815823396) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 7822284264148849655836) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263322349706) (lf 1026932871938015290) (lf 113263322349706) (lf 113263322349706)) (node (lf 974931) (lf 1130511270018580522) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 125351036928011) (lf 130854232637510) (lf 42334217805837)) (node (lf 12953428113) (lf 126450682773544) (lf 12953428113) (lf 12953428113)) (node (lf 14295916739) (lf 918844282260521032) (lf 14295916739) (lf 14295916739)) (node (lf 210014640652382) (lf 8191029983444245594120) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1745043) (lf 900805692213133336) (lf 1745043) (lf 1745043)) (node (lf 4094009373) (lf 1026915279751823404) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189259) (lf 14362165334) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260711) (lf 8191237149027105013768) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 1117009263874179096) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 7822284278442500816950) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 1130534357749841932) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 855766399552307222) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 3892641799) (lf 909828290939273254) (lf 4630618117)) (node (lf 1400875) (lf 9150503880653881835548) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 125351037190202) (lf 130306155323589) (lf 130306155323589)) (node (lf 1126035161941164210) (lf 138001460543550) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 385035) (lf 13422911560) (lf 882809987549134910) (lf 385035)) (node (lf 12349489316) (lf 1035937872303685672) (lf 12349489316) (lf 12349489316)) (node (lf 14295916741) (lf 136352864600136) (lf 14295916741) (lf 14295916741)) (node (lf 3449251) (lf 720650711867850760) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 954857684640038936) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935550622) (lf 7896107278036934131756) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241755165) (lf 15435907174) (lf 6241755165) (lf 6241755165)) (node (lf 3473719) (lf 6051207673089068548108) (lf 3473719) (lf 3473719))) (node (node (lf 14966841503) (lf 85765799608348) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 918834385582129206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 1130493676758532122) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539303) (lf 7674611231267590848538) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1122439) (lf 94561892663303) (lf 936839988938145830) (lf 1122439)) (node (lf 33538124898341) (lf 10469851164) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989323) (lf 900825485704495168) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 138004682096710) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695919) (lf 14362001419) (lf 114356189265990) (lf 1695919)) (node (lf 105015642841255) (lf 1035945568885194792) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881943) (lf 1035940071327088716) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 7453232278088559411208) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 109955995090968) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248559289) (lf 8412670155297269645356) (lf 17248559289) (lf 17248559289)) (node (lf 7181475939) (lf 138004682154094) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 101164465848332) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 7822194192156302082076) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 12214550582) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693645) (lf 1130507970812559392) (lf 7315693645) (lf 7315693645)) (node (lf 3424633) (lf 747685506053357600) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 3539327) (lf 8781623044573571514400) (lf 155659)) (node (lf 125905692565667) (lf 900805692213379100) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 105560230330426) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040960209) (lf 138001058676774) (lf 16040960209) (lf 16040960209))) (node (node (lf 106507) (lf 1026920779927552054) (lf 104465953521726) (lf 106507)) (node (lf 1433771) (lf 100061598367784) (lf 1433771) (lf 1433771)) (node (lf 14027448521) (lf 105560230543424) (lf 14027448521) (lf 14027448521)) (node (lf 1711431637323710524) (lf 630578721601978376) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1812127763) (lf 16644104312) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 819749696221659180) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 136353669906516) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375389) (lf 7231979435594699227144) (lf 3375389) (lf 3375389))) (node (node (lf 10805813403) (lf 1035937872303685656) (lf 10805813403) (lf 10805813403)) (node (lf 55531042054213) (lf 900819985864540214) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909249589412) (lf 720652914045222924) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375445) (lf 7969741119849947774998) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 85771235573788) (lf 8191327236412815376420) (lf 1204363)) (node (lf 819750800901554310) (lf 8486367050803601473564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 963886874261880890) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 1130522265135022122) (lf 679987) (lf 679987))) (node (node (lf 95117487743109) (lf 7114014727) (lf 111063023288394) (lf 95117487743109)) (node (lf 105564794618000) (lf 918839882200645672) (lf 105564794618000) (lf 105564794618000)) (node (lf 963886882651390098) (lf 8486457146985404858440) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2105593) (lf 828747002958528520) (lf 2105593) (lf 2105593))) (node (node (lf 1745029) (lf 85767946993688) (lf 1745029) (lf 1745029)) (node (lf 4362592315) (lf 7379562415175108132908) (lf 4362592315) (lf 4362592315)) (node (lf 52232909905995) (lf 9150621006130030886998) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195179) (lf 972852292208869384) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 125351037190168) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 8412580088802280210486) (lf 125907571875973) (lf 125907571875973)) (node (lf 135255434215590) (lf 1130494776001740822) (lf 135255434215590) (lf 135255434215590)) (node (lf 3318163) (lf 7969930271034297679894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 112159514787880) (lf 101166210678822) (lf 11074084997)) (node (lf 58827831894059) (lf 8486457122796149047324) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132676) (lf 15301640250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 1130525565012131902) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 13691347020) (lf 104460584534078) (lf 1187975)) (node (lf 65424633159703) (lf 13690830888) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 9150620998433449492552) (lf 14832804037) (lf 14832804037)) (node (lf 3178761) (lf 828752500516749320) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 1026915279751708696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 900814490588217388) (lf 1581121) (lf 1581121)) (node (lf 121510263619740) (lf 9150621013826612281444) (lf 121510263619740) (lf 121510263619740)) (node (lf 3440955) (lf 7010483400919983849484) (lf 3440955) (lf 3440955))) (node (node (lf 87045020344130017658339344) (lf 954848888546983964) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1646665) (lf 7896161326730020814902) (lf 1646665) (lf 1646665)) (node (lf 61030076801099) (lf 1130507970409906202) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457387) (lf 101165405372442) (lf 3457387) (lf 3457387)))) (node (node (node (lf 40134925950981) (lf 94567328858156) (lf 1071947978162110502) (lf 40134925950981)) (node (lf 11068532865973856059428) (lf 819749693805658152) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7449862223) (lf 8412634137495366893632) (lf 7449862223) (lf 7449862223)) (node (lf 1117028512710705334) (lf 1130534361910591562) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2214731789) (lf 1106010) (lf 122052770775110) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 7114276904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621101266) (lf 13691076684) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293455) (lf 8781397851398063046664) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 475160) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 117659287601196) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1130491476527284232) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 6272586621870053474326) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 8412490002516081475612) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 125356540198966) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941709) (lf 1130517866417356832) (lf 1941709) (lf 1941709)) (node (lf 3539321) (lf 936849888300892192) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 100064618266648) (lf 828753601907441700) (lf 548883)) (node (lf 125905692565637) (lf 85767947239452) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 109957203165242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958097) (lf 1130514568285077542) (lf 1958097) (lf 1958097))) (node (node (lf 1155211) (lf 105562444922938) (lf 936856486981271620) (lf 1155211)) (node (lf 11745452199) (lf 100062672109608) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 136352327729216) (lf 14027399313) (lf 14027399313)) (node (lf 2105581) (lf 6272568599774962565128) (lf 2105581) (lf 2105581))) (node (node (lf 1269907) (lf 1117018061242564708) (lf 1269907) (lf 1269907)) (node (lf 11584834534455803985946) (lf 9150404810258172526636) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136903762043081) (lf 9150621005030519259220) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211553) (lf 7969849198544423469064) (lf 3211553) (lf 3211553))) (node (node (lf 10805813389) (lf 112156226453528) (lf 10805813389) (lf 10805813389)) (node (lf 97926681079912863791333380) (lf 100061598400566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 1130496974353940492) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 855785094336987158) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 10469212171) (lf 828755801064947750) (lf 1597587)) (node (lf 8486322024707295297670) (lf 109961632350236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 1035944469373550650) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023635) (lf 138001461477438) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 136348770959418) (lf 1071971072872398928) (lf 112711552966797)) (node (lf 1499315) (lf 1026926274868150312) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632900) (lf 8412679177889687191624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 7674539163777948139528) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 109955994943512) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 864785692495446060) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287955625000986) (lf 16643981402) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326251) (lf 8191264170624869285896) (lf 3326251) (lf 3326251))) (node (node (lf 10805829783) (lf 15301640216) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 7822320307239519846454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 1130511268676403222) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 1071939182069088278) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 1105960) (lf 855775195645329446) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 9150548916650155622428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854107422429315212) (lf 1035953265466703930) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 1130514570298343492) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 1117004867103031372) (lf 936856480001867844) (lf 1302667)) (node (lf 11437512780695877238806) (lf 1117004865827602472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 8412670172889455689804) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 8191093033839028895752) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 100059450884120) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926223028256) (lf 112161729380396) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967029966) (lf 137998776573974) (lf 14967029966) (lf 14967029966)) (node (lf 3244351) (lf 747674510937079820) (lf 3244351) (lf 3244351))) (node (node (lf 106113677893777) (lf 1026906483658653724) (lf 106113677893777) (lf 106113677893777)) (node (lf 40136939708425) (lf 8486457137089800208438) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535475754) (lf 1130517866014703642) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359091) (lf 6125057710773940551712) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79790579942186610048679940) (lf 1026915282369413164) (lf 972878685991010346) (lf 79790579942186610048679940)) (node (lf 11611234445) (lf 954857684640038952) (lf 11611234445) (lf 11611234445)) (node (lf 14966972619) (lf 954868680159297600) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 1130534362313244752) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436088337) (lf 126452897726554) (lf 972891875701358672) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 868392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621101206) (lf 9150611993433217990732) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3227927) (lf 7453250292487068925960) (lf 3227927) (lf 3227927))) (node (node (lf 86871888846986) (lf 900825483422728216) (lf 86871888846986) (lf 86871888846986)) (node (lf 5570650179) (lf 1035922479141044268) (lf 5570650179) (lf 5570650179)) (node (lf 1035953273856082082) (lf 138001058430984) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 828750302432985110) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 819740897981153308) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 8486529194683838267446) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 1130494776941264932) (lf 15906480301) (lf 15906480301)) (node (lf 3391869) (lf 1071957877122252832) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 117656804573208) (lf 855785095276511268) (lf 1138821)) (node (lf 56628540153895) (lf 85769020981276) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 109958276907066) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974965) (lf 137999850209318) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 475143) (lf 114361557975110) (lf 1155085)) (node (lf 16040452263) (lf 116553870164008) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 9150620994035402981440) (lf 6107603027) (lf 6107603027)) (node (lf 7986864223) (lf 675614715594063880) (lf 7986864223) (lf 7986864223))) (node (node (lf 12013723795) (lf 136348770959466) (lf 12013723795) (lf 12013723795)) (node (lf 4094124077) (lf 954857684640153644) (lf 4094124077) (lf 4094124077)) (node (lf 136354006221012) (lf 117654858448982) (lf 136354006221012) (lf 136354006221012)) (node (lf 3178789) (lf 882780298453483528) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 14227767320) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 100062672142390) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 137998105100300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 1071957876451164182) (lf 3178841) (lf 3178841)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 8781415882289246978086) (lf 872488965)) (node (lf 57727112224777) (lf 112160655638556) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849541) (lf 1026938369496236090) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056371) (lf 138003608961118) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980976582794) (lf 1026926277485690944) (lf 1071978769453793374) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 954873077803057192) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711230532) (lf 1117002666804461640) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3293443) (lf 6272613635771236352008) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 94561892663320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372719) (lf 864785693569187884) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869901) (lf 126450951569498) (lf 6241869901) (lf 6241869901)) (node (lf 3522861) (lf 8191327221019652587528) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 1035953265466703896) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 8486403093894271664182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273269289) (lf 1130525562327777302) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359079) (lf 828753601236353050) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 126452897726504) (lf 999890383050162214) (lf 73735)) (node (lf 95669055742090) (lf 85769021243420) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465223) (lf 1117019159478976570) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 138002265882694) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 1026937272601968724) (lf 8191327254005001420868) (lf 1433735)) (node (lf 135802505339063) (lf 1035944469373550632) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 117661435084876) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 12214255640) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 9150503889449974857772) (lf 141300197744825) (lf 141300197744825)) (node (lf 122609909481630) (lf 138001460928574) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408193) (lf 909828289194442764) (lf 3408193) (lf 3408193))) (node (node (lf 105563922088080) (lf 774704901707366428) (lf 105563922088080) (lf 105563922088080)) (node (lf 57730333745223) (lf 8412679167994082541622) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 1130493677161185312) (lf 1941613) (lf 1941613)) (node (lf 3539315) (lf 8191093047033168429088) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760605869320014209030) (lf 864791193341919286) (lf 7453367404769078444074) (lf 79791760605869320014209030)) (node (lf 1062944631225090188) (lf 1035922479140667432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 954868681233039424) (lf 1712209) (lf 1712209)) (node (lf 140754200477912) (lf 138004682096744) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14026940557) (lf 136348770959450) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 1117018059967332392) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 9150548947436481200212) (lf 66526426882133) (lf 66526426882133)) (node (lf 3424537) (lf 882806691161735176) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236557) (lf 105559156588568) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 11543593004) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280644) (lf 1130514566271811592) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244363) (lf 6125057705276382412822) (lf 3244363) (lf 3244363))) (node (node (lf 15235113123) (lf 7822239228152575868956) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013001) (lf 900825483422728250) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960527) (lf 1130511269615927332) (lf 7449960527) (lf 7449960527)) (node (lf 3506557) (lf 8191237162221244547104) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 936836690403262496) (lf 155653)) (node (lf 55528357437477) (lf 8486322014807327686684) (lf 55528357437477) (lf 55528357437477)) (node (lf 118761216090248) (lf 12885426234) (lf 118761216090248) (lf 118761216090248)) (node (lf 16040911055) (lf 137999715991588) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960827576454) (lf 12214255627) (lf 104465953243198) (lf 109960827576454)) (node (lf 4228243495) (lf 918834384642424872) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010118275088) (lf 12885639232) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 893021) (lf 7010393326728413020168) (lf 893021) (lf 893021))) (node (node (lf 14027071633) (lf 15436177510) (lf 14027071633) (lf 14027071633)) (node (lf 33539064422427) (lf 7084369473998944649260) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 125358553464916) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 999900281473581064) (lf 3244315) (lf 3244315))) (node (node (lf 85837127663781805736280076) (lf 1116998268757737496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042021443) (lf 1035922479409578028) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497435301) (lf 1130534357481406472) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244369) (lf 828753600967917590) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 126452897726488) (lf 972867685371658276) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 864776896402423836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1035940071326974010) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 138000118366250) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 125353654517818) (lf 936859785516154954) (lf 80999653353768227677749252)) (node (lf 1581229) (lf 7114014760) (lf 1581229) (lf 1581229)) (node (lf 14295916691) (lf 9150503904843137646664) (lf 14295916691) (lf 14295916691)) (node (lf 210014640652350) (lf 675614717875765256) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1286277) (lf 918820090991050776) (lf 1286277) (lf 1286277)) (node (lf 1564735) (lf 1035922479140782124) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 136353804124246) (lf 52233044189211) (lf 52233044189211)) (node (lf 3309863) (lf 882780300735184904) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 14362001432) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 7896071254737473241142) (lf 112713432342661) (lf 112713432342661)) (node (lf 135255904018658) (lf 1130488178931875862) (lf 135255904018658) (lf 135255904018658)) (node (lf 3211615) (lf 7969876227838769135638) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630814725) (lf 9328607272) (lf 936849888703545382) (lf 4630814725)) (node (lf 58827026571307) (lf 954848888949997596) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724033677) (lf 126450683035706) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 1130514569895690302) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 1035937874786959432) (lf 8781532989073698357310) (lf 647215)) (node (lf 1499191) (lf 1117002666804314152) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 8486529204579442917448) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 7674566185375712411656) (lf 3514795) (lf 3514795))) (node (node (lf 118209782210711) (lf 963864884028997656) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935485086) (lf 109962706092076) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832804045) (lf 136354877866086) (lf 14832804045) (lf 14832804045)) (node (lf 3522871) (lf 6124994649384040972300) (lf 3522871) (lf 3522871))) (node (node (lf 8191210140627843104918) (lf 864776894657396764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821732469624815622) (lf 112162400469046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030211084363) (lf 1130494776270176282) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359083) (lf 765696606027989018) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 94567328596012) (lf 8191327237512327004198) (lf 1237127)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 9150485886046581620800) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 1130517869235929162) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842271574581133446) (lf 14362435670) (lf 999917870841004102) (lf 7600842271574581133446)) (node (lf 100617327796375) (lf 1117010363385823272) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 112157300310092) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 7674593206973476683784) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 116553870163992) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559265) (lf 954857686116761644) (lf 17248559265) (lf 17248559265)) (node (lf 6778806307) (lf 1130480481410842632) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 855760901994168332) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 7895981168451274506268) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 1026920777310224438) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 1130511269347491872) (lf 7315693613) (lf 7315693613)) (node (lf 3449251) (lf 855785095008075808) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 9328607239) (lf 999887085186564128) (lf 286731)) (node (lf 15369281699) (lf 918820090991296540) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 1116998268757737530) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958125) (lf 1130507971215212582) (lf 1958125) (lf 1958125))) (node (node (lf 221195) (lf 1035927978913873974) (lf 1071961177267748926) (lf 221195)) (node (lf 1433767) (lf 12214255656) (lf 1433767) (lf 1433767)) (node (lf 14027432137) (lf 125357211287616) (lf 14027432137) (lf 14027432137)) (node (lf 2105595) (lf 5682272789415183171592) (lf 2105595) (lf 2105595))) (node (node (lf 3422773267) (lf 16643981323) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 100067101294636) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691760790363645214744) (lf 8486529211176512684116) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3490077) (lf 855758700689211400) (lf 3490077) (lf 3490077))) (node (node (lf 88521223397517) (lf 109958276907032) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 918834384642457654) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062975421309026468) (lf 1130491476795719692) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391829) (lf 8191102048734865047574) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 918820095219302428) (lf 972867686445547556) (lf 1335435)) (node (lf 1035923583015338118) (lf 864776897476165660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688525) (lf 116554273030202) (lf 51132458688525) (lf 51132458688525)) (node (lf 13651122103079349665842) (lf 1130525563669954602) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112710479126669) (lf 9060565050) (lf 972891881070067792) (lf 112710479126669)) (node (lf 1466419) (lf 954868679756480552) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 954873079279550536) (lf 1744981) (lf 1744981)) (node (lf 17249018049) (lf 7010456377123196321800) (lf 17249018049) (lf 17249018049))) (node (node (lf 116558702723204) (lf 10469212184) (lf 116558702723204) (lf 116558702723204)) (node (lf 35738356211759) (lf 7527136367765052981292) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 15301640282) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 999873890375745544) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 126450683035672) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 8486367065097252634678) (lf 125908377247941) (lf 125908377247941)) (node (lf 135255904018598) (lf 1130496975025029142) (lf 135255904018598) (lf 135255904018598)) (node (lf 3514795) (lf 8191327228716233981974) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 117656804573224) (lf 1071957877524906022) (lf 13221568645)) (node (lf 58827831861283) (lf 954848890023739420) (lf 58827831861283) (lf 58827831861283)) (node (lf 8117504253868195217548) (lf 15435874362) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991351) (lf 138001460822078) (lf 991351) (lf 991351))) (node (node (lf 1302673) (lf 1026932874555457612) (lf 936853183077679166) (lf 1302673)) (node (lf 11437260579116744491030) (lf 1026932871938015272) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990910679573217476) (lf 1117002666804592712) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3211529) (lf 738665110377365512) (lf 3211529) (lf 3211529))) (node (node (lf 963870386419851398) (lf 1035922479140667416) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1441187619047702560) (lf 9150485875051465343020) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 1117018059967381604) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 6272631652368769122316) (lf 3473723) (lf 3473723))) (node (node (lf 10625473221738958618640) (lf 963856087935942684) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535120453701) (lf 954863182601158710) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 1130511268944838682) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211631) (lf 8191210137324945391642) (lf 3211631) (lf 3211631)))) (node (node (node (lf 22541666230281) (lf 11543830572) (lf 855785095679164458) (lf 22541666230281)) (node (lf 11068532865973856059404) (lf 94561892663336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027448523) (lf 8486421113790339317824) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 1130522267685158992) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 737291) (lf 130849266532422) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 136347495645224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917878962176150) (lf 136353133035596) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326223) (lf 828755799051681800) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 125351036928024) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 9150548925446248644652) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130493675550572552) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 828747003898052630) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 126456051843126) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941677) (lf 1130525562998865952) (lf 1941677) (lf 1941677)) (node (lf 3187075) (lf 972878685319921696) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 9328607256) (lf 8191102056431446442020) (lf 548899)) (node (lf 15369281669) (lf 10469457948) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 13422362682) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941713) (lf 1130517866820010022) (lf 1941713) (lf 1941713))) (node (node (lf 1269899) (lf 112159514787898) (lf 972885284000301124) (lf 1269899)) (node (lf 12819226795) (lf 1116992771199516712) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 8486529200181396406336) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105565) (lf 828744803935240200) (lf 2105565) (lf 2105565))) (node (node (lf 1466515) (lf 126453166194790) (lf 1466515) (lf 1466515)) (node (lf 11584825526706189451290) (lf 864785690750566444) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136903762026697) (lf 1117009263874359380) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244321) (lf 8191210127429340741640) (lf 3244321) (lf 3244321))) (node (node (lf 14832378013) (lf 13690830872) (lf 14832378013) (lf 14832378013)) (node (lf 112713432342723) (lf 12214288438) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 138001058463756) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 972878684648833046) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 765703200816054310) (lf 1597603)) (node (lf 22542605918217) (lf 900805694495195164) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 116555346772026) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 16845832262) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 954868683447631936) (lf 999917876880851032) (lf 6346382602072256233604)) (node (lf 1466531) (lf 1035933474257109032) (lf 1466531) (lf 1466531)) (node (lf 12544308438262711230546) (lf 963880278534307912) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3195139) (lf 8191047997842755108872) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 327704) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 105564659515436) (lf 4228341807) (lf 4228341807)) (node (lf 12765561280206010400794) (lf 1035953265466703962) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3391789) (lf 7969930263337716285448) (lf 3391789) (lf 3391789))) (node (node (lf 12819112095) (lf 15435874328) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 7896107283534492270646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498665) (lf 137998776188950) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457381) (lf 7453205266386399789082) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1351813) (lf 327691) (lf 909818389160575014) (lf 1351813)) (node (lf 90068884532267569981440010) (lf 10469720092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898083468) (lf 125351439925306) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974951) (lf 1130517868833275972) (lf 974951) (lf 974951))) (node (node (lf 1433739) (lf 963886877550231636) (lf 972885277557702724) (lf 1433739)) (node (lf 11437512784544503480342) (lf 116554273030184) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232775720983) (lf 8486457149184428113996) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 738665112659066888) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 864791188308672536) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223011872) (lf 8412634126500250615852) (lf 175926223011872) (lf 175926223011872)) (node (lf 122609909481630) (lf 137999045009434) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277119) (lf 828755799320117260) (lf 3277119) (lf 3277119))) (node (node (lf 88521290514576) (lf 1035913683047612444) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852103) (lf 9150539923744552026166) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164705535279146) (lf 1130525562596212762) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391859) (lf 6272631663363885400096) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328989228) (lf 999900283755282474) (lf 79791760533807327459983364)) (node (lf 15906218155) (lf 94564040146984) (lf 15906218155) (lf 15906218155)) (node (lf 16040714443) (lf 116561118134336) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988130267224) (lf 1130525566756962392) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 9731940489) (lf 126453166162010) (lf 999917871512141912) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 16643981352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1035940071595622476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277079) (lf 8191120055436793167880) (lf 3277079) (lf 3277079))) (node (node (lf 85772310036618) (lf 918839882200645656) (lf 85772310036618) (lf 85772310036618)) (node (lf 6644392003) (lf 94565114265644) (lf 6644392003) (lf 6644392003)) (node (lf 1876069) (lf 1130507969201946632) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7010483406417541988374) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 7084369465202851627036) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013061) (lf 1026920777712959542) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 1130496975964553252) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 7969849211738563002400) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 1105944) (lf 101166076461092) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1116978477548388380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 1117002666804314170) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 1130534359494672422) (lf 958547) (lf 958547))) (node (node (lf 24740957921293) (lf 1105978) (lf 118759604551750) (lf 24740957921293)) (node (lf 16040583343) (lf 6040272936) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 112163608428616) (lf 6107619411) (lf 6107619411)) (node (lf 7986864191) (lf 7453160220494521352200) (lf 7986864191) (lf 7986864191))) (node (node (lf 14161207443) (lf 774704900767711256) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 963864884029112364) (lf 4094124061) (lf 4094124061)) (node (lf 1117012018962530504) (lf 1117010363385856086) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162407) (lf 7453367386077380771848) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 1026937269984591896) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 1116992771199549494) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1130514566540247052) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 855766397270605846) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 94567328481320) (lf 855785095410728998) (lf 2483101701)) (node (lf 1333122667058085924) (lf 8412634117704157593628) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 130305886871749) (lf 117654858416186) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 16845832296) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 105562176831552) (lf 130854232637544) (lf 7527046286980775231620)) (node (lf 1515699) (lf 963880277192015912) (lf 1515699) (lf 1515699)) (node (lf 14564368595) (lf 125357748158536) (lf 14564368595) (lf 14564368595)) (node (lf 3318163) (lf 828750301493461000) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 864785690750451736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691372703) (lf 9150449846254446313516) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869853) (lf 126459138850916) (lf 6241869853) (lf 6241869853)) (node (lf 3359031) (lf 972852293282758664) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 125351439925272) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 900819988146356278) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 137998776467478) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408231) (lf 828755800259641370) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 9329000488) (lf 91266445000742) (lf 188423)) (node (lf 94569476931722) (lf 1116978477548650524) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 7822320312737077985344) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 138002668585030) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695879) (lf 1117009265149542484) (lf 972885278631592004) (lf 1695879)) (node (lf 101717107859607) (lf 116555346772008) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 9150548943038434689100) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 7010510420318724866056) (lf 3260685) (lf 3260685))) (node (node (lf 32437673631771) (lf 1026920777309929496) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575585) (lf 7896161321232462676012) (lf 12953575585) (lf 12953575585)) (node (lf 122609909481630) (lf 16845283398) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440961) (lf 936849886958714892) (lf 3440961) (lf 3440961))) (node (node (lf 105563922071696) (lf 7084324429206577840156) (lf 105563922071696) (lf 105563922071696)) (node (lf 48933166964745) (lf 8486466144289054965814) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 1130494776672829472) (lf 7315742821) (lf 7315742821)) (node (lf 3252619) (lf 738678306798600224) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110510650499205) (lf 918834388870463542) (lf 1071950177185087530) (lf 110510650499205)) (node (lf 1433647) (lf 1116987273641295912) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 9150539929242110165056) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754200477880) (lf 5534653800828964536328) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10805715081) (lf 15301927012) (lf 10805715081) (lf 10805715081)) (node (lf 16711688377) (lf 126450951569448) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603545) (lf 14227816532) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490073) (lf 101164197134344) (lf 3490073) (lf 3490073))) (node (node (lf 51129505521691) (lf 12885426200) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161633475) (lf 136350985551916) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1130517864806744072) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260747) (lf 6272631657866327261206) (lf 3260747) (lf 3260747))) (node (node (lf 8338730055520019054755) (lf 7896026204447548293148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118761216090308) (lf 918839882200645690) (lf 118761216090308) (lf 118761216090308)) (node (lf 7449960495) (lf 137999715713060) (lf 7449960495) (lf 7449960495)) (node (lf 3539325) (lf 882793494874718240) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 8191327234213792120864) (lf 286725)) (node (lf 10773096719422698307588) (lf 9150404801462079504412) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 972891882211803272) (lf 1026926274868150330) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040911023) (lf 1130534359360454692) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960827576452) (lf 12214951990) (lf 972881985465417790) (lf 109960827576452)) (node (lf 7449468967) (lf 954863182198259752) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 1026926274868363328) (lf 114912858317001) (lf 114912858317001)) (node (lf 892989) (lf 7453115184498247565320) (lf 892989) (lf 892989))) (node (node (lf 1712273) (lf 1106026) (lf 1712273) (lf 1712273)) (node (lf 34638576115755) (lf 7379517379178834346028) (lf 34638576115755) (lf 34638576115755)) (node (lf 48933972287513) (lf 126458065109076) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277083) (lf 101164197412872) (lf 3277083) (lf 3277083))) (node (node (lf 10478164998020038606860) (lf 918844280247222296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412161093) (lf 1116987273641803820) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757741859012) (lf 1130485979237498892) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342673) (lf 7010510428015306260502) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 85771235426332) (lf 7969930278730879074340) (lf 1335431)) (node (lf 127005875298467) (lf 105563585773596) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 112157300195386) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 1130514568553513002) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 126452897726522) (lf 972888582535184458) (lf 81000833945388945089052676)) (node (lf 1417361) (lf 136347495383080) (lf 1417361) (lf 1417361)) (node (lf 14430134467) (lf 116561655005256) (lf 14430134467) (lf 14430134467)) (node (lf 210014640521278) (lf 8781325793804024987656) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14295474309) (lf 954848888546885656) (lf 14295474309) (lf 14295474309)) (node (lf 35738356244535) (lf 94565114003500) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398278171) (lf 8486529212276024311894) (lf 51133398278171) (lf 51133398278171)) (node (lf 3457321) (lf 8781532959386884407304) (lf 3457321) (lf 3457321))) (node (node (lf 4228112411) (lf 1026938369496236056) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 864791190053584950) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 1130491477466808342) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244383) (lf 999881586957139990) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9463472261) (lf 105562444922920) (lf 972878685722574886) (lf 9463472261)) (node (lf 58827831877675) (lf 116558702215196) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301325) (lf 7114276922) (lf 121510062301325) (lf 121510062301325)) (node (lf 958565) (lf 1130517868430622782) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 112159514902604) (lf 972881979022819390) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 954875276826345512) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832836821) (lf 1026930673317609544) (lf 14832836821) (lf 14832836821)) (node (lf 3547567) (lf 8191075019440519381000) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 94564040146968) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864796144030826654) (lf 8412616112101741101100) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 16643981418) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 6272586616372495335436) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 900805692213231644) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 8412634131997808754742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030211084331) (lf 1130496975293464602) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391851) (lf 882806692369694746) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 900814492534374444) (lf 972868785957175334) (lf 1368199)) (node (lf 59926403964941) (lf 1026906484061798428) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989319) (lf 918839883140268096) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 1130525565817438282) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 1035945571099918422) (lf 118754235842630) (lf 1187857)) (node (lf 105015642742935) (lf 737320) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 125358016593996) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 8191102041038283653128) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 117653516009496) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231119008) (lf 9150539918246993887276) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181492323) (lf 1130485978969063432) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 936825695286984716) (lf 3178821) (lf 3178821))) (node (node (lf 3422904355) (lf 774704903854850076) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745221) (lf 1035927976699183158) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315497005) (lf 137999447277600) (lf 7315497005) (lf 7315497005)) (node (lf 3473785) (lf 882806692772347936) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 9060024344) (lf 1071944679627227168) (lf 548875)) (node (lf 11611185285) (lf 954848888547131420) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 954873077803057210) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248936145) (lf 1130511269750145062) (lf 17248936145) (lf 17248936145))) (node (node (lf 352267) (lf 1035927979182309430) (lf 107764488126532) (lf 352267)) (node (lf 1564847) (lf 1026920777309929512) (lf 1564847) (lf 1564847)) (node (lf 114912724066449) (lf 126456722931776) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056429) (lf 6051207670890045292552) (lf 2056429) (lf 2056429))) (node (node (lf 5570256915) (lf 16644137080) (lf 5570256915) (lf 5570256915)) (node (lf 11584834534455804051498) (lf 8412535047308448284716) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 119311441764553) (lf 1026937270387376212) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522845) (lf 7453340364479616499720) (lf 3522845) (lf 3522845))) (node (node (lf 10537361549) (lf 1117002666804314136) (lf 10537361549) (lf 10537361549)) (node (lf 55531042021381) (lf 954863182198292534) (lf 55531042021381) (lf 55531042021381)) (node (lf 129757741613220) (lf 1130493675819008012) (lf 129757741613220) (lf 129757741613220)) (node (lf 3424597) (lf 747680008495218710) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 85771235835932) (lf 999889284209819684) (lf 1597579)) (node (lf 1035927981061849222) (lf 9150449837458353291292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 14227767354) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056439) (lf 138000118644778) (lf 2056439) (lf 2056439))) (node (node (lf 112710479093893) (lf 7114014731) (lf 999913478834339920) (lf 112710479093893)) (node (lf 3959873587) (lf 105559156588584) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 9150539933640156676168) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105537) (lf 693629114103578632) (lf 2105537) (lf 2105537))) (node (node (lf 1237015) (lf 1116978477548142616) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 7822284272944942678060) (lf 4362592311) (lf 4362592311)) (node (lf 50033349713947) (lf 15435874394) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 74773770584072) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 7114276888) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 864791191127326774) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 138001058545686) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 972859989864153110) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155205) (lf 117657073008680) (lf 7231979452087373643814) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 9150539909450900865052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 868410) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 1130534361105285182) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 1035940073810214988) (lf 8191327250706466537534) (lf 1433745)) (node (lf 11437512784544503578662) (lf 1035940071326973992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 954875277229064268) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 7453223270889304653832) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551422750854) (lf 94565113888792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223028284) (lf 7822338316140471222316) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376087639) (lf 137997837049864) (lf 6376087639) (lf 6376087639)) (node (lf 3506491) (lf 738667311682322444) (lf 3506491) (lf 3506491))) (node (node (lf 10625612834976808763408) (lf 85767947091996) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166964805) (lf 116560447045686) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 137999044624410) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 8191327230915257237530) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 11543085067) (lf 909828291207708714) (lf 40133852274697)) (node (lf 11068532865973856010252) (lf 864785690750451752) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14966989007) (lf 918839884214009920) (lf 14966989007) (lf 14966989007)) (node (lf 13872496543863466164312) (lf 1130525566220091472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731785) (lf 1138778) (lf 8191327257303536304202) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 15301640232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 8486529206778466173004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 7010528434717234380808) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 7114014744) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 11543461932) (lf 5570601027) (lf 5570601027)) (node (lf 15504007363) (lf 1130494775062216712) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7010456384819777716246) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 774704904928591900) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 12214681654) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 137999447556128) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 999900283084193824) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922904) (lf 8781397866791225835556) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1026906483658801180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 1026930672914726970) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2105553) (lf 1130525563401519142) (lf 2105553) (lf 2105553))) (node (node (lf 1400971) (lf 116557561364538) (lf 999906881764573252) (lf 1400971)) (node (lf 16040452267) (lf 105557411708968) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1026926275271098432) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 7010438362724686807048) (lf 1941725) (lf 1941725))) (node (node (lf 1728659) (lf 1117019160485757030) (lf 1728659) (lf 1728659)) (node (lf 11584834533905444192282) (lf 900814488306401324) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117012018962530504) (lf 14362034262) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277089) (lf 855758702970912776) (lf 3277089) (lf 3277089))) (node (node (lf 14832345229) (lf 1035940071326973976) (lf 14832345229) (lf 14832345229)) (node (lf 117111478853827) (lf 1026920777309962294) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 1130507969470382092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 999900282413105174) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 1026906486276390940) (lf 7453250308979743342630) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 7822338307344378200092) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301387) (lf 117653784674362) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056419) (lf 138002266783818) (lf 2056419) (lf 2056419))) (node (node (lf 7526974222789667537028) (lf 12886007872) (lf 118759604682840) (lf 7526974222789667537028)) (node (lf 1466515) (lf 105560230330408) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486623812) (lf 13422510152) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227907) (lf 6051252706886319079432) (lf 3227907) (lf 3227907))) (node (node (lf 47832446984211) (lf 125351036780568) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228309039) (lf 8412580083304722071596) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 125351439925338) (lf 1810525) (lf 1810525)) (node (lf 3440941) (lf 8191291192222633558024) (lf 3440941) (lf 3440941))) (node (node (lf 14966595743) (lf 868376) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 109963377180726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 1130514567211335702) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506533) (lf 6272631660065350516762) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1613957) (lf 1138728) (lf 936839987327451174) (lf 1613957)) (node (lf 96218878664867) (lf 1026906483659063324) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 1117018059967332410) (lf 1695823) (lf 1695823)) (node (lf 974935) (lf 1130525565414785092) (lf 974935) (lf 974935))) (node (node (lf 1695883) (lf 14228185172) (lf 107759119417412) (lf 1695883)) (node (lf 105015777091751) (lf 14227767336) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 954875278302806092) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 8781388844198808289288) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 900819985864507416) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575609) (lf 8486421102795223040044) (lf 12953575609) (lf 12953575609)) (node (lf 14967029918) (lf 137999716098084) (lf 14967029918) (lf 14967029918)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 105563922088092) (lf 1116978477548240924) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729796874311) (lf 963870381855916086) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355929156955920744490) (lf 137999044902938) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424627) (lf 828752502127362080) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760605864921497911300) (lf 1116987274916986924) (lf 101166479114282) (lf 79791760605864921497911300)) (node (lf 11611185293) (lf 11543085096) (lf 11611185293) (lf 11611185293)) (node (lf 16040845519) (lf 8412670166292385923136) (lf 16040845519) (lf 16040845519)) (node (lf 136905775325369) (lf 138003608305758) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715085) (lf 7114276871) (lf 1071975465952804952) (lf 10805715085)) (node (lf 12953526455) (lf 1035953265466703912) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 1117004865827848268) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 8781415865796572561416) (lf 3293463) (lf 3293463))) (node (node (lf 86871821664394) (lf 954868679756480536) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 125355869110316) (lf 13624713411) (lf 13624713411)) (node (lf 59930430972003) (lf 1130511267736879112) (lf 59930430972003) (lf 59930430972003)) (node (lf 3162443) (lf 8191075027137100775446) (lf 3162443) (lf 3162443))) (node (node (lf 15235080355) (lf 7379517370382741323804) (lf 15235080355) (lf 15235080355)) (node (lf 114912455598217) (lf 9150611981338590085174) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960551) (lf 138001058660388) (lf 7449960551) (lf 7449960551)) (node (lf 3441021) (lf 882793492593016864) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 196619) (lf 7969849213937586257956) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 7379562406379015110684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263389532298) (lf 112156226453562) (lf 113263389532298) (lf 113263389532298)) (node (lf 958515) (lf 138001058709546) (lf 958515) (lf 958515))) (node (node (lf 42333143965709) (lf 1138746) (lf 122058139484230) (lf 42333143965709)) (node (lf 1433773) (lf 475176) (lf 1433773) (lf 1433773)) (node (lf 102157552558725185994768402) (lf 8412634141893413404744) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986733119) (lf 7674521149379438624776) (lf 7986733119) (lf 7986733119))) (node (node (lf 1286291) (lf 85765799510040) (lf 1286291) (lf 1286291)) (node (lf 4362575917) (lf 94564040261676) (lf 4362575917) (lf 4362575917)) (node (lf 136354006221000) (lf 125358687682646) (lf 136354006221000) (lf 136354006221000)) (node (lf 3211559) (lf 7674728314962298044424) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 1035944469373550616) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 7379562420672666271798) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 1130517865075179532) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 7969849206241004863510) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 100064618266664) (lf 882806693175001126) (lf 4630585349)) (node (lf 10920940888539839889416) (lf 8486421093999130017820) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 112713566560397) (lf 1117010363385823290) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 138004682702958) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 105562445267008) (lf 7674728344649111994430) (lf 385041)) (node (lf 1466533) (lf 13422362664) (lf 1466533) (lf 1466533)) (node (lf 121510330785989) (lf 126457259802696) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326211) (lf 7010483398720960593928) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279848181766) (lf 900814488306286616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864796144030826654) (lf 7527172396562072010796) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 15301689444) (lf 6241820749) (lf 6241820749)) (node (lf 3408183) (lf 999873891047030792) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 774704900767809564) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 9150485880549023481910) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738601) (lf 1130534358420930582) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424615) (lf 7010528444612839030810) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 136348770959400) (lf 8781559997477323096102) (lf 319495)) (node (lf 95668988559498) (lf 125354795368476) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449747535) (lf 109964048269376) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 138003608223814) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 117656804606038) (lf 1071967769371164742) (lf 1433759)) (node (lf 135802102669479) (lf 117653784674344) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 13690945612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 7231871349203642138632) (lf 3293453) (lf 3293453))) (node (node (lf 32437539397651) (lf 1035927976698888216) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197744801) (lf 954857685043019820) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 138002668888144) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 972878683977744396) (lf 3473729) (lf 3473729))) (node (node (lf 1335331) (lf 7379472334386467536924) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 963870382929657910) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 1130496975696117792) (lf 7315742797) (lf 7315742797)) (node (lf 3375481) (lf 828753601639006240) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79174032212100) (lf 963870384875814966) (lf 909820590197129258) (lf 79174032212100)) (node (lf 3154468903) (lf 100059450884136) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 963875879414054976) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153058410315055288) (lf 5682227753418909384712) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187977) (lf 15301959780) (lf 1187977) (lf 1187977)) (node (lf 136352328261814) (lf 1117019159478976552) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 1026937269984641108) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522841) (lf 909828288926007304) (lf 3522841) (lf 3522841))) (node (node (lf 51129237069837) (lf 1026926274868150296) (lf 51129237069837) (lf 51129237069837)) (node (lf 15235375299) (lf 8486529189186280128556) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 1130522262853320712) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293515) (lf 7969732112650693017622) (lf 3293515) (lf 3293515))) (node (node (lf 1351717) (lf 819740900128636956) (lf 1351717) (lf 1351717)) (node (lf 972891882211803272) (lf 954868679756480570) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449927759) (lf 1130514568150859812) (lf 7449927759) (lf 7449927759)) (node (lf 3359103) (lf 936836688792567840) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p38094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c02380b48d6700ec35e8077043e1b2c00a86b30ed60f0a8e6c46d23991c7623284691cb51b063ba80c70d821bb235ec71d0e4a1acc35e86cb0ee6482a35cc6b924731b9c0635237818e1b8c37386b30d721b2c3b7920ba41601da91ac0c707861b9c919c7dd0edd48c639287ab0ee548be02f80611c2148b60ef825ea457079410f51cd81264732914c37109ba0f22913c03104bd48962e683710a5a1062911c6f302754886084810b23c2371a90fc073000a04ea90ec04900fd486e90980c6a4331f74379521789ba36ba90ac06700fd484e37992118fba1b9a907c22d241b18dc31785a4a41700241e15209811a023c6e352078126064c8d752058fda1bba8d9c05d007a03bc0a88073018e46cc365520389ba0502900c7cf0e0d37ee6fd8d6d07a637f271fc1f304bd0a8e15191a91c7d47f62c883c8a3af0d2c0e551bfa3ea1c428d4c357234f0b5c1a042a3a3fa381c8d382a31c3a46a411a9200a35346fc8fe8e071c3a078402f91a701260a8c8eb828f04e638c4047827f240646a41a48345058a0d5c10e87210fba46ac37380e508ae031a8d4d1d7234e09cc718827f011e017c0e18e79235a031c37386b90e4246dc16291a8a407469c8f48df1054603bc900cd85008e44ba8fed1a704ee475a8f1c34b058a0d028ecd1d90e39472e0d2813aa3730a64178418d831a05ca8d3d1a701a6472a8d3cda323ae47a46f880eb051e022c34791fd1c6209ec8d391cb01b2070c0df81bb1cf236fc6ec817b2372054490051b9821601748d691b923ca031c13f8e1d04560b1409d91e30ddd48066c291ef80aa45528d3c28f23de469c1a251ef9b46475c8f48df1006247846ec817b23fa38c4347827b03d6387413f805f006a03ac8dc808b01c2070c0df84231cf236fc73591ad021614b48f751ff8fde1c0a8fecda323ae47a46f880eb23720a3c045826104e2097c7038031006a01048f08dd902f6029436b86b30e02469c1a280e1038606fc2118e791b7e39ac085852d02d50a8e8eb80cd019e0a8c1a251fb83da097a8fcc425087e10e47318e591ce60f348f98e7923ef11cc2ac51f58fda1daa8f9c45b00c206a48f8c0c70dc61acc3c1847ca3df05ac06391ed8e0647ae3f786e4a3d306d4147835d0689475e8eb8e3e82e702540b951b1a36205ec0498da2a35718ec317806500ce0bc48d551e7836a0d641a251e58dc6478e3598711039947860dd9192a3bf04440a351dd8f9e1c8a8edc13b00e61bbc8ecc7ed0d95475e14791d305ee0d148eac0cd0555474e1ab8340a3a30a3c1a451c1812e47028e7c0f31ce5473621c841ea28702648a151cba34e47261478344a38f011c03f47c78fea1f1a8e2c2d9028d470e39280c70d7a1baa8e0c29504b546fe8dc8df1237e37640d28dbf1c7e0b641ac8340a37f46e46f8819b012a46f60c58172a3770fe489551b9833606740cf8dd91b7e46d604a91b4a36f079410e51b5823205da8d9c7ed0dc546c60bc817b1b4646be02780b4a35b119c73151ab81b2036c1a451a98682469e1ab8e3ea34b03340678348a347019c14c91a183d608aa8cfc2fd0cf9467617c867ca337019c14c81eb0459466632686a5220a19ba8cbc04d223d465607e807ea32702540bb51098c9a44221a1c6370c5e169a1a0c34301be0d028c8c3a10e8b151426646c78d8e1d120fac1f503ee190a8b2c54922c9463e10c82ce8d8b145433d4673896a1e4c33986c50fd11d663ac8350a31b02b422a418382c6060a364c7df0d921ffc8c5c64d0d4d45ae8b587468d871f8c361875d069d462633186ab05f219fa8c3c6630d5a0bec33f51858ec20d428c1c6ab0cf546060f78036a2ff1b243ac517d8eb21b243ff917b8cb21a9a8bcc35105a245de3ac873d90021cf28bac0e30ab545ce3228672a2e304d4168516f8a9245b62f586988faf1f5c316478f8fca1e3a37ec6c50df91e8e3d187ad0e9d1e76400879ca2d720043ef51698d861d04168479790021e5a8b3c2a9054203928b2c1d3015a06628b1c13509bd458631b9116a2bf15142f783ad089545762c386970999456e00e80330769456604b81ed22af0a5412c515580c603fc03f4f35a2aa3cd41eb8f2aa2ab453c79c83db1e51454e06680d10ab1454606880e103a9453e1f683d51e5d453603180fd0101000600480050002116c1ea84d7078204f48a5c77122931f3c37a514781ae037401b51458d161ecc3f287f683df07bc0f88642a28711cc21151418cc2154a89fc619052211dc072513d822e12aa89dc6310c7a13ba89cc1b70aa944de3568682a26b197c340513388b21202898c0fd225f018c03f512d81fa018c1fc808083bb044409641d783ba03340eb41d981be0762895c06301fe020a894c47d224f1dac279c7ed0f0513b6279863309d944966bd852d1b01155e0db81d4883702641bb841a8aa7155c0708552a24706dc890c46f0ab1447e031810107ee020220dc43508da106a88ec68b069e1fcc3fa875aa23708541068036a23318e488bc5490d31445640087f0a2271914338857d22231f843d8c7f50f61443e135910d8d161ce43e887f8a21714ec2068534a21319c4883c6a5220b1f7c881c8010ffd440632286510a0619ca87fc63d0c6616ac2d2829b045543f632286530ce5129625184a5006d43ee157832721f30c64187423d843608f2337c6450cdd) (ReplayFast.packedGroup 6 0x8d46d482711b5a079411285910c124a7a98cc0df01a646dc10e922d1b594c4e06f80d3236e08749168ddea3b7016c90f87ab0e4a0874008800723b5003606181b1037a066c06f80d300b64c649898285264200346f68151243e1eac39291b7043a48b4716521f80b61b4c37b921ea64306c407780e9263b4a046c6400da6324c4c14280c30336038406f805b263a1f3c3748723043a088c0068591018e182498fc46b23594c7698c931301864c5498e5211a422088a98ec62f043206c407080df0c6e1a846f8931b8b561822989c0c3037606c40cd80d300b64a0c6f180ef02a201cc36586cf0fda1f74377871526254c6606f81b1046a08e498580c302b638fc0de819b01c2016c70292ff0f9e06c498a8deea62f0cac5c953158e2e1bd40cd80d300b60544989c13b021205d40bc81cc9c0b38141388e2ea6231a84718530f9bbe09c46ed530b81de37ba982c19b01a6016c0a8813b0396042498240c383764c2c16480c3261b08e4726530ba36a06f46dd9301037636c414281b11b4e03bc0ad8e3f0336038406f80d300b64c1c06386e30fda1b5c9408d870076044c0ba8179014e02942128261083e4a246db8dad085217346dc86131b7d4c261a5826105554c1e047808b1b5a09cc6c3530188ce36d2061c1b10376037c069805b05924a0c6f180ef02a201cc36586cd0fda1fbc37186d92602030c13f8e21251209cc12f82611b2e00c4052930582f205d2981c4dd1c854c060dd81b11bc603bc0de8e4b03360384069805b2502044c6cb8175011605e4063846308ba119c9388e44a3af066c06680df0d1e09ec6ed91d705554bfe13f81e5011e1ba439180c7044a16442fc8609235a39e297ec28f25154bee08581a5011e0c2c164816925be486438251eb802e031c8f586b4a5f31eac39851fb812e47ea97bc2910c114bc69788dd884e307b413852f58fda1e0c24152f380ca07042718148a5e30c2c71847758eae1dd2139c09304e6096a91dd23b018d4bbe3f786e5018d47b618580c723da05a2976c45d25d7031c279c48309e61b8a974c2910c314a1e07780e91bba4a1c6c852e7812e4a9a972c17902f6490c6ca4271812e09c412e52e3861605a2970d2670db54b7e085813aa5bb0c2c12752d582064b5296dc0670eb14b660dd91c8a5ab06c48c98025006246d404a863b0c5e47a496a82f4a5af023c12752d5851a0394969822c917b191445e52d38c0a4832968c28d0556033496051bd812a46f2967c31f06a94b3618c92cb86560d3a8dec1b123794afe145825e9c7f0d6471f82f7257d4b260d681ab23160c4440187498fea1d22963c05b01de067c0e5813b258b486438a52c38f9e1cba960c11323254afe4b791b506b218ec317927305dd38fe4b791b506b218ec3178e3f05de0bc40dd8299068938fe4b78359236a025431d862f0d1e49cc940811305ea05dc14680cd1c7e0aac160827aa57b0b046ed52bb80c64ae6024919492df25bc95bc063253525be4b78d688dc31e1c3ab86e092df25bc6eb52b58e624ace3d586dea56300ec01e8d89255f370c956c0f904ee0aaa4b7caf3047625bc6e45243812603e413b9242a5571f8c3ae52a98206076a953c1f30526097a952c731002e1eac35d52a39b764a7e3508dbea53b0a34115528f8ce2498e34587e10fea1fca393c7d10e4d25be1608dc2915b033406c921c86b3313c1ac833317dd19ce322849b0a1214e43394759851a46821acd28f0eb222b445882c124c60d041ac896e917b19343384759a51e0b043ac863b058622f41ab926395e6372c6fc8095022605d48c9812501b2033403f8d75117f08ec72648bd85fe0bf41a088bf117a260c94e8dca8f3f1fd43cf4359a53a372c1ac91a524c637040a8921d1ad14a76089927302ea464c94f818b024a03346f1807f02a235d2947d29d1c651d669478bee8e8f49fc3a388010eb11f8e3f287e2a5431bac063529f9b9646d46d85263a4c649cc6d24809a36a37223ccc7990f5a20223c6c7f50f194a769398dc8a53703fc90e529988463912946c25f1c412ebe1a58baf25194a5e5d78c0aa52b3764949c6a11ba94a4602f91b7043a48b46e34baf86660cac5d7528f863249fc8bfc34f22fe1d1a946c32f17354a2604a9288a51706ec1a4528984ba096c01880df23254a1e0d8818ca50b16c488951b5837246d2940c09525014a0e04a803b1b2e4a06089818f02e949fe15783330621481e07b9206a4fb371c2e68dd0a24b44946b4522188ee1562901c05d1c5a389491081ad240549ee1b88016a4f3119c7085277837e0b641a4527581ea1af2939c11323c146be06680d3235d471603281bf2389495692a8da5033a369a2ffc05f0dd21c8c06385ff044949c620f9257084a49be01d80a6a4db1f74390526ba38e3632934c71524cf1f74367526580ca498e0df82d923bd498607a807ea427017406392130281497e4008746a4bb16542cd8e60a4b704140ed525981c20d2292bc099083e366c21c8e5ca4ab067c0d28dc0a4a705e40b5514d80924532928c63b0c5e06d48f382f10691493e709859b1cb549363f786d8a4973714924c59b1b9d4456316868b222a1f4a923c7ff0d4d4916322918b0fff1a2c88a87fea487014405a52418fde1caa908d2110e4148fe02f922aa47b06740bd80c7014e48ee37187ed0dad482e02980b88d7b)) (q (ReplayFast.packedGroup 6 0x476c0398287000e00f412282218442103e2c88608878b08d411c8e04865b05ec05242459c6209c4703413b80b605440cd92df0dea1f3c39787230dd2023407780e1019a037c0f2827f018e08942c882ab0c120984128824f25fe17e418581c31c9d030e1a581c7001a1a440cc80c3048a023434881c7001a066402d81510336091496f86ef0fda1b2c37a87cf0e460cb411a86f30fba1c140858179027605ac29680df04e64ab47018df503864bec6fc432d82a203bc0cd80e101be016c8ed807304fe0a1c003822104e616443048e30848b0544077800d0336037c12291db04fe09cc6e34245801a037c11a92ae82770544006819b00b604ec3e786f525be04fc26785531b9e13746ea413b838e054407786d102761ba434881c7001a0664077819b01c2037c069805b007e091420f91cd087e02cc7288e5504b6116c711827f018d091601e80df048904ee348800d0332037c02d806900e601d411a813b048b4ab46ff413b81c2037c069841f087e4ab46fd40c38d22071c006819902f20544077812f03360384069805b1b8a023408592df0dde1bd437987ed0f9e1f7436586e90e0a05a40b580c31c26107c8e6843f1c22385470783d9007e01d2061c08d033618ec317852d1c2e070c17a8e0d175e0ca420780c6801b038406f80d3037a06c400680c3065a04ec9438e171bba4cbc9928e092512097c1308031006a05d421181791c26024498a82730f9e364436e80a48277030c0de91b525ce0f141229323027509163178639011e389426e84f511c504ee1e292e7065a030c0d881bd037646d40cd805b048a38846ef80ef02a21c4c06386e702761f7400292228e274b9c317863909ea389426e8335187104ee06181b125ce377c0a880ef065a066c06680df01a6016c37186e70fda1f7436b87110de604ec9828109069605d40bc82ab234209840524245818606c40dd819b01a6016c389824502a237846f1931d050200ec08980c702ea1b8c0bc87ed0dae029413292bc848b1c4c19680c30376066c02d8245000a4a0c09d82812435091638983c5065a030c0dd819b01c2037c06c80d300b609140ba803100660424211813b0dea1f3c3748771018e0a041168e450b2248a4721471381d21c4a122c179078a030c0ad8e3f037a06ec8da819b00b618bc31c82450e2646840638281049613d472191d789ba30e28d0c1b103361b8c3f68711039a4c72389c15b1c7e06c407780f11bd636348e6932b1bd109160bc92e702b638fc0d881bb0336016c346809b01d21c4c130824504ca031c37187ed0e224b448eb88bf85820d9a389c0e9078a0cb406181bb0336016c05286db0db21f743f786f30dca04fc06384dd0d630a0472143c5a5ce0cb406181b1037a06ec0cd80cd01be034c02d8e4b1bda38b40778151011e0a041e280c70dc61b9c3f687dd0dae1c44379930502760d2c084800502ea0aac0bc928104c202946d043c5837a397c22d84691cde184c73c432d818600340d881bd0376066c07080df01b2034c02d82c5065a385c7258ded25ce03bc0a88e2d011e0a048d08e03007a078c38991b300e61b2c3f6876b0d6222fc73384231cbe00d41b483770466005c72b8591026e0f4c1e248bf88c2397a389c32d037a0b140068e172342380c11d8e76865b030c00681b10376066c07080df01a6016c45f92871c1a37740a89279265e4c94704928904be0984018803502ea108c0bc8e1301220cb43f786d9014a09cc6c8432d8dca1c4c063832d03954c96006932f24f2030c0d88ddd02a206ec706928702b638fc0cd805b011e0a0406386e30dce1fb43ee86cb0ede4c9470985cd1c3a386c03a83f10c263852997c03b25023642993c05b007e0fac03a5325801a49e406180e101a6016c2118e1106d20ddc26e83c107a6383a45fc8bf264711ac22e8467235a4c863098e5c917f030c0d881bb00b64c843b587ed0d964c9c01e93231bc603bc0a888bf00e54c8e993803d26421dac3f686cb25ce030c0d8805b264a377c0778151264601ca996c2891c614c96990876f0fba1b9c0ad8e3f0362066c02d808f0502031c07780f11bd64c94995c5cd0c2637c2993d3210ede1f7437382c5036206ec0cd805b23424c9c6fc8ddb011e0a0407780c6a6530384069805b00d237fc2118dfd06d20ddc26e8dfb07814c9e97391a11be94c869909324a3fb038406f80d901a639142118e43006a0da426e91fd04654c9697382c5018606c40dd819b01c2037c06c80d300b608ac018803502ea108c0bc8de91c8a389c0778151011e0a0406386e30fda1c4419781caa6434b9c16280c302b638fc0d881bb0336024499085cd1c42377c14491a11bea46cc991c23b1c5d468606f80d923414c8616280c301be036402d932126464c942c89229234237f2992c0e101be0364119860903d6381a991c09125ce030c0d881bb0336038406f93250c120244973805b0b2248a47218de726463892992ce4f1be238c4991c28123654c8606f80d900b608ac11881eb0b2248a498ccdfd04763982983c3d307854a7e2c8822c818746d40de8dbb260206ec6d8800d1b564b9c6d682810362369c077819b00b6023c06386e30fda1e0c3508dbf1b7a184c6da8db907be120a006c1b1037a06ec8da819b01c2037c02d80c3001a369c6d88dbb01de0a149809307018e1b9c3ee87212632) (q (ReplayFast.packedGroup 6 0x2e5418586f7044608742c881df0c12097c98846f783361c943d586f70282153c5f1472388d2379a369c325001a071471d8361065a49bc5c445ff85920d34391840f850a003406f80d323b64a4439287ab0dd61b4c3508dd9001a066c02d86131ba6375c078845d07e2031c0018076869b003411c8dd7047208d416482850336038406f805b011a0d34985930f03ca0c2c19c87530eaa1f743e787210bfe08942078df0869b08d41648b9506160d341b08ba8869b387c1388df68597030c165930d059601cc6f180c3025e037c1639279007238cc1b0834d1c9e1cbe07080df0c1218dc31785aa869b00346e5808d1c0a066c06f805b050e11ac1a6821f0e4a1eac3758773018e4a1c0748e451b2e14b41398c8b0e13173471042cb81be04bc03982c724f2030c00692511b82479416591b68d770a948e042cb86ae378201cc073025e003406f872f058e00e46e592511b810b1e0db81c31bc500e639780c300e604bc06f8039047239349288dee8073037c09780730e5e49e41a580c301c2034c348863b0c5e1a3c8db82f5007209fc1438e211c9e097c13980351b2e184c2118e4708a23914214852d159100e6702808d0336038406f805b0072391c078845d018e1b9c3ee87210d76087a01cd1dd05960b1c702810b00b61c2410f87250f561dcc9438e450a5a00e2943c0e101a6108c721836909ba119c1e4470981c2037c35dc5910c12393c1a6c5951c9900e66ad808d0336016c35d870902d605e41908039069a005c3ad837306ea4a0e3fa87d50c594776702810b0336016c8ee821d0e4a1eac37b93030281477607080df01a61a44347827f050e3884727825f04e600d46cb86130846391c2288e4508522a128dbc10b018601cc09780df00b61a44347925106820b148db8de90a5a477413f82871bbe37c41398d8d0c2637ac22884291591477602d810b03364c4c39287ab0dee050426e8de6a36f066c07080df01a6108c6f3803509ba097c0a08ddf0dea09fc8ee91b6a4f3392c9288dec8e5f030c097863b0c5e0c9417a872ea4df023414280df01a6016c18581631c5a097c12d827303be09846d0821d01d200ec05292b30e49488e1958a7e8e470b241428722a43f0794185921b84c2093a391c1b70216066c02d8553099e050437a87cf0e464c4c8f2c2391bdd476e6ea81b71b811cbe164832b1729030e039812f001a038406f80d30c7618bc31c8dc51bba49440db82f51c1a385c06186dd0a5a384c2118e1109ea00d426e825f1c120c2c377c32f17211b761979316818701cc6ee81b71c2e037c09792511c1a18ec31782f5001a371407080d30186382412f825b006a108c709852d054a0cb65d383331805030e0398ddd036e385c06f812f24a238340068dc50c5e18e418580c31806153c27a8c00818701cc6ee83611c1501ce061832d00e61b7416291d31c151b76061832d00e600346e2815101de066c02d92df0dde1fb438881ce827709848d7407382760b140e1815101de066c8e98e3b0dba37dc03986cf0fba1c540e746dd801a3724046815101de066c07080d300b609c49728e1f0396479413f8717018e1f3c22e846308ce1b749388e36827700343978dc906ae04ea397c19b02a203bc02d810b25be4b1c377817902f61fb409d86cb00e60d5c397407380b608d401e80728e5f36549218df6865b030c0a880ef001a066c02d832d23b6372c08592df258e1bbc0bc817b0fda1cbc6cb86cb00ea490c01e8df8a3b7066c196921b0186054407780df01a6016c14291db046a08e490f825b2446042c96f92c70de605e40bd87dd0ea60ce41858d93248637d2911c00d1bad487e90d832d054a04ea90dc32d038e04bc00681c5018605440cd80df00b6371470692df24361bcc6c887dd0ea609cc704828111c70c2c19c432d838e04bc00681c50186054406f832d1b8a383490d8d91243e05e41398e090616238c4b0521fa43636440068dc502a2066c06f805b0e260c2c1398e08a43700346e2808d01860544077819b01be034c02d817b03961c4c38b830b0f9e382436e825b04c200ec05248e3854a46ba389c10b011a1c140b4432d838e04bc00681c502a203bc0cd805b0592372c085832d02f21c4c0e5432d8592486a061c34b01860b141a0832d0592238c90dc72f234200ec01e8d97248637e28d0c00d1b96042c0e3812f038a0544077819b00b601d436587ed0dde17e201cc0cd01a600e401d803f1b2e37ec7204e0581be034c0ef81e525191cbe1e5872f1c8e381472083d31c8538160068dcb021602340e3812f038a0544077819b01c2033402d83c5027a1bbc3f686d71c0a1254212844524de365a702c0cd01a605ec6cb804f1bf7111405b48e3801a0b141a082c91b96042c0e3812f038a0544077819b00b605e40e687138e261c52397c3d91c851c1638287138fba1bcc2fcc13d078b133c2a9432d8696030c1628341065e3832061c34b02a203bc006819b00b6030c09d8dc525be1bbc3f686d70d960cb46f9803d00e608ec70d432d801a3714046834b01de033406f924305563644130822180760cb209dc15101de00340cd813b0442370c1388dc704fe476c11c8dd684430544077800d0336038406f805b046a07848ed921f050e1eac6ec8725044104ee02d815103364b7c37a87cf0e461bbc3f686cb01de038406f813b078a) (ReplayFast.packedGroup 6 0x6cc6f45253a412066c3b787710fba1f3c37386f5018e0a046ef8dc7036636b408584dd066e0502928c05b01c2066c01c92e7001a482406f86090b2217e41ef9253036e49447165253a492016c070819b00724b9c006920901be18242c885f907be377c928c281018e1bb43ba924aa493016c070819b00724b9c006920901be18242c885f907be4924925876f0ee21f743e786e70dea031c1408dc71c5a07042a98dad099e0544085813ca497016c1e383c3099e0dc42a98304a493071c02d80d301c2066c01c92e7001a482406f86090b2217e41ef9237064a184c06c854d038a120c71482811c0a08ec7008e3905ba1d6291bc7850f0e1f743ab876f0dda0f0c063836906e20a048fec4231c4d38ce9048dc71ba60a0497545f9807200342fc8dcb235237222fcc0e101be184c3048591033617e47268e71036a06fc0e183d91bde36f48fe8e768bf3038406f86130c121644006803925ce48240cd80d300b60f7c2fc91a1246e378c72381b31b62042c26e83c70ed61db43f687ef0f061c0c23f8425083e38cc72283610a5a494c0eb5237807246a40da8de0a3430b1c72581b51bd917e61ef80e101be18242c8819b00b648dc2a681c30ea6054408591a107861dc43e786f50bf1468600491a0a46f00e491b8e4b235238ea91bc3df01c2037c30986090b22066c02d9249037e48dc8fec10b23f9492607080d31c8e120c3c287dd0ede0f0c1b48371253148de0e38039001a0714915d1a91b5d47f602d815109ba04f48a583c6a3cb0c8c88a441185020c2c009801502de104412a51dd884600d411551b7a4ae396a702c05b246d0c1607080d300b6399c2118e5f06d20ddc18247238e4611ac70251ad836e383e3508e2c9c0b11a40db8e5e80d7066c03580c70dce1f743b791fd058a390c6fbc4dd2425356e01c92e71c42003490480e101a6016c01e81e3002e09441b485cd25312b260a892c68ee7054496f471d8e3a398c2308e6a8ea7392c0e08db08e371b8c06346f7a39a391236fc3f109051b4e9048dc703ca0d3234dc0f10c2637aa01cc72f007117ee1ec8482844314b4103c30b188101ae2338e42807300e40df806b00e701cc14382891c1901ce70e82851c9d01ae2fd8039036606fc039800d0336037c069805b00d638746ec8df11c9e39e48d6808d018e1b8c3f6871b044238c412f825b03be07b41308e07046a00f41034221801a3764046819b00b646b406386e50fde1cac38180e1019a034c18581e5049e09848d8816902da00142968e6b083e108c731842506ee48f472c8da307a647348f98e7280d717ec01c81bf00e600340358e171c9637541108e2d06161a6c2348e5e8d37088471681e5001a3754046819b01c2034c02d80c70dca1b9c3f787dd0e561dbc12a85cd1cce108c72f836906ee166c182d3071cad08860068dd5011a066c07080df01a6016c12f803503be07b42118e031cce08d4232834d0b36397a035c46b0bf600340cd80e101a6016c0358e3f1b8a0884904927d018e108c373924b1b9e0da41bb87dd1b9a1dbc9834221801a066c06f80d300b6097c139827103be36246e1808b046a49241a6406b807206cc0df806b0d42378a035c46b0bf6066c02d808d018e01ac37187ed0dae00e40df86a1011a037c0698e2104b609cc13082211b2d05f63508e2080d711ac2fd819b00b6023406386e70fba1c843b786e50fde1de439587030dc61fb436b8039036606fc07080d302fa107c211842506d20c141bb847b239a1a6c369806b1b3605ec93846d3811a383c6c8803f02f6029a035c08d00b6166c91583c300d60f4c91e8d988d37016c6ee8de71bca17fe2cd9306860b00e40d980d301c206fc235819b00b6023406386e50fde1c0c395877902fa107c21286e30fda1e0c3508e471c860f6423e417d811a11ac0cd82cb0d4238347028d5b1c8a14b42e68c4704a2105c20c8305061a1a6c0be42cb8596378a2fdc039036606fc039800d01be03bc07480f11b82378c6f68df11b1a37ac13991cd1bbe0b2e6f4830b0b9a14b46234039807200346d280731b76034c07080df059636b412f8035084636dc2968dab03da36a411a8ae6869b470c10f42cb807201cc6dd93011b56030c0068da5011a066c07080df00b609fc1a68dbf0c121644165821f0e4a1eac37580c7081f03c43098db8869b00e46d5827f00e636ec98080c3001a36940468d530336037c02d834d1b6e14b42e68c470d361a84182830d1b6249446d380ef018e1b943f787030e561de41288417083205f62f3801306e60dd488a817d02d50d360068da5011a066c07080d300b6107c2118db5084a00cc010836906ee166c6d9803f07a60f0c3b5876f0fda1f743b386e70722031c25680ef01d2369c6c38193025901ce01c81c11b5601cc165c2391b79088e31b862f0b5e3162039c039038236ac06181c31b620a1407080df00b601cc10f85910c1236fc2cd8db48187037c06981df03ca097c6d64073838200e40db8da701de00346d2808d1b56070c6d882850336016c39287ab0dd6031c39087dd0e5a1b7c07080df0c6e18bc0398dad03ca0c2c12a85fb263636fa039c00d0382369404681b71b4e03bc06f80d304b609cc13082211b0d00e631d862f025e01cc061803905960c9416482f5069a103c2ff82c9025e1b4c08582c9050a038406f80d300b6)))) (q (q (ReplayFast.packedGroup 6 0x66c06c805b064a10d406386e50fde1c0c3958713027606cc0db8d99040237ec0b4929f0022042c12782612512481c6d482651b0d37ee01c92e7001a4bc418591ac9b3348246cc816f02164a8a6ccd2f10616383a100c179001a00e49739209246e066c02d85f9086a031c389816301b2037c066819b007200349739209246e17e421a805b018e1c4c09d81b3036e4a7c94382010dce1f743b786e50fde1cac19280e101a61a4434792891caa4a4495992991cda09848d78d991bf61142736c00d00724b9c904824f04a6078c7038e030b9a4ca272ac0d901be00e42fc8325001a4b9c90492370336016c21a80c70e2604ec0d992890d1e026c13d80cd036e4a7c94386390c5e13d4100924b07960f741ec8e6d1caa4af62648518a497003401c92e7241248dc0cd805b0bf210d406386e90f9e1d5437387dd0ede033406f80d9067216441e3854f24954a7e7078e30a51318ec31791dd8eb20b041774713a46e17e401c800d01c2037c06c80d324de108c91e83771b9904ee006803925ce482491b819b00b617e421a80c70dce1f7437986e30fda1c4409d91dd1c621c4c6ef51dd82760804006803925ce482491b819b00b617e421a80c70dca1fbc3958703061605a40098011049e098494483df07b239c21cdc4c90a410c16212841e827704ec0bc8201001a00e49739209246e066c02d85f9086a031c37287ef0e561c0c06680d307360c2c182816f23ba004c0089291049e098405a928907b2367a1cdc1790402003401c92e7241248dc0cd805b0bf210d406386e30fda1e0c06680d31c52377c1ec817b1b26013c05b842508f904ee0bc800d00724b9c90492370336016c2fc8435018e1b943f7872b02c60c148ee839b000e00f46fa8d8f0276093a1cdc03925ce003490485f9086a48dc0cd805b018e1b943f7872b02c61b9c3ee830523ba05840bc86f3073607042a984cf001a00e4973920903364acc9248d8d1bbe4a7c6ed52b39b5a361c6d4929fa35e486e0f1921aa493016c0a8813ca3bb05ec6ef8ddb03c60994127439b8bf248dc006803925ce48240cd805b086a031c1008163060a05840bc86e50fde1cac35a832501c2036406986910d1e18e40e2924902f6044494891dd25320774266839b084600dc22881df235e005c1308371049e389a8eec2010072038406f80d901a61a4431d868f02224a4409682c309924a6416e91dd08954a6607080cd01a6107c05b8d9d0a5a3682948c03925ce17e421a9237001a48240cd80cd01be036402b804f1b264a1c6cc524980724b9c2fc8435064a48dc00692090336038406680df01b2034c6f88ddf1bda4a1c1658de51bf70ddc21143058072037c06c86370c5e07ac94c4201801a00e49739209246e066c02d85f9086a031c37387dd0de61b8c3f68711060a49bc9488e311c4e46b46ef924904021c4e3898e0e84030dc437287ef0ef21ad437187ed0ece1b2c91b800d00724b9c90480cd01a6016c0bc92431bea013c01e8dfb016e388c21283d308260e4c03b81610402005a948c5f9060a49bc006803925ce482491b819b00b610d406386e50fde1cac185929f049e0984948529f8bf200e406f80d903be483a94cc5a504594a462fc830524de0c2c006803925ce482491b819b00b610d406386e90f9e1d5406680df01b218dc317928d8b4a0ce2944c00d00724b9c90492370336016c2fc8435018e1ba43e787550dce1f743b780cd01be03641e18591067308c415582c506960ce2943c05b018e1ba43e787550dce1f743b786e50fde1cac1e9836b07861644116823103be0b141279309067149e600f822ca4e307a40f385e7222949be01c92e7001a494e71f927d1bb149462e684189bf703340698dfa8e27003401c92e71b8e066c02d8712a49300e49738ddf001a371c0cd805b1b2605ec3508e2d0e2707046d6815125be1c4c19381ca886b0a049964305a46e17e4006803925ce48240cd80e101be0364069805b0812107c2118435239a10941828e311c460a2491e80c6860b0da40108033006a48dc2fc800d00724b9c904819b01be036402d8281018e0c1491e86a11cb148f637387dd0ede0da401a805b07a64a7c1e14305801a00e49739209246e066c02d8281018e1b9c3ee876f01be036491e81b7253e0c1291ec00d00724b9c90492370336016c14080c70dc61fb43b38691033248f46f2803f07a60e44256812ca47b0a0491b800d00724b9c904805b249207046ea8e57247a3682924c281246e003401c92e72412016c9248db31b0e369491ec03f24794926006803925ce482491b819b00b60a0406386e70fba1bcc37187ed0d96037c06c81512492373401f83d300e9492696f82c5045548de2fc803925ce00340cd805b08d2119c22d871d1bb238c41518e791ce6473472781b70382368c1858df11b7e05ec60bc1510e2517e601c92e7001a066c07080d300b601a434886370d1e184c2fc846708c2116c7378e291ba639c473281b7038607041ef841f084637ac7238db906ee0c2c0a884010b0e395422a8713182e05e42bc92431c0117e607080df0c2618242c88039001a4b9c904819b01a6016c2fc92491c5e39c414083d9018e48dc373847f0fba10943b7841f07860dc473452498bf2038406f86090b22003401c92e701a6016c1ef924924a2494c1e383c309ba0da41b884231b6e) (q (ReplayFast.packedGroup 6 0x3c405f932100f606dc0da92e70dd9031603580e901e2038405f925700f606dc0da8e432642398c72a80bf00f606dc2968e5e817f01ec0db81b5036601ac07880e900724b9c317863909ea103c05f86ed0ea60c2c6238c37182e173438280c4982f39e426e8dbe8ea718e431784f51c9636c47278e471b2e13748e68c171a3502fe207807b036e06d403580f101d21b7c38280bf01891c1634d86a10def36848e68e6e8d37368c8e68e72818b395473540bf80724b9c03580e901e201ec0db85f9036a1b7c18581b30d36042c20780bf001a482406f83710a5a39e46d085cd018a380c92181d125591b7e7258e471b2e14b437b469b9bf6361c8e68db88bf338b46c98e290a5a4734713440f8c7201ec0db862f036613d40da806b01e200e4973840f059617e43098e471cde0c2c26e8c368bf300e4973806b01e20b2c03d81b50c26391c185807b036601ac070840f0c7206dc31784f501e203a406980691cde367c738852d09ba0f7c7328c11083e10fc20042cb8c2638a203dc06b01de00e403d91a91bc101ee03580ef01d236340788deb239a37a401c92e71bbe01ec6f885cd1bc60b2c185836d188e37942058445184d0b2e03580ef01d236340788deb239a37a401c92e71bbe01ec6f885cd017e003490480d90c7618bc6f182cb061637b40e08da7021603148ee8dda818b016c01e81e3254a095203dc06b01de1a6a035c00d00d6373c035800d00724b9c904819b00b6031403d81b3036a06dc35885f9018e1b943f7870302bf36d47128e4302160c2c0b7407b82be1c1403d806b01c21d4c7318de70e3a117c0bd925680f700e4035815f03861ac40e092e71c4a1c14721830b00f5057e01c92e70dbe057c03586b105460a0c8d48e1e8dbf057c01c806b0bf2031400692e72412066c02d80c70dbe356a736d2e71c3d356e37287ef0e561c0c904819b1ab605b43768e618616390a6adc6ed1c860c2c6ad47139be2393c8d8830b04c205bc008824e8ddb4a7c710415f807201ac2fc800d25ce48240cd805b02be1c4c3c381bf0eae1ac4100c6ed018d031603580c5036a06dc72182010e4539563508e669ac314f418585cd0a5a14bc208825304aa10546b0869d064649c26fdcdbb0a5a36da391ce63060b1a8472f4201801a00e4973920901c201ac06281b50d62066c02d81b70bf2031c37187ed0f06034c3098e611cbe39741f8852d08fe0c1472d40c584020314382c1c1038601ac006803925ce48240cd805b1bce36d4391810b02a21c12358c6b125ce3892391cdb51c4a390c08592e2818b08040e081630ea6031403d8dfb0e4637c26fdc06b01c205ec731845f08ca46da6d9c7dd0d6d01ee0bc806b001a00e4973920900b6184c7308de71b6a389472e83f102f605446ad8d9b0e5a490c3ee931900f510d621a91ac8ea708040e181c10ea5356e0bc8de702f6366c92191af243637f23a9c17900d6003401c92e72412066c6f38db51c4a390c0bd82811b36490c98c91b31bf908061008713807200340e286dfa35201ac71a407b8d9e01ea100c03900d617e497382008bf30b1c98f8e5e858f184c72f845d1cb9080671281bf1c860a0400692090336016c06386e30fda1e0c0af8e5f1c861a84731415f80d604ee3098e610dbe3972035c00d00724b9c904819b00b617e491b806b1bb2371c3898283018d01ae09d85f900724b9c3a9806b0402311c16381c31c42393c0af8c178b9a3912163c75300d608046238e550bf2003431b862f038a0a8c2fb85a5188908063a9806b1caa04ec0cd805b0402356c0e182c7182e36c26adc7531caa48dc2fc800d00724b9c904819b00b607141518d5b018e0a0c736810b1b59356e10087531b6508063a98e55246e17e40b08201038639b46ad47539caa04ec2fc803925ce18bc31c81c7036a06dc8d08e211c9e057c6d884f509ba39142e6852d1a3501ae0358e55027648dc2fc800d00724b9c904819b00b61d4c91280c723c618bc31c84f5038a37ec15152259caa04ec006803925ce48240cd86e50fde1c0c0b5810b245636c23a9c06b1caa04ec91b85f9001a00e497392090336016c0b38753018e39b48f1c1c3235b38841418e4e9cdb00e4973800d03360384069805b038a0a8c1418ddf1b5a38b426e852d2492389c37a84230f9e0da41bb877107820f4c71147538276066c37387dd0de636cc2a681c3058e1d4c1e292489b671b9c3ee86f30dc61fb43888e55007200340cd805b038a46a46f08db302a2072c8f192de9b67395491b803901c2037c06c80d31b7614b46db8423247a0ddc6d94e55827648dc2fc800d00724b9c904819b00b604bc0df87531c42393c14180c70dca1fbc3bc815f244a39120afc00d00724b9c90492370336016c09d85f91c9e388414180c701c2037c06c80d3084648f41bb8e4080d704ec2fc800d00724b9c904805b0c5e18e40b1815f1caa071c0d981b5036e46846d884f51c42393c26e82831a3617340354e558402070c2fc8201054606fc01c92e70c5e18e427a8d5b1bf70a0c6d68e2d09ba17f468d4d5b840206fc01c91a9246e003497392090336016c06386e70fba1bcc6f08daf2492137471d420182f204ec91b85f9001a00e497392090336016c7108e4f1bc60a0c0bd80c71b2e1b9492191af0fde37e413086b50e56356a09dd2370bf2003401c92e72412) (ReplayFast.packedGroup 6 0x390234dc09901c6108c1bb836904fa4c7c0d4808d00b646cc06380e901e21a8434d51b38d421b9c3ee876f263e016c7318e5907a6153c1e051b182ce00348d891b301de03a407886df236f12448f48deaa36701ec98f808d03521ae48d88e4f0506016c06386e70fba1c843b786e30fda1e0c0b3800d092246cc6c7c00d1b1e390c1a283571c6946ce8d98e5c8923026424851b38506003402d8e151c8e07942cd8349058a08928d8c07b02ce1ae40d4808d1c0f1a8470380e901e21a6a703c281263e016c06386e30dce1fb43ee87830ede398c04c931f001a363c739849188da1242207c40f0845363e02d83d90132153c61ec3c1159311f41b4842508411ae60b3807b263e06a4046800d0c5e18e47038e4f0d724b9c7128e2105320d241a285f9058a0b9c1a591e91b5a13d46ef810b09ba2b2490981630bfa30f235cc6b905161ae403d8e071c9e059c00685f91b1e01cc143834506ae382a6c7c09904be00d42108425084611b40f6825b04c24c7c0d4808d00b6031c37187ed0dae449c1398d8e9c9f0a8c72746b99c0e059c03d931f0352023402d8e311c12388414391b30bf21ae48d851b39c0e0a3c71051b18de600341a482c5240636b493b8e1e9c0f381c145807b2621381e0b3807b0bf2381c97393108bf3026400680e701d203c42fc825f004e039423682731b3d381e03d832500e6059c98f81a9011a016c06386e30fda1b5c3508e06a24f00ec0544d8f9b3e36446cd8d8f07b2166c11a8e049c0f0264046800d1c62096c12f8261006a07b42108e07084a47e401e80a91b45059e2968167224e0a3c72251278a5a01ec05f4e6186c238da0b3c07b0a5a003405f8e45068a0d5c71b40bf8d4239aa03dc00d00f602fc04c8475083e108c72f842506d20ddc72b83d302ce39bc148809908ea12420b3c29108b603c4304859108fe449c8d640bf8c260a4403d8e6f017e39847168167034e067472591afa3d237b20b3c6090b2201ec733800d235e392c1a481671cbe468622c805b06e246828d7c6090b221164078808d00b60a0406386e50dce1fbc3ee87030e561dbc2088e5f235b016c8d0c3d90785398600680971ab7096c12f80270deb0a9c07240bf80f6399c73780bf1c9600341a2807b0bf70d5c71d4167858a399c22c80f1011a016c3b787710fba1f3c37386f5018e09fc70b91e905ce37b43b98dfa817f01ec72f83d901a2035c22c80f1017e023402d81a7007238b414080c70dc61b943f687ef0f061cac23f8425081a109c21482531cae3684130920a8073016c953825f1c2e07b414280391c0501ee1488613001a1a4434785fb00f602640b3407b8bf602fc03d852d001a39141a2889f0db3459c1ab91aa8bf702fc03d852d0c5e18e423a8e5b1cc213d48eb8dfa80f7184c00686910d1e01ec04c847502cf107c21180290db101ee03d82810bf501ee29681a9011a059c03d809908ea00a421146d981ca0ddc07c84548bf714b40d4808d00b63994078845d018e1b8c3f687831cb6092622e80f10bf50316267814880f714b40d4808d02ce379471280c500f5059e732845d00d6396a05fc16502c6059c12480bf1ab60a7436c8e4a9ab736ec00686d91c960d241a282c506962b246f691e71c751c1691d80a48923107c2118491081f00a407240bf8c261c1404686910d1e356c04c8475083e108c212837708aa026c05f827d053a1b7c2078e42817f1a3c6ad809908ea107c348842306ee115401480be9ab71c14296824902ce058c0068dfb1c8a0a741a48345058a0d2c5648de923ce38da382c52d0616356c01380230052036c06e825f23f909260b3816504921b64725829d24ee38ea36cc08d061638b404b92a7052e379412f8e171cce077c0f682851c0600f436c86131cdd1b6602d80f108b2031c37287ef0d6a49ec72f424980ca356c1248e43053a00341a2852d1cc2026423a82a901c909260328d5b0a5a059c0b18165011a003402d846723421c1423d8471235a1b7c72280e90076026420f8423084a0da405386db0db21f743f786b70dca005c12480c6a35b11c431b862f053a0d2430482e70b551c1629680651ab61a443478e61013211d420f8423084a0ddc22a809b235a09f414e87050dbd46b6347852d1cc2026423a841f0d22108c1bb845500ca02fe00680be9cc3391414e8e60a343019400691a108e21d4c7138e210132107c14e849101c94686032800d0d221a3c8d0809908ea107c6f284231c420ddc14e80bf08a946867138e45052a398693b8e369ab714b41858d5b1c4a396c6f2c097052e097c01a84750845356e185852d02c60594046800d00b6119c03d80c508f6041423887531c4e17e404c841f01d200ec0728425014e09f491d40c588ce14b4046800d0d221a3c035809908ea107c211842506ee115406280f70e0a039414b8e2880d7016c7138e65012e4a9c14b80f100d501ee03d847b05961d4e23886370c5e025c9538297263501ee233852d011a0034348868f00f6026423a841f0846109401a837708aa026c06287050bf20a5c12f4705811a103e07883d923e5031613e80bf81f2039203dc05b1bd2389c73280ef012e4a9c14b806b84be0f6470981ed050a37fc01cc0c7046a00f4373926700ed0036006806b01d203c401c8d891ba64734309926e80730314620807b036a02fc730803900d6))) (q (ReplayFast.packedGroup 6 0x1b9c3ee876f018a0f0c1ef8e70818b165c738403980722b240628e0d007200342ac807b011a11dc2398e431c9e39142cd83712342482c61ec76d0dd71fbc3bc40c5818a115c22d845f114e398a062c039001a03142ac4417812e0a2c07241e98132107a062c1a70072023402d847708e601cc06386e70fba1dbc0628e111c260dc437540c5811a069c02d80c70dca1fbc3bc872b0dc61fb436b847301c6035c03d80c507b207a472d8e51082e104c2e680091b35031604681a700b6031c37287ef0ef21cac38186e30fda1b2c31784770c6e16bc23980dd00f6031472d8e51187a104a062c08d034e016c06386e70fba1dbc37287ef0e0601ec0068e05061605bc62281090026042c2cd83c1018a36fa702c08d034e016c06386e70fba1dbc0b3840b0b3609c470291a1046a37fa01cc0392366390a912c45d1cbd46ce8d98039114e1c8a37ac28b0de9487e02d92ea8deb025c37a825aa437040c0ea51b3807246cc721520ba4a2104c710842904e6365a8d9c03900f6016c8d98722a3f3385c3508e1ca367069c22b80e301ae023423a8e5b1c220a1406386e30dca1fb43f786d70e061cac3bc8e51082600242088d9b9c4a09cc12d8d9b04c202a2728c28501a2035c0468425084e10a47288d9b04e6014c712921f017130f60d3808d00b6002420880771c4a08d41388dfc8073023402d845b07b200e44538073187a392c0d492ea987b00e4453807308b6023402d81a7187a031a6c8ce0904e636428d6ce1d1b33165c73d4c3d8dc61fb43c183d908b6120a60bc07b040e059a01cc3d908b6023402d80391c9638340d48c1700e64baa60bc45b00f6023402d84751c8a0dc460b91a10b2e393260bc76d0ede1fbc3ee87790dce104c063842904fe01ae6cb82731c4100e61ec845b08f6023402d81a700d601cc23c80c7187a133c01c80dd001a47e201cc08d034e016c06386e50fde1c0c07180d700f6056c6cc8c17007209c412f84dd1b52077c36f8daa987b1b9c3ee876f0dc61fb43c180d707b2116c02d8c3c80d711d40d3845b08f601ec046805b0d221a3c8d680c705020a140358e0904e611446c8842919bd46b623a80dd07b2116c006805b0dca1b9c3f787dd0e061dbc8d983c1235a133c8fc9203a406165c70b84dd1b55480e73b84dd1b7947f606e91f9822205228d9c1a700f60234009837102de0c2c035407b80f600348d98558a3e7031c37186e70fda1f74365876f00ea00241e051e786d20dc42118e64a3c7056c0ce92551bc60b9c1a451dd81f2381a8ebd12323d2391a211c099084546de97a876aa36701ec23b846f23631a343478618a35f00ec1b88429014e1b6c3ee876f0dd5449e2e68b9a9caf11bc72e4e0780ce0a340724da19b1e448c6ef82731b19363e6cf82731c51358671882731b45079e381872b0ef2079a6abc3e508f9229e31b862f114d2b2600684570ab121e6164887883d311dc73141e786160a040d3808d0a5e14a420885cd082a09544588253084a179c00881e303d2079c130869d02d205e419180a3222a35446ab80510179229e148931a8ea711bc23b8e728dd7016c37546f78dee1c9600685588def0dc4973805b08de38a4375c3d9078a0f0236fc05b0b3608d41a6440b851202340d3805b018e1b9c3ee876f1c4e3824712800d00b60dc42cd83c92342133c714824588de15720b3c6e70fba1c847188097254e38741928073001a016c122828b046a078412f821d004e00c416282c9028e36fa0b0c1611cb6389422c87531cb90586230845b1c4e1d4c732406b9c4e1d4c035407b80f6059c0b0840b0bf217ec72545f98dbe02340d3830b0bf11b7e07480f10ded17e63758e791cbe11a4141805b018e1b8c3f686e70fba1dbc39085f900ce1b943f7872b0f06003414684911cde1b7c8d68591045a077c2fb82548dbf026456445f99cf20a0c72f8469001a016c31b862f1c2e16bc0f2859b044a229c1e382c50592133c0a68dba881701ec0b38e7902c2397c234808d1c5a17e42058e4b034e1b7a2fcc1671c5a058414585f88dd7397c1e983d91cae106c73746df9cbe0264006828b007212441ec8e6e82c301ec0b38e790c6e18bc733816101de03a46f68da123d2392c1398e2d0b9a0c2c72f85a51cee1ae62c98c588d37385c73c86370c5e397c2d785ff8b363162139c28b04e505860b38e6702c2392c0b385fb801a0a3c2fd834488170234006805b012e4a9c14a8e1704be0d2414381df03da0b147018235043a1c943d586eb018e06748d7416180f6059c73c8465011a016c0d38289018e1b943f787030e561de40b092e71c5a17341858d6104aa00440b4416180f6059c73c8465011a069c02d8289018e1b943f7872b1c2e058471685cd0616079412a416182ce01ec73c8465011a069c02d8289018e025c37287ef0d6a1b8c3f686d702ce023402d828b04e6096c12f8da104c2077c01d9127014a102c0b0801682cf01ec00681670d7217fc34d8d8f01de03a407886df053246da6c7c07b263e02340d486b902ce17fc34d8e4f0506016c06386e70fba1dbc37187ed0f06003414684911b1e391c8d48e388d3706a4046828d1c0d17fe0b3807b23621a6c2ff80e901e20a3c36f45ff80f6059c8d8869b0132038c211837706d209f498f81a9011a016c06386e70fba1dbc147807b1c9e016c7218e0d0bfe) (q (ReplayFast.packedGroup 6 0xa0c165417f8c5e18e42a684f502fd17f605f8039001a0a341a482e702764b9c03d808d00b636e46d68491050636dc165c0c723f21bac372417f811a042c26e8d1b0bfa484a0b3c08d0c5e18e423b847102ba13d47148db91882042c26e8d1b0496484a05fc13b00720a34973807b011a003402d80bf059610d406386e50fde1de40bf8e1f011a016c01c92e7051a04ec05f82cb086a031c033807b001a059c2fcc30b11321a8407281071ce50b2e02d86090c260b2c2c88e4723ce39c414083df246902fe09d803925ce023402d80bf02ba10d406385f91c8e11bc72545f98dca1fbc3bc813b02ba00e4973807b011a1bdc2fc846f08e61d4c8fc8e6482bb11dc2388e6e817f04ec01c828d25ce01ec046800d00b6057421a80c70dca1fbc3bc80bf02ff38847238e4f092247e472240bf811a016c06386e50fde1de4395870301a204ec01c828d00ce01ec0b3830b188e4a1c0b7816d0d421a7c72c80130022043c0868d631ce6106c12780bf064617842e7871308250576046847508e239947238d5f1c520dc4140830b018e311c37285c90b9e1a7c3f787030e561de40b78da302d904ee01c828d00ce01ec046800d1aba04ec0d391e323d2040c6cd80e50126026444c8e431b2e39140ae91ae827704ec7368039001a0a341a28d5d00f6310436c82a511f2091c435413b9aba05fc09d86b08e131c2472246b18e4a397a09dc08d00b600e40bf86b1018e1b8c3f687830276305c7214e1f8dca1fbc3bc803925ce00342ac85f980f6023473c8e2d0bf247e47334c178d42305a463c429118d357601c8d5d2352387c71a4e519b6a1dcc6f34e1f9aba00e4006828d06920b9c162832523d2478c8d492e7011a016c1ec8e510546387c2fd84731cda0a0c06386e70fba1dbc37983c523c947e61b89250a3cb0f040098371028236da736c039235239b270fc3d900f6023402d862f0c72153471b84f50506031c37387dd0ede485c70f4e519aba00e48d484771c76357401c800d051a0d24173847723d20c948f192e700f6023402d8e371ca2031c620824b1a61394623a8d5d00720034146834905ce0c948f491e300b61b9c3ee86f31ca237a46db81510216137409e4e518dce1f743b786e50fde1de41ec8d5d00720034146834905ce0d1406880d700ce01ec046805b06e246841e084130b221374212842924f2361c15280b89c6f18e431784f51b5a137468b4d5d9aba11ec8d846f7a5ce38b423986e70fba1dbc97386f71c4d387e68d85f7078d059e35081669abb00e4973807b011a016c23b84751b3605fc7218d5d1c4a397c72d830b0502311c06385c90b9e1a7c37287ef0e061cac3bc816d02de10446d1c4130a860044087810d23ca093a6cdc1a70352392a0bfc03925ce01ec046805b02fe031c279cc411a62092c19a8e2082ff0f642794039801a00e40bf845711ea229c14782a308d23974248871c91eb115c22d855924491c462e68e1e8817184c71c417f82fe00e4147800d068a01ec47786d8839f1914884417f807247a40bf81cf033a102c2378dea839f00e4147800d068a0d5c47a8e3482ff00e48f48d9b02fe06746f3417f807205fc151828f001a0d141ab8e0b0dea00341478349058a0d141a581ce8deb0034147834506ae47a46f041cf811a016c14380c70dc61fb43c1871100f634c40e785f70dea01c42414d9b80720034147834506ae47a447a819d1bc123d60bf803905460a3c006834506ae23d47054d959a6217dc69748f5801a00e41478349058a0d141ab808d00b60a1c2cd86f5047238f20bfc00d00720a3c1a2835708e205fc71c46f5a422031a0bfc03923d211dc205828f001a0d141ab817f1c69102e0d4819d1bd905fe01c828f001a0d141ab8e0b007211d406b828f001a0d141ab808d02fe09fc37a8e3706e2102c8d046f58b2e0a9412d8e2e88170a3c006834506ae01ec046876d0fde1de420984291c3e09cc6ca417f87b2487a01cc07b001a00e40bf8e47020e102c22b86f4881700e40bf8e47020e01ec006840b1c9611bc37a440b807205fc723810700f600340d4840b0deb184c37a8e428e27150c88a4709812e1c2447c46f59c9e383431b862f0b3616bc47988f51a763114072828b1c420a7c1238b72881700e40bf8e471c1a023402d846d08e2391472180731c9e0dc42cd80c70dce1f743b783c307be39320bfc00d02fe115c2ac840b263e39e423487228817115c453417f82fe00e4392807b0c6e18bc06b80e308de11dc23987531cae385473285af0b3634ec62285cd0656102c6448599854a096a0bfcd9b114e47e40d3808d00b6366c453807302fe031a20bc6a11cde38b4083841682ff01cc01c807b001a18dc31785af0e4605fc2cd88f3188a0c2c35086f51c5905fe37287ef0e561c0c0d3807b011a39e46b18e7302ce041c18581e5188e05b40b7824f188a1a7c389810f021a098419185e10b3244540bf92071b45366e01c8d9b00e6394439151b39cde1a847394e518c6e18bc2d791f9034e023402d80c70dce1f7439080e301ae01ec728859b188a0c2c19986a11c5a48b41124e51834e023402d80c70dca1fbc3bc872b0e0601ec73c8d631ce6059c23680bf061607942088c4702da05bc1278e05882617242e7869f0a86043c08691e49b37069c01c808d00b611d42388e651c2a39741b88285018e) (ReplayFast.packedGroup 6 0x37146e781e50db20892295c457245e031c37387dd0e421b943f7872b0e0648bc23b80d105220aac1308491061638347218e4d03ca165c1124491849e00440f2816f1c2614b470b4335866a0b1420fc06523bd0cd61a5922f08ae03443098065083e238c6e28dd3066a373a20fd22f08ae034430980651c1a391c7218335801a079411285970906360c1e5808480d71ba43e787a908ae389c6e38e2d0a5a154426791fc807311dc453400d80d649cc0358335001a0a641a482d700723722205d1b525b24bf41ab82f0866b01ac01c800d0c7618bc147834506920d5c40482f082ff118472140c5866a36fa036c52b0a464452035c039001a107c062800d0ab201ac00692c100d90316062817f01c6037403592e70816035c00681770062483a205c0391c7e00346e98dd9092249f20bfc039018a17ec07180d71c7e0034205817f1b9e05dc018825f1c4a173472d84911cb917ee07180d7007238fc006846f0ea611cc6e98e6502ee1734018825f1c51102e03580c501c6003420584912365102e01c807b00d601cc06b800d0bf6115c07180d7007238fc6ec8dc51ba249f4048827104e6097c6e18d8903be03a436f40c58816035c035800d0bf6031219ac5cd1b590926718859b1c11031601c8e3f1bb203149738248818b00e46ec828907b203c422b8e3f1b8a166c0628249a4fa11cc94940c58072016c13882731b86362411a86b280db00e494a406b8072003420f861300720034124806b018a184c01c818d00da229c01c800d00ce381c8b38dcf054e4b42036c61308b60f64453872500d90636348868f012a024c04c8d8908a2231c6e8406d807201ec9738067031a003402d8e0722ce0a9c9688e3280d70314309818d00720034317863901ae115c23a847700f6102c0358dd302ba39948da8177012236e427a810909ba30dc19a806c881700e406b86c080d700e423b807b08ea115c06b80c50c260634148800d0c5e18e4035840b1ba2399c0478281236a05dc6db84f50212137461b806d8666484a035c0d7001a17ec048806b25ce0f6401c847700f6115c06880d70c260634148805b1b8e0a0403680c7084a109c21486e31b9a36243f6805301721b2c1528dd725624abc11d807680d700e423b807b08ea115c06b8613031a0a44006806b1c26102c6e88e67050a023c358406b807211dc03d845701ae0a4400686dd236a05dc018825f00d60a04379c2851c1101ae1b8809107b2184c0c6805b00d6031c37387dd0ede480c1e046dd807211dc03d84570c2606346e2828500d61b662cb8dd6818b00e400680c5083f4b046e540c58c2600e400680c504934b046e940c58072003406292c11b9d04ee2069132818b184c0c686d9018a0a04047803900b6116c1ec872500f6031c09d86e30fda1e0c124847f1baa399c2128095083d063601c800d01de03a40788deb1b3e06346e946d9807211dc03d847508ae035c06282810c26003436c86dd0bf6374a36ec039001a04ec2fd8dd08db300e4360c00d0bf6373a358d1b502ee36dc08485fd859237da062c6130072003406292e72582371a2fdc11302ed0cb68fa86ca818b229c2fe82910072035c23a84770bf60cb4205807b050a03122fec0e901e2363a062c09108ae00e402d80c70dce1f743b7813b1ba6057406291b5245236e2196c039001a373c1968e248bf700e40068dc5065a3822205c039001a3744713832da44e05da09dc0391c7e1034036407b835606bc6dd91b51ba901b604883d900b647c2035c05b01221b048d0403980d600e407786f480d701ac006807b007203a4078840b027617ec1468491065a393c72285cd15d601ec01c806b08160cb472780f1001a17ec14680e90276124472285cd00da26ba2fdc06b001a01ec01c80e901e2102c09d832d1b2e393c70691cd1c8a17349868aea882f383472786370c5e16bc721859b1a750cb603d832d00d700e407480f1081603bc6b08da100d6105c9738e0e882f00e40748d9101de03c46d0840b1ac2003403d85fb0e4618dc317859b0b5e23cc20b45fb801a01ec01c80e901e2102c09d86370c5e16bc391859b0bf61a841ef8e768bf7122c65c413b9c8e39cc6c7830b0d42311c73785cd1cca11cc09d440b8c26102a2fcd1ff0ed9102e01c80f101d201ec7238d8f065b0c2c54e803900f601b44b4416782ce3854062860518890c1636e832c8597133c2ae40bf86160b245c94039801a00e405f88f505964c8498f8ac91cbd0b2e47a8457051a119c09d84910c261c7209dc5591cdd02fe01c828d001a04ec05f81a723c647a48eb8d9a817f04ec01c828d25ce019c03d808d02b6003402d8691017e0b2c8f4834506920d2c16282e708164c8415185f90506031c37387dd0de60c14083849101ca024c47c81990b9a20bc6f4817b1b3917e60068e291bbe36b4083815102160394963809302f6364a205c08d00b638940bf8283018e1b9c3ee86f31ca10c1602d8deb0ee636e2165c0bf027600e414692e700ce01ec00682cb2642102c35885f90609102e7238e4f020e124438480e4860b05f471842cb9cae05fc1828e4282ff398c0b3c4711cb902fe09d8039051a01ec00680bf069246a416282e702ce102c15185fd02fe15642fd4167817e00e4006828d06920b9c162813b25ce01ec046805b02ce0a8c2fe817f0bf611bc2398e291cca))))) (q (q (q (ReplayFast.packedGroup 6 0x9c07088a700e618bc31b85af0e3a48bc046819b01be034c348863b00720bd40ae81b702ca01ac121827104e6096c12f819904c2077c040818d1c2236ac6ee8d911be60dc4085817b008203ac00b8301014906361648db51b4e36a46c3859b01d636f411b834c810302040c6925d01032e645f38163140901ae31786370b5e01ac0408e111c12386c18585cd0d71059631786370b5e1a4470e8dbf1cc60b2473d859717322f9c978816304e60664502415d804e038445380cd01be0364069815d06061bb4086825e817f384c735924f017e0bd46db82c917320c2c1958e270b322eb205fc1c11ca902061648223061636b2035c0810616449a01cc02701c2229c06f80d303820c0c0ae80390dd9009e013800d00d635a2013c027001a35d4035c06b012e0a2c01cc16504bd009e03580970516097c013827104e6096c1308039011a069c05f80ff021902fe38e922f001a35ec05f83030613041c183c46f01c9059607f8164860700346c282498d42360201cc06b012e0a2c12f800d0492034401c81651ad100e6035824901a2025c145825f001a00e40b28d748493025c1458d5a8073023401c861300d6025c145825b04c209cc1388243245e058412488a701a2025c145816504bd0c066d986da8493003405f8d7a82cb009c086c01f00fd02fe0068d6f1afa35b46b28285008210a4076807ba47602a2035c6370c5e01ac01c9253034e39147068e211c9e17342d78e43082e166c0b28c58807302fc6e5803900f502fe01c8d9a80d70034035806da56e35d2035c62f00da18dc2d780bf24a618ec03582f5061604347098db71cd6493c1648b98821b02fc03692530c7618bc03582f5066a48240ae855908de04320b3c9f3065e2822086c30b02ce043431786370b5e088c70e85cd175e382c1b08c0a84470b246da8dbf018a17fa0b3c30b02ce311c5c985cd044638720b3c30b0e3a48bc08682231c3a38540b38ddc84470b246da8dbf018a166c111410d8c5e18dc2d78b9b1732173470e8d991cc502fe03692530c7618bc03582f51c42389c7048dad059202067188d590c6e18bc71285af04922e645f38bf906120c0c29785290d3a172c2e2911480db18ec317806b05ea02046e58dd11b8e37146d282c912de173c2e48d550c5e18e401c8dcf09ea375426e8b9117ae1a7c180830700d9020603580810c7618bc17a8335241218e4453803909ea02fc0868e451c1a390c7258db109ba14b45eb8adf0436181468c410d8c7218bc01c84f5114e184c185810d092237ec22b8e131cb6399c16484dd172112461828b93186e0d844b481351b5d115e31c862f09ea1a443478dfb0a5a385c72f82c917362e4420684d7171a39d4228844b008e44b2086c457188237ec086810b1c26396c73386c10bf904362968dfb1c2e0b245ca40bf8c7618bc17a800d1ade359c6ba9125017d020631d862f05ea38847138e091b5a0b246d6862f0c7200e471284f51c5a13742968bd680d702040359253021a03fc12ac0652439063670885931c350576185815d0b9a1a8434d415d8c5e18dc2d78e631cf214b40ae416781e64bbc0f3415d86161a848d68c44821b003431b862f1ade35d46bd8d85061617342d785ff1af101ae453806b02060194006863b0c5e04346b481db06c20bb40b38146821b11dc035810302ba04340ed83611c7505760818e6103b50436035808100ca0cd4904810d0fde1c7c3d292b902b9059e00e919482bb14b4917845700ca00346b78d7903ca1544267814d058a08942cb8d82821b14b423b84570c2601943bc815d021a391c7218371082610a43588d96821b115c23b815d0ef21cac381852d0206184c185841102ce1244623816f02da104c13085e10d3e173c087810d02f2150c19184290d7a354488a415d8ef21cac381852d001a35bc6ba8d4f03ca0c2c2088255092205bc702816c80d7184c1488065066a0034348868f02ba25bc6e88d691ba6370407f80f300d60394049818d08a21034465415d914e184c040833508ee01ac29586c1044237b4079815c8d8339940798de88a57391c0798de282fb00346b580f31af90206904852b02fa00346b88e271c621194704805f00ca0cd404080c70dda448c3608e28810300346b88e3108ca382402f80ff00ca1b9c3ee876f1c4a0dc412483c307920f2c2678081003a05220bece270a5638c42328e0900be00346b880ff00ca0cd49048ddf02fa1b6406380eb0dbb471c6c946d99c621194704805f0dce1f743b786ed0aba3894267837104920f220becddf1c4e38c42328e0900be0cd436c80c701e638a4237817d1c591b6671884651c12017c0068d7101fe1b9c3ee876f02fa38b4712846f06e2092471483c307960f347118087809a021a295c065114e389c3098e2908b2382402f800d1ae20cd490484770a56031c360c0ed1b261ac602392608a57389c71283711b8e38b42968459001a35c490486e50fde1de420984270852388c6c9804d24c10cd619a828104fe383219ac6f31c4101ae917847708ae184c90480c70dc61b9c37487ed0fba1f3c3c187210eaa01ac19a852b058a1ac44b78dcb1ba2374c182840d09011ace2968e3a8d63115c91780c70dca1fbc39587030dc61fb43c1847701a2184c14882ab04c212441858e471c8639342fdc3d7090514ae22b922f018e1b9c3ee87210a56) (q (ReplayFast.packedGroup 6 0x1c081802700ce003408680391af5043601380070206019c086813b0073471c081828d25ce1a3c0b08361007209ec155416182060a34033863b0c5e01ec0afc01f00364a7411682ef25a606cc072415d80ce012c8ca413b8616184c19c800d1af204ec1b8800d1af2184c6be8d8307ae0184185828102060a3497392090c6e1a3c0ae82ab255a09846b6858903c64b7439687dd0ede0f0c2c8860908ee449454e85b51885057600683611ae504ee00686131afa040c348868f1aca11442148895183e44940db84771c0d0436013800725ce00346b88049001a4b9c6b8807b82064852035c1eb042d001e01392e700ce003431b862f0d1e0a34003806b1aea39147108e4f0b9a04ec72185a51c9a08b42c9801f03d6447c6fc85891c8215e46a4406b800e009c14692e700ce003431b862f0d1e01ac6bd8e271cd60c2c09d8e5b0b4a39a41168593003e07ac88f8dff0b12394c2bc8c5280d7001c0358027051a019c31b862f0c7201ec07f810d02ba057c2d2822d003e00b4041830907f6081a0afc30b018203fc9738435051a019c0b085cd188e079c3f787cd0c0616440af4161a39e37c20aec0ff25ce019c31b862f0d1a1a3c31c8e311bbe03cc0758e291b2611bc04980471c4a381c88f808303820fec6d68e2f0b4a161c33d8e2b09e2164c26b8ae31a4e16fc695410d804e4b9c904800700f603fc0d38435051a019c31b862f02ba0c2c08686e50dd21fbc3e7872b0eaa483c0ef92dd04c24a320aec0ff25ce10d414692e71c5e38c423280670c6e18bc71285a500c20dc42c9822d018e007c0ae413b800e46c2086c71d018e018445585cd1cc501ee9738435001a36146b884650b9a0c2c62381e70fde1f346bc8465001a180c2c98d82800f01ac013828d0c2611dc3048591000e39140bf8e470a56390c726806106e20f5c8db83c2800f009c146806b08ee18242c8861325ce48240d380071c4e39943608e5b1cd20a04030845b07ae031c37387dd0ede0f141e34007834e009c146806b08ee18242c8861325ce482418080ff06720434155826102c20a041858305000e01ec6f58de71bde03b41b883d71b1a0f0c956876d1bb61fbc0f1872b25b901ee14082610c260ce407f828d0c12164403380f301d60d349908335008e0dc40f1808325ba0f2c39987750785001e185828104c20ce40d380c70dca1fbc381872b04a64b74008800703c605bc206807b02760cd670082771b3d0c1623b805d00c220346da81c11c0d04ee18582810672069c06386e30dca1fb43f787830e061cac12992dd002204ec0b7416186724b9c0338ddf060a38a2086c613004e0ce49739209051a01ac23b86090b22069c18080670c6e1a3c1a582a523de16240b0830b066a0434358834d1bd603b46c6434d81e603ac6cf433988c2116472e433580c2210c4508863040a37f2086c28101fe069c03380c70dd21f3c3aa88e3058a043494e416181fe184c97380671bbe38a40b083059c5e389407983d700c20dc41e1876b0fda1e0c23f84290db90c060068d7102fa35f46bc8d83050211640308371058f0f5c91a406b804e4b9c9048067001a366c0358d751c8a38846f18e4b01fe118c29682c71c9e10d42e688f71c8647e43bc87ef0dca031c07591c71b2d0b1e7258463001a35d407f92e700ce184c723852b1c8613cc0308371018e1b943f787790826109c720804d00fd01ae013806b001a35ec127c0ff0443019c90e406b804e01ac18180ff051a019c31b862f0b4a057e086822c80d7366c013828d25ce4824309806b01fe093c163833504420aac130815f1c720c040798de08603031c37287ef0e561c0c37187ed0f0638ec29683051c4a17ec717415f851a03fc155826125ce0cd41278d9b0602031c37186e50fda1fbc3c187030e56057c7378e290a5a0c1618592dd002205ba0afcd9b25ce057c7168e771cbe0c2c96e83d704a6004423f840d02dd057e6cd92e70a5a0c1416e815f18820c2c71b4221a5ce184c19a82c7049e0c041104335850238b429684f2858f1184163430181fe019c1808deb01d6471c6cf430181fe019c07980ed24d5093e0308e250616226a110d1ef01fe184c6cd92e7241218dc34780c70dca1fbc39582a50b1208847378e291c0214b418581e318862a74102824e844318dc3478589018e1ba43e787550dce1f743b786e50fde1cac38186e30fda1e0c9738221066a14b41808ae6866b0a3497380671c5a39dc18584110672164472f83d707850c0629683010616078c127820518850c0671784830b8234b2110cdf50442380a111d1c704f5081e2a981c109e1063600f926082cb0034124415d8dce1f743b7808307960f0a05fd11f08a500e60259130804f009c06980df033600e46e58dd11b8a024402f8285017e494c6ec827104e6096c12f84651b863624130801f0082057403d80eb0d42476a0aec00d1ad210ac2148dcd223e374a05fcdc5050a017c6e880910336038406f80d30c2618246eb8dd30b2211640ae827104e6097c6e18d8903be08dc05f415d9ba2184c6e9845901be038430485911bae37140068d690336057407680811b110576142805f001a35a4369823723de370a05fc0ed06990206023915480e7488c540406b801a44941038d708073009c01c800d115a35d201cc62f004e038445386370b5e037c069863b017e) (ReplayFast.packedGroup 6 0xf0a376c1bf083d1ba62e784208dcf0e8c2f786e5a2c2161a1e2c6c707891b8e07d844501711b7e08281d48dbb10842e783508db30dec1bc86428da706a42fe46cf8d561a0a362c2f302911b06082849485e719a417640c583260312175c2eb0c6a0bca35fd23107851af60d292c88d77023c96e46b981e2355a35bc45d09051ad604891f88d67118c91446b1833e492234fc00d22491a761f7914e80ef016c03b407980b601e203ac05b00e915fe323857e82d302340b4421d80be0872054c08b01510946047825082d702340b5416f811a05ba1e1c0610785029604580a4878301841e043c980c20f221e3c061078d05b6046816c843f017c10f414180ba050209ec05d027904fe02e813e8827024420940a78116029a25bc649096d12ee32484ba8973192425c44b58c9212d220cc091083119c632286708ceb191433a44b38c9212ca2c0c6470b0115ee323857a8afb191c2be469b8fca1f5a346c7e50f7d1a2e3f287408c5b1f9437d46038fca1eca20bc7f5082d17fe3fa873486871f741a145fd8fda1c6a2fdc7ed0eed173e3b287628b971d943a845c98eca1cea2e2c7650e5116663b2870e8a5f1d9437f452b8f5a1e4a294c7ad0e1913ce3e887ca893f1f443e044918fa21ed21b9c80106e5120640087c488af20043dd434d8eae0d3221ac7570f0d10be3e7871686731fbc19c442d8fde1da2210c7fd0d1510763fd868a882f1fcc34544158fe21a2a208c7f90d15102e3fb868a878b1f6c31643758fb218b21b9c7d30c590d363c4849e802f1afc00b43438d6e005a19cc6b5002d0cd6085805d23950c36033929c8613197c3624305812e455a05ec093017902e604980b88457019c115430181321072151c099084108ce0338232845f019c117422d80ce08b2118c0670461097e04b825e84b3025c12c425b812e096a12ec09704b9051e0328146829b01940a6414f80ca053a042c063010902de04980b6816b024c05a40bb812602ea0a5c0650295052603281488107018c0414171812a05c20bac09502e90056204801484e7025c95f42538cbe460a127c04b225509260068d80844b00346bf4223801a35ea110c00d1af1081e0068d7683cf00346b841e5801a35ba0efc00d1ad906360068d6a82ff00346b3417d801a35920bbc00d1ad105960068d7482c300346c1415f82ae07320aec2c120dd056e3e88738821b06cc20f40c581ee0752061c6cf0fba1c540e6407f8f061202013d2c30e0d0056003863b0c5e102c003801506821aec00a8027000e030c15183431b29009e03f896f000e0a3c00a802680ff001c00a91d300fe030e003828f0e5e0d2203fc7110545009e1a481c323a61aca00ac027000e00548d5929a80731d5c3c0402780da0056162800723d20a3c048835724ca0d1492a80d301b203340e1801500fe001c1478357068a033406c8027238e00e205fc48d089500e6003828f06ae0d1406680390555009e1628027000e0a3c1ab8345038647a40068d6f224a02fc0068aeb255a35b411b8d82817f00346b5896f0d2206646b2817b14b5009e00a8007051e0d5c1a281c3019a036406991e924ca4954048802700ff09c413991c1257e098400f807f001a35a46b591251ada3594085804102f603ac052816b0dae01ee3f68700804f001c1478357068a03348f4926524aa034c01382ab01b2471c01cc68f23de09ea013c00d1ade35c413f85cd004e361200ac007051e0d5c1a281c301c203348f4926524aa01ec04883251b5636946d38d53018636ec6fd84630556098400a8dad007209fc6458251188e0c643968731061a0d3c3ee87ab0eb61c843bf87f5044a10643ea865506e60dd43164015801a001c9328d67051e0d5c1a281c31b4a37ec6a991e91b4e034c192869104e64afc0cc8d87003e05ec00a8a25142628e418c842f085a447201cc0911b5a031413f86130c1236e42c880f32386089200ac6910d1e02fc22840078072019c0038095002a06c40bb803125aa4a7200ac039002a00341278d74802b00e49738067000e46d40ad863b0c5e1a34347801506ce0bbc96883590eb24a7413d818d0219005601c8067000e056c00a8359253a007c0189193019a01fc086c03925ce001c0068d7b1ae204342e68d84802b00e412780148277103466d40c780660eea00ac039051a019c003800d1af604346c28015049202540de8308802b00349738d710b9a119414091b51ace01746b581a101220a346be817d018e1b943f7872b0ef20bdc968826104a200540f184151ada10a49568d64821b00346b581a101220a349738067012a184c18085910c1208b4070803102ed00e600391bd007101b60068d72807300e4006806c8073001c8da863b0c5e0bd495b803881fb018c90e407b80ba017c6d5403982b60d648da8095001a35bc6bd8d6b1ace0a140d082c9004e36142e68d710516097c0189193037a0922013c09100be003414886131afa05f422c80c70dce1f743908027044a077c0f2825f1ae1009e0068d830b2e35e2003c0071ba2009c97392531b9e11846e58dc7050200346b4920900ce03fc3098dd31bae0f5c03d80391b8101ee03081a101e64baa003c07b004e001c0068d7501fa088203dc007004e4b9c033868f0206043409d815d0446040c14680670c7618bc155807b06c2057a09dc00d1b0a059489191b0821b))) (q (ReplayFast.packedGroup 6 0x37061c58dbf8ac615ea6dec5690b0d1fe62c4858700b21fe26ddc66909d536e61cc83ab006d031e00e80c69b6f179418f820504dd32e61978cb89b6b014c05e4db39db640fc1e990409b6317dc2cf4dafa066410c2e6904c9b5b086c8254dab854a099a6d4c65f1b31099e133889e9b4f1e2c3cb84de910f162431f82c284cf099c443890e9b4b08142c04da38bb6445c4684d758bbe35d2443c7770d5a221c33e866111c9367e2898d60910f133c443877701ae035406985550692367c19990889b4304d47cb4d9f8a9e23ba6cec0d51b3700b41154d998d5a19f26c9c1d506cd099e4438d5f0eee21c46c9883511de191406a8093012e00b404a853d02c60abc18d8fbd1e923db413384210b960c44164822b1f75365e88186a49b2704a46c9437586ea365629584b29b27236441088870ca619cc4774d918a921142468c5e711a1363e2fa86a49b1b105c6c4c7e10ce91dde3bb82a510e135fe21085cb24fd21d62ef88749af3024c04b8d6d8be235b26a8c2a510c91dde3bb889e9053199427847b389f621f23bbc2fd121e357c0498097012a1ddc3d98d871052209c6bc854510a2212c0b180a31e8d20a6160882904c2025404b8fb701aa00b411583571aa235fa414c0d5005a08ac13080971b121c8c4148ed9047640e2414c0d50126025c11a8e931d060d5c6a88eef1d760b240bd88288e4703243914d89812e02547dc82371f89360e3228333221123e67b28265204121f63c3840a8f670bf448787b30eee034c06481d48f67357c17e890f0eee35dc160887d0f660354016822b012e0d8c1ab86990bd223e46c48d7f9afe360c4144d89840a215a47cc0d5005a08ac47c888a8f67091c3d9487d90fa361e123890890fb0354016822b0132024c04b80951e8e3dac7dc8fc106c60d5c38f86991f7e17ac7e182c9085221f26c2c5630af9360e04980971e9a05ec7ea4d7781aa034c04c8349000d23e62f58099012e0d5c2f488cd11e235dc48847b391f220e23bbc0d501ae034c01180950f66232c1b087769b03102c3f187c48f6736042f3831b0c8a04a446c8821110e14243d9840a9b0314fc09488d891a317844684d7fa0323df416490108a6310342984d7d893612d26bdc65d22e135e6015801b025935de123840d20f23e4416490369aeb158c123840d0bad35ce34b81989ae313cc3a64d6f882212442bd4d6d842209ea6b5c2d11aca19c23ffc7ff0d49355e18d8d5691f3058c47c4d678ca6359a6b4d1691009359e16891731acb1b1c3f54d638632194c157832722f13586330867e9abf00ac06981468f971f2c20547f38fe612ca3d5c6450f55357614981f304591cd61f5823b0af22b0225fc1031ab607ac1868667051a085c15585e90ad2161c1ae82b30e6a190c17784bf032a07726adc28d1aa5356656c8ac707122aea6a7c5e10bee105c4018d4e9aaf1784123841524be0c3a6aac1f903f6190a6a9c1eb045910662308371079230f420c4d5182060d841554d4f8caa1a92695c1031a4f06dc0724d1b806625bc252812c9a3344443384cb9863e0d4262cc06509d930de2b1857e8ed3016438446258c8a43f418f926285ab1da41e042cd859a189416a4c17807610a40534baf8a5a104a0b4c1a5021605a25cdc28f05552b8e14783469593016401b4a0583c6099496b496f8ade25a6333864291ef11a42c983c291eb0d9c0ca869891e70ccc87e91050d4d238e88186a2918f283c1908bfe915715842be445788ae1eba450c6ad0d31226e355867c90d7193433948638c5e1a62421c4cd101b18f42c3431386320c4a404c5ed0d31200630187c8877b1fcc25d43b3876600841de47fd8d561a623fdc053087e1fe61bb83b48fef19ec31885888feb18fc2c647f38a5610723c9c5dd0f251fc63c687b10af6189c25947ef8bd21a62189c32b06251fb610885888fcb19a427a47dd8cd20bba3edc41109e6175a3ecc63d0b12161c02c837907691f5e3f087c48fab0eb42c647d38a5210723e8c56b0b0d1f3e1d3915c8f9b15b401b47cb8f1e12d23e2c64d22e50a5614a83448f831abc34c47bf8ada15ac01b47bb890210523bcc5390ef11ed695583508f671f8c87e470ba4be1c2a3d6c5370d311eae931866e8f5314548c1425983da09623c9c091011e1e023c4c7e30f911e1e3f191728f03158c2eb4317855e0ccc18b4779893614d23bbc54922ca039404981988ee7014c05b41af835e06943b941af835e3dbc0d68fcc835f06ac0d381af1ee11dce0d481a71f410c1e0db8105060d1dbe02e84dd0d66452c0a0476b807e0f4c1e18769865a01d23b2c1b9023205c23b1c5f308a51d6602c8217006a04a41dd47578372051a054c0ed008610c4054460d8c1a1a621fdc3fb01091d560e1855a8ea700f403b47518ae6190a3a0c0df03b51cee047828123d91ce636c83b48e6b0d9434c473386c61a62398d1d904391cbe15982c28e5b1abc1b3472b80760f9421880750e534b8405347258382051a391c01b225d1c8614882aa8e3f185c30a86988e3b0aac38dc0e309291c5e2a286988e2b0aac389c5ed04f51c46096811505851c3e28784a123211c361b583c08e131b641dc47078862029a381c101225d1c0606780cd0689111e07d8197088e02da37fc1ef042d1bee26a81cd258a04f237bc2c11d9d1bd6025912e80ff17f403f46f386d6) (q (ReplayFast.packedGroup 6 0x245c79e4e1181ba036471688e10ab6384a471c66f11c61f7a43fc4b71216235c282806310fe203c409c3df1c55203e25b890b00c6384440788d70a0a204c79590d51c4f0fac873480f9c8a203a418c32b1139203e72884c71c22203c0318f1b103a389c47e8389119217ac4184e27903a131c03185e91063389c3e08ec3116e072409488309ca716dc2de89011be623f2728c0631ca2245c7954e519c220f2c06e80d90196245c87290d507ca438424a8545099a12842aa4e2987960e6a708c4b712160f2c70888d70a0a0e6c7144e11896e242c70884c9075a23f42de90e7122f12dc48b4e11879603740658029003212541da84c91c3e394427f88e11c2219a43328df89ca30f2c06e80cb092a00a400c83b50992387c0318f2b213a390e1608e431ca1387e03390591c3e415a728d02507de408a727ce4f07de0fc48734e4fa1c20fcc8714e4b8fc2391e3c684ba9c8b207403888529c8708d44294917903a142c485485b8bea019c2c985a9122e170c42d4e4187a23c7a2d6c80f1c0216b271fcf4107a23c9a71dc5630bba15f271cc5690b1138de2a28e329c6b18f431884f09c67009400c9117025938c62b0857a9c5b19947084e2b87ba37dc87a4e299bee4392713c7c11c4d16b630786988b5316b431885a89c4f036406581da9c4b0f4c8494e07875a14826f9c6651be5381632686a29b4f17cc059845490270f2c40948498656462a412c3710825204e25b8520901f037406c80630ab2092232ece151df912de4128813101e207425b85130a22230406c80cb03b63814424865d10a521260318efd07ae3c1a32ec025003204b403180290cf20b0432e81611e5e0f34792916f07691976033806307ae3b3411b8ee0896f3894424881309ee203c23d80631c0e230428a840111ae0e0c470865d0932369c25b4e25903a381c09a88e09c0f37d4441484981b2203c06e855b1091381603283f107b23ea40a89002907f01c42dd83bf1e5d209617e8e070d5a19f432f883f104a427c0338e052091388e2f485869c430e4c21686cc9b4b17946d24e1b826604c48f54e1587b20f948474e078d5a0bf433e865f107e427c70389011c0b165c85c42fb8cc60bec6cc484980c6212487583f11e5921261ec83d71e7d2066330888c90272124407847b00c620646fb8e051026019c70a90649c0b204c031887f9bee3cea424c813101e37dc0318f3b07b2439240dc4990965206620288489027019c6fa88190d5a0bf433f8d611c0a37dc32f881b1026384c70d84d720b5206643f880f07de11ec0318e211c46055420288189beb198c17c8df49c47036406581db00ca37dc7bb4e2182ae207243fc80f08f60194031887f1d360f5420288c090ff207406c80cb03b6203c23d806302a63b1c41f840510fd1dae1b5876a9c3f019c03183d507de3b8270bc8c109f2238243fc81d1c2e384443f480f9bee203a70bc81d11c214044604e1180ca368625084f090ff235c28388c0907f037406c86610ab5203e43f82fd107e36840328fad1c22384c06c80cb03b6401c0a8806720ca203c70ac23921e9368641f8e111c2a385c6d04e1d885a0e426d0ce1300ca019c7c680d90196076c7bb81571b41386e03380651f1a36866d0880e9c2f019c0328e151f1a20fc43f82fb04a637e644189010436214a409c80f1bf2204a70ace1109ae20fc7098155101e019c82d823921d5384e03280631e763a8c26b8f2c9c23019441f84ed11c121fe41f8df700ca13b403390b5213e3e5c82484d72306197c33188e710fe086c4264e0581ba036406580651c0a384c0aa81571f2e38447b94e139c0a037406c80cb00ca42d47ca81511fda38460ed86ad1ac2156a702c0dd01b2032c0318e0503b61ab46b0855b1e093816702806500c6383678181531d2920fe6fb883e9c0b018c75e4df781ba03642ac488d85fa226a41fc0d901963834702881d107e2234706867900c609246fb8f371c02383e26386989c1b22340318249107e037406590af092a380435587169c1305447f74e0181ba032c2f58494911b20fc28c8661113620fc40e8063049203740658025003219e44468df71e6e12548b7812c9bef38040a88df7201a40041ef88489c0301947d88fa707be2302446c0d90196381241fc81d0a26223417e82f901b203742ad8e0701b60d1c4418e01107e214a700c06500c63a8c1648f14907f381c032883f1b4308e47d8488d903a036406e85130ab6381c7008e03111a214c10d8882911b036406e855b00ca22346d088e6907f0364065815105fa076c6fb82f9107d381e06c80cb00ce01940318ee71f1a05448248fe11c0b0bf40ed4e038cbe226a700c0db01b2019c03282eb0cc636641a24dff865e45ec6fec34f1bf7173c4054df9843620926fbc06700c63f847638239201920fe407884d026a20fa3fac5f104221fd41614df580ce019415982f09be7019c6f8c5690b550026368877107b20f04004807483fb18f432081fc9bdf0dac1e783c0843f0a1c10f4ddb808e376a6f6c04d237537ae07080d103b537a606880cf0c11379e1bb83009bc707d4115416f8a5a05ba0a0c1a5021605026f0c37f0c85377e02b83b7077613242024ddd831e05ca6edc0f50105375e3da86749bab1e3c3ae47a189e61e826e9c7e10f6215ea6e6c4a11b9719a43214dc9809244aa6e1c5152321) (ReplayFast.packedGroup 6 0x126c3f947f1871a1fc2879c205222543ae2468da6a1c314e429f8cdea1bb178459b5011a0221eda86cc5a90ae20c3286bc5610c9e4a122cec5670bee16723e6c58f0b120ebc3e650d58cce0bc2869c5190cf542ee3309182a15f1d7431681588fe719243f9452f8f2a14bc0ac508f8b7a370283cc48d0c3137861be8de0a0eb1aac30c506f9c7216a472792daa0c313ec68f4b558bba2d5282dc5670bee174282cc1070555363e6c78618a0af415c2f285e316b1415e5c085e719e12d562f085df16a940e64978a470a863342527ca4f0a86336281bc32f06a1409e2ef85dd19cd40962ef85dd19e5408e07d80b6a033444433a50118a5612ea800c7f11b113f8633285a49fab0ff402684049f9b45142be4fc38b8616dc57b4fc1839226ca7dfc603186d3ee632b854f248d3ede211846d08a90c563d183149f6303840a34f6f81be03847b7448f891e03927d6c63d0b493eae25380368f0317743c04fa78cb20cbc3524f9186fe108a7c6c66509d53df633084ea8ef31e8c3bc4f778a561eda7b8c37f06ee161a0fdc1fb03da16227b7c25f006a108a739ce7310093db62828cc09ed718f431884ea9e9b0e8c6de4f498706161a79bc7e10ce139be3268e6f0f913cd62b48f268fa71f4c0c44f2d8cc2144c2754f278cbe169278fc4a90c8538ae29084ea8d3b38ac34e4ecf8a9e348275dca2f1d7628aa766c4a902861f9275dc5f723313a8689784009d07153c8444e7b8bba3232364c6c922e516761df859c9cf3159c2fb85d89cef0e9422a4e75891a0e8c2004e738fc622f2738c4170fc222f272dc64d222539563f0866e8fb7191c3ed4dd38bee31323edc5dd0ac61f6a479c65911e51bee0d186fa8e77069c39d4dad8b62374a004c0f100111dbe2dc8dac82bf03bc0af41ad835a1dba51cc5dd1471376623d8e5a83070c740c148df87be237a1f9ce5507e505be0d4816e9b8317746e0470781da1c1a395c0ed0e551aee14086ba8d6f03cc35b46b588c21ad2359c0610d6537460de91f69b4f15246d34dcf8366052261bc5dd186d371e197917a8eaf04643ab4dc5811a02446e88dcf011e371c9738dc51bca376431b862f1ce105ce0ba803302e6038421181bb000d21d62f38874888f013c223429788ee0a5c0724e718b3616bc4814e6f8fc619c2736c1eb045539ae32b86a29cd3143c26648ab8b6a08142f288aa801f0a341184003a3e6000c00782d49ccf07ac1174e6581d2029c97080769cc718fc2d54e6181f602ea511c47703861562463c8c706320c74511492f8a7224ba72fd0ab217a173483b4a39871a30da497c5410a7e28e2493c927124614144974e5d933214f44934e5b87b2203a727c6670ad21692715ce2b1e691a767158f390d3a3cf2715ce2b1c9d39661c6838b1571395e4f089eb071a278a729c1ed042d060e29e81829ca3190c36c8e458ae200da471c64d11c5390e2f682aa9c83014c05a4e3f89fa140c6854e378bc615ea6e9c64f0ac2374c3384e3389f6238210fc59b043d38b629c849b0965389e351910522e538460b086989c031b0c33a491787a64362473c78d096512ae255864290b742ec85485cd20e921360d684dd0279203e40783e507d6438a30bd24d014916b633482f4804b10ac05340198796037406585ad109a00647228e11092a380401280631e5e019c770885b0c1e3cc42ca861690b7018c11089168c2f019c2d48900804b0f2c70080dd01961254033806500c600947138edf1d323c9426e85970c2e184c71985a91c7e239c288885a9c4f0f2c01280dd01961254700806700c60f447748e270c1e245a713c06700c616a471f859b1201384600c8e4500c6389c7088f1a9c4f237c79283cd1e71384679483e31e5d383e33285aa91bf0f5c72040258a9a037406c806500c600a401286390c5e05fc211919309ea137434f88de922f383c719480fa1a60fc486b46798bd236f200cc84d079600a400c867909920ed233cce11109a16b42a683cb00520064264880f07720b042c484c90c6e385c48b86790a3908760f0821c9c3f091c87d4e1780ca18f431884f49c230f2c01480191c220ed4031806d109a245c35585209c23132442648d591aa3bf41f4908e91ab0f741e78efa909b389c34886970796213406e80cb092a1a5471b484d9c4e16b4708884d1ca2390c70f484d8a9a31641e58063109a385c1ee83d509a60f3c46a84cb1e3d21362a68c5900ce019472983d920c23eac16084dd204e08d442643e7832a07521edc3db07ce3c6a708ce111c5a0f741ec90ac9c5b42741f7909a9c4f018c7138e2d1c9e3cd47974e2d80c638ac79a8e2d07aa3ce2713c87f0e3d0fce71390d507e6435a713c3e91c4d39561e983df07ba4372715c3dd1c55394e2a68c5900ca018c75084dd11c139462a68c5900ca018c7958e9b09aa2382716c0631e6a3cf2715c3d907be43ca714c27f247d384e36488bc9c23018c77e8f0307aa3c026becf2f079e3c9248bc4c91c66203e264880e90ff037403380630052108c00ac0150445204e29c8d7c901f00a400c83b90bde0ed22d6ce45101e21fc48084b7121616dc40983cb00ce018c7148ee91e4a166c1e685211e823ce426385ac90ff203c4098e45096e242c1e5806700c616a471485210a3e131c7298f25079a16b479c4813901e204c43f84b71216018c70889010b6e)))) (q (q (ReplayFast.packedGroup 6 0x36363228d8ca5f70c6419583508fa3014c2f487d0a5eb0acc36252f1863249fa6e5c2b31b954b8e18d927e8d8b1b1417552cb8a4236ea960c0530bd23cae108858e9ca30f4479547258cca13c472884eb05661c927e8c667220e190a606c5e9042238e25d8d2c11761014e60682610126014c7e8820d01f20aac05c80db073a4b7a60dcc1b0f8a330a60dd2e30fc21fac2ff85cf04de178463192cb18354bbe1958b8aa5c70c6c18f8bfa9fa317a497080cb8196036c15540739fa201ca08ec2f1023a190a606c0531bb6303437180f901720eb429092e2a5d70f5c1f88efc9e3f19a478f52e5823e446a971c69d16894b862c4856b0ada4b7e08f8036a5bb0ad415b8036a20f0ae488346e380a61b8a8f8c4e509c2190a7b6cf6d23d5441e15d8036a10711bc24a4c0d842230327e8c32f06662a5a64dd1f1194d316e32691068d53420c868830b1fa11a8e35186a90caa316c1958c9a9c4f193471352d98c4612ca606c12925b12ec6606833317614b6602980b30bd20ed42b58588a3d747ac68552d783f6097a4c2c97913094b5633484a90576190a968c3331809392e8b98e4b23d916b651185590aa607042d64d9181663642377c32b0ddd4b2663a850518bd43e619590f8a58f33e42a78cfca58b26a42a789a48007018400152bf80ae4afc1da52c397fe0ccc5d152c1865e0cac5ce52bf85661b6295cc1450fc94ace3458804822b045408b8642a53f193494f52b18a921d8a7dcc8530b72240208dc11b09e139ce57a821b1a89320e29d8fb898fb39cc7024985930a31f24bccc8309f6320c2848978a55f19343238d19096239c2641cc710a0625da4c2cc8309fa26127b6cf6d0a0a142449f4f6d9682142c4a149a19eda32b428589a0928b4abc27d850912894abe5ae850312852db61c5914496cf19942d3495196ce2db427e8950a55b13c439284ea90cf10147ea912e881300644334243848610242eb45d18ac617428b1c54f22c5363e32688031b1d36062ee86471b014a9e33385a698ff126c24c8c7ea2c712748b152a5870636b294ec38d253930de61b8e2ca44f489c20a52a385fe0b0a94fc6570cb22f826fdcdfb0d494a761c58ca4a53726cc2818d1ea2170c7c8a747a18f42442a94ccbcf0a722f8a7d8d22b1f614a5629d8ceaa52719943218e458ade391205fc5eb074202fa948d1bb006d4a36281899aa513142449a52878ca643ca942c059076e49f601a8216a4f7195c09a8dc70f331e6426f4e518cca3942931c5dd040a498a879c5630bba43ca364c64d0d91406680c857ca4f30c7c6ff51118bba4442879c5bf21e549de1a3829d053216a293ac5eb08a949c62ff875a94730e348088a388dc31b8423e45fb8bf61b5a937c5bf150d36161028d850ce949ae2d885bf15e1498e2df9110a4c317942ee8b64a22319bc6c2d1111b09497628484fb1349495e3c684b4a4ab0e341c58c9c986f3ddc61b5253865e0d3a3bdc2f911351196565853b15cd103e04c840e86870d0c232877b08251ba618f86e91971494633085132305467635586632339493e2a4924b8bd61ff2924c5630ba545168a28dbe8ebb086c2cf448f88ea37842114487890e123a316c62d0eb9415e288825296ab2d5482b523f96660814557523da3de10023dbc38d0f6d48de14d8de289f313e465884fd131137566ea84baa20f441c8b9523181c21252917c4a7223548b625383809b2f365c3c5522b88e607a2914c4a70c8539be23681e88a47148c73752278f3a14ca27cc4f90a0e2692912c67d0d06198428c52239b72161a2c5c3ab0b15487e0f585aaa43b11cc18052178ad23f8290ac29b0455484e2b4858a8f6719443d952118cce16aa907c5e91c71482e2f4858ea3fb43848fe5209a412179c2ef8b64a413335c2f08b4ea407007c01a83b4a3fb334429d8cfc92d315a44b451f98a9a44528fbd1f70bbe17845a951f799d6179c5bd51eda3da16dc2dc8abaa3d747ac4dc51f38a0a47c62848988a3db32ac2e18ada97a7194c3278bd2a3d7141c66151e78a7234ca8f2c539190943a66618d471a4a35141df85f721d1478e8f391e523c5479e67c8d0b09fe329a8f2c4fb0a0a32c28f1ccc309f2349243ec64510f9477e8ef85030a1632c28efc98909fe26922aac0d10aa9476e3298651174947660ed81989f6307a47d884f49f6f3edc22950a981a615625c3cb870bbe17845ad4b87970e179c67b4f61a152425c2158f60a3af17a43fe4dfd9bfa1a92735c54f1cd5148e2db88bd1ce21f7c881852322293d362f78f4ca39f3e9c1978dfca39b49d420051cb86ee0a8a7bec4a11ef9471e53385e513dd3df62888f7ca383181c14685a8a377199c2b88642a36f153c69251b39a6614f453251af8c7a18cc8d751b18b7a2aa28d7c2270b5d46b62a78d1ea35713348d0c3831a314656888866e950b16fc542505b80ae0eda737c5b71cde416a8c6c6451b01462e3328642a30b17742f089eaa1bb177486e517d8a5246128bcca650a8633b28b8d17d06a145be6348543144d45a62a189d0a2af339c2a18a5ea29f0cbc88e50758bd241d2899ccfd0a7a291a898cfad09d534662ee8d191b7d37062f284168f6f1edc6df4d95871637043dbcd950f6d448e2a09122a25b15248c651278a7234c2892c5e3071a1fca891c53914a9447e301875ca22b17dc32a86a2a213) (q (ReplayFast.packedGroup 6 0x57e0d1815e86bf0d7c34c481d82a23dfa33bd0470592421a25bcf971c123c1210fc46903c2087a0e5c2af059d03762fa8e2681b703bc0e5926900e903661d38e2280cb18fc31882f08033214c06e890b1bea037448580191182494447086ab01b2019403188830cee22dc06d867d103a04d425b8df924ee0cbc7d182391d2d12de033806500c63a447c7823b05823dea06dc677116e220c06e890b0032230492888e1096e036c06c806700ca197c1a38df9065e414426e8f868cef220c06e890b0032230492888e10d5612dc0338065103a04d443683090f5237e433b84d31f1121b606e890b0032230492888e11106207409a86ab11ae13f48cf867781ba242c03380650cbe37e47c286771f1520c626e800481bb2274480864f1f723cdc3d8889d12023ee406e88c911fa22ac43688eb0a9a384c1528831116d23ae44e89010c9e00644608c590a1e235c40e867311d5232606e889d1f72240432786710fbe440c3c680191182018c73a88c9120e388c1c183a711ae14fc6fb8c5909ee12ea483ce1723f2241a06ec89d1f72240432786710fbe440c06e80db00ca238448386090bee44547d984dd21d937ce25e8642913b018c00c889d118216fc97f88fd11ae37cc2b48e231cea38cc470838311921f1429f93018fc21e3440d489d80ce16a42fa81cf064a4c044418d8311394c0603380650cce484431f82f4a5ff16fc47e92b18bd249261d38dbca267355412f400988b60022891c0b3256117462ee85d09c37177492440bf8a8a02fa6dfd1232265346e2ee8dbe8fab17bc3ea420b8be2082a35fc1111b9d1ac601a8d1a889f017470d444d889e1a5c226421f8b361afc10f42d587ca00fc03a400582a200241ec91490d62004c00282d49b83191c6e052fd8c8e105a97bc53b08154b0602b92bfa2b604b23dac7b50ce149ce1488d2a9e434bdc30c47f9812a024c3fc4453812602642294e5187e63c847288f3ca45f050c71a5229828613c28f6c14305e1439687a90e507be3cea78fd1071e3d4766193834ea3ab18147f040f581ea02e28ccc56b073e161a884c5392211254e31f863105dd11b6195895283f7070c1a2405188da1252014c051005208440fd4295852a06d40dd8198a3270a8c003420b8ada082c2c4510fa5ce169c874c60704bd1d060678740a16b46dc69950ad83d2001a0fdc5e904f607ec7af50a78ada103a7e4c66924513db68168f3d046a419a7afc27b053e097a6c7c199023e363a7a4c2b312dd392e123826a9bd3179c29f911c805304a40144c278bce17846134c6f8bce17846374d8f812a00da4d0c2250e3d1fe606480d323b1064604c92c081970cbc1958b02805300a40c880510bd21c8418280cb0ff2001c38f88bf1b1e2e6c22880cb134200cc8c94d8fa55206624d0d2e513412e6e06480d5055526862c7812507691fe62f487f9134215ac1ce85869343026408f911b0f991fe6180856b0ff121fe145825a860b038c18240298052064408188bf03b51c96026912a8e3b0b0485b42e9819a48c20d0c1b9029101fe65f85b9157d00a62a485470a6e1a4434a819100a21c8443f88bf173600a408f92f51ab619e433392be80530ba429092db117e0854138824f0e421c742f48fed210e06844d086790ad2456c1da87d90ff2464c01780290e4a154c03f49a18e3a17a44d04b9b858221fa4d0c7070c3122fe06f91d490ff151c91747218e022e6a38ec1070e391c1e6f48720881f17a42c4430581a20aaa0c8c1290321074e021870683231abc02885e903a6064434c86af060a0744290840e83db07b412e440f8c5e18e412782a9054247a40038225081e478c23984ea860b066493988be832306540e982110a9214dc0e9819105d347ac7b691f3185e0c6c32281ff13424824123910e8323152429b869103a61abc2f4820d042a148489582c106ce0aa415082bf023e064419e83050fb225a41168d8f0bd21f644b486af06ce0cf410a83b50db200bc01482e922ce330c34e861310fd0c161068325042a0c126c7c5870c6215ac1789147029215646dd43058a4217a432687d912d20c1424a91470ad6161c1c18e4b216d0c162f48d8f0c321e342fa86092332451c8f6856b1e9212ea0c8c05103a60854357912b05820d9c15081910a920aa410683050a42468c1a480e10336070c24a81e900ff3fb47818fc9208e3d7c8539073216a42b4079805b011a09fc231842900fd21fe23784ed21d1074e35780510bd20a9491786990c6e163443f81d30a420214112817d03be3db413281e70542096a43fc87f033202548f0811324e6015c00392c186ee00da932cc150a0a30ba917c5490bd216242c7856b0ff7015c1da405395ae086c683400b827a002c2fe40518252014c6ed87fb0422014435785e9245e155434c522f8a924c023fdc053032e17a43578ddb0d3218dc036858d0ff6001c932862f0c720e6c11284f123c5478601a8031232647840708f918846001a029c12900a538ae17882ed037e052260dcdcb1e3e48ba3e8c31f069d1556160806c881303342aa429d853208b2056c29d0c11014e3e892c100a617a497f93030a9202b42c38f910912102427b91e325fa38aa204c1ff0126026c97284090032306a7c8c44b1f22038c1555303a5fe0144960930181f202e297fc053241538ae318863d1c554bf671a81c10ab1) (ReplayFast.packedGroup 6 0x20d237bc53d11dd1bae41b85bf104d1ad6411850911b5114e2a283ad08a51ace1d38e688abb226444a840d1161113e465853b11dd104e01c88cd0b7e212a1f3c093012e1c4a1e4c8d110ea2d4a1a3c0d301920d1c0ed43c3917616fc42343718842173c97d43479b56230401682a50036085c1a380990d5e17a434c835d000d0d1e06980c907cd0aae04c809307461132125c5eb20f108ce17e8da8835f0be46bb80d50192390c3fe416f8c6a18fc2d2414f9fca05447c9409f87be203a01cc039121e467404f82c101aa05bc0648093012e1c5204fc02301a6035c06480d51b3605bc04c8093011200ac04b80951c061aac33e8661029e157430481af047240cc8248f8520863d447dd9041209a164c04f41af81a6035c2ae80d5068e211c420884510a2213c1938e8282df0bec6d5416d81aa034c1a2403981ae035404b802d007205bc0b6822d233a246c48c88b31af221dc1238609035e16542c99034835f41f42cb903a82db00e40b78e4f0e46035406480970bd219e49078611070607fc0b682ab05f60acc48d8877116617841238e4b03ce1cdc34c89690f1e14dc2608497097223720b7c0a102db35e401c40a181aa03246d582aa813b18d473140398e46027401c80a1233a2462050c09d007221642cb80a10b6a467442f40a181aa034c0168913114a0bec1a288bb065608b476e409d8072216406a802d0466034c1a4809d11222454458859706663b7204ecd5f01aa00b411980d7012e182404e80a102da165c4478333115105b676c85cd1dd5028677785cd1e31027606a802d046602647878e9d1dc63a3c164888e807303540698039013a199c1a4409d8072035406983490ef6243a01cc59110b2018404c8093011200bc00d8097012a243c43c8d5f049602840d783c31d1a39f47498ea31d3a14b4140846706e20b1c74f80390d6a104c753842508564cbc74c83f5076d00e6140852d06161dfc3be803925f24804100816f02da027400886ba858f018407682c6878721e47018d5f049616440498097012a113c7448eb51dea0c2c14083c30eda490450282c11da50f0e04c8f3306e21184017801b07920f0c26b83cb07a2439479185f989920ee2227c591013200bc00d8097012a119c26e844f1d623bcc18582810bf20f241e3836b07963c741dc8f7d11c917e604c80971de6024c743876d2482281437b444f8b22024c04a86b30eda47fc2fc844f1cfe0c2c085816e8bf31acc3b8914909ba025c04a8ea90216050419985f8889f1644359923308ce06ac0308089012a0a0404f923901da3acc6ce84198c2616a2125c5910132024c0448097012a3a147878ead1dde028474b809f1e29028606b90a8813f0694085837108c2137429681ad0d6610643b6877123fe1bac8a4816f02d6104c09e824b049a027c050844e90f3197c3bd45f9812e02547548e931dea1acc2fc816e90b32164487865f11360be43bb80d5005a08ac77080951d5e025c77880d30056051c19f8e9b1e1a0c2c43c4859920a4cc442c85b510ad216679880d5005a21641168ee104360be44455331922616d442f4f319136035c06a802d0cc618241198f310b2a3b82997c0d701aa094c30447cd8bde1f32996c63505854cae2f78586a65317b43fe53258bbe150c20b5323942a15046175195a32a346a990c5bd211d4c7e620853d14294c76513853d19094c6e2a18a14a52b4a54698531984f603e405b531594c614f46984dfb865637ec97d47c3871a346a3cdc6c70f850d368fa879a865b0cb44294017869a005a989c32d00f14c468fa8766a25344a4429530f888a1dca986c5611add0b5607882d4a28b17748a24c11866630423dac6530f694c2e28489b4a6131cf420a5307870604a44cd838d0716265487589888ebb196c3ae53059ee20c028ecc31923b14c0e18c911c8237046c9565301840a38ea08ec2ed05e206fc08e8dcd0291392e18d8e4aa5ff013c05e5277806a08aa939c30d25b647e615a82c2a33f15141d684cc9e3f3c7c01b517f88ee49ca6b2c3330ca616e40e58d651179072e10d81ca99332ce464c824718111e6602d805d00c23a6a07ac6570f321a9a023c04701e944567c88377000d423e8478505232943b602b84cca1bf0ccc157830e8a631274298505f8bde163a734c4a11cd14156842859720793f16047808d1f8940de60483331759388601f836d0856388403bc0e900ed3ee687d832722fd3b463248541082d3a3e74790550b26417a747c5970b2a437a6cdcd9b01c900f601e80749c1b38340ab81511f292076747815710393a3e76881531d1d3ece118822d05be07d27c5c03b00823b527c4c10b02793e1e0cf815101b53dfe1b8846107853cde01d80749c670abc18843fb82020fea70bc5f10b0d38260e09120852703cc0e641f383e60a4c11541a18cbe198411880df0299046608c81a09bf301540354df786ee487202fc05d00be0b4a6fac111029535a614d823099ef06fc0a64c598a8212ea4a8c56f0b5514be29784ba92170c8481b4907929214245b04901928a25423d2c55102d647fc3d248fd98960ccc5f548eb8a8a1152403c49f100d238625484f091af0c7420b48c98c8a0c742a18e7091830bdc39747a3a28613aa299c7a30a6522de27d93010f8922762cd85952141220e32c8d6922f521b66a685e319ed214e23083710781))) (q (ReplayFast.packedGroup 6 0x38fc259850919f115969858d0689bf02642398d26896738fc692438f937249744cd42518c661904177420381be08b20b5c1b103a905766c587d280cf019c45441399c1a20e2099c4a1233d04c68c785a8804f04a409880270cca199c0998d051a5a41842a7813791fa1b22099cc0d0262080c099813716de153c4798b20826f199410181330f0204c432f8137119e438209bc7c50c8a18c445b83830b0e176c3d9831b09663102099c1310406199427d87808263199461c82030c960abc19981310e7e200c16786a5043217d42d441318cca080c0138d1f0e9230345b5831b21be091c69140278cca192c01387e10ce216fc570864b22e613ec56b4027840605e432286650c961d243c6838f11ca137c1578333026213ec24c87c51ace1b2462d92830fbe04e409b854f0ac6159439e82cf050e009c344815c804f437c93f8251004e05aa098c20309be19941c788e50e9223bc3328b6b04060ccc157817924ba26946b386c918b604cc098846b0f4a49fc18c82a5190123be3c685390936497425a44df8cca080c47286651872199492e87c50406137c2a78c4089bf12643ef87970c96137c09a896a91cb33e4617899b11b30ccc15788d1826a140c6b3438f8e92080c1c78d09185e220612382af06660c6c187478199f233f4946864b0f8a1f7c3cb916313350e3e1c787811b821d2410185391882437c12391268f0313ec18d864b153e498c62744b38fbe1e5c325916312d50e3e1018665071e0c6c61c438f8e9219946918c39048e437a1c2c5bf15c10d0e19787d0840719943338bd911a222f43f0878d09662fac0948bcf04060ac627d88cc8407199c2598beb11a2236445e87e10cca2f64322864b179e13ec24c8bef1a320e141c78b0d0f8e1ec4440888517de158c71d9257172a4a0c1018539048e0ac43c083431c35236633384b317d6234445e87e10f1a19945ec864b02522f3c27d88cd178a2fbc8478d19176e0e0c87544b38cbe00a446888bd0fc21e34333866517b218c47a68bc5096604a45e748d18cce197c31888d111b22fac06c802891b3199c46c48d18cce19945ec8631179e13ec3e287e10f1a12cc5e288d111b72fac46cc5bf1519234632f88cf9e9a00a2259c49909f6191429f84b307060e345f585870bb617c43d98b0d06362e52466c499071a14fc25948cb863e3702462ca650a82342a461d1e71a1522ee2f98d90916318fc31882ec88db11b4197833312c120c60778830915307ac42f48a583ea08b2026c04d225d226623a829100c51bce22d83cd0de50cfe1ae833e912f068c9764893857246bc8dd489188be0a2491c488f81de055c03a488b886a1ada43cc3cd0e1921d618c8fb890e713741e3400b8f0a1e0c90c800a80c7018c07f80e490e305e40b84865811e0a0491c455b88e2156a42fc6d9159121760e0814890b347ac428cc9b23e6142c4cd484f8586212e02a812c908f128427a48458a123412420cc77065630c241ec83d17560ccc603483d865e0cac5cb441da06e0cbc20e40cb81962c141998b1490733fb475e81551ee520de3be92d1175120d60eb8175038910ee21d8732905f241c5be482da20e1f72415c03503ee103c1dd448386d623da1eac45b07aa120a413c0590775208e00983c0902b205480e904b046a3c1a40ac815047208dc7654815a02608ec76d446d88da2552408c2c10cf9203e2f384168ffb08dc11c8ed68fb70c8418c8a148f771dec49a477f8efe3f4c11c8eb68eff08ec11b8eb88efb0cac1978b948ef72ac40e489d08e6f0404042445388a6317a38ac32f25dd1bde63680a314551bae62f83210632282a35ac1811b6d175e2f18b3e8a570c7c19089de88a737fc5db441d86562e62209c3d9079a3c921e4c5410a8633521e1c8c50556233a1a3c4a12315098e322911c82bb126427d84b4807317bc229402392121bac00d8347012600b4011802f1b1e1524348869502521bdc01c815d04c60f0c6d1831b0c8a104427988cb11de35d447f43c382ba1bac00d8347012600b4011802f1b1e152437b80390786104c47785df012604a400d802d004600bc6c7854904c60c640948645083a14ac46c8129093612d425c86b50a124c1c48343c387861dea131c01b005e0eec04c8097112e205444c8895114a142424d838d0bc628e4206907b0fe607fc13183e710c9057644f8d7910e21bac00d8347012600b4011802f1b1e152447788cb048e0c6c375801b068e024c0168023005e363c2a48d7907921bdc01c86450f760d1c04c8097081a024c375801b005a008c0178d8f0a9235e41e480951ae6175c2af815d0b111c4e87e916b21f51bae1a386f70e261cdc37583c30ef61c54417882b106e20b441c8247063610343ed43c380720a941e147158e2a00e432283c9082213cc3bd84130efa23c4452872312211df601c85bf10a221746ba88448ef700e443985bf10791bae38987370072104c37583470072026404a877d0b7e214442e88450ef620423bec099012a23c4452882312221dee0b181c9081a3ed2391c2470e451cde3898d7911de20d443887371b0e227a39bc8cb0e4702640498097012a028c7ab8f47081a058c45842ab891a0aaa389c5eb0132024c015801b0e2611442a2812c8e2b0c84191831d1aa2224a389c48d0072230c2e188568def008c049802f003600b429b86f71b1e) (q (ReplayFast.packedGroup 6 0x1f2a8a5c2110be2221a8a2c5e325ed44f63578f0ca26312646d15065a0563cec11a9064a21f47441b3510da2920022882d03d1df208e4845435b86b61a6287dc5eb0f81438e327903aa1c31454867c2fd0d9d43262da8e30a0f7152c34c4fa18efe3f7476482351fc53cbe17a864109e1352e22d83c0802f149c00b4affa0f63e8233bc6771f292bee83d8f9e958b0c6c18e89f0922f245c5628d4b0b82332a562c5bb0b6a332248bcac515f616cc57f441388263ce448b90e282df18fc31a863b0c8216ac91b816e9bb30c6c18e89de8693038c1a449f38b7a170c55044139bb2104c797484396060c8c4f94693874e145433d86930d2a210a774c21b0b763ba211ec5b504791f3e31886330a2a1f3a863cd65161942a62b681eb0b1120c685c90a108ce20c2400cd1b10021742418d0a11fe242c47cc88311e0d423e52a854f14a1172610285c91c951bce1dc83b50bde38e2234c43100860f341b586f326220e4a1e3c469078d41f633484f11c6a18e432084b29f93191c3248d109e3f19b41c744b39f923c7a1c7c4b3071d41ee83d84dd09aa431a83dd0c909ae433a7a4c08f00c211a491a4c73893a31ca1bec37d1e9141e619783210db9185e30b876ca0df04444568148a0bb130c89e503b8c8a4a3a180c475060140de89d8b66852f025c14b46d3811a1b4a81ac4d51d6d33566508cd5071633ba811d0fd220a3e9a80ed0bd113a412a527ca4f0a8214fc5214e578a82395a80bc32316351cb60df81b30e5a22fa80ad14b1d6d30f61e98c3ca023477c6614c3d8e1a00fc9894825904a30f44294ff9839237ea109c5f10426082c6dc4ff38a7e0e3480889049f3b134c26a8f9c9c8318d431f85a688971144720844a96b72d6c67985e717052d6e2f285e316b53f662f285e316a53f4e8cf863d0fa936de6db83509f87191c8a24747864e1d1a7dcc5b915613ed6519853d196d060e8be81829f570cac7cdc351255622f2109c2130b0d31867cd85bf0b8631827cdd1b11565084e3df82130b1d14ce2998e32905b0354883882c93eb0cbc8b8416782ce0cac4fa482d8cd246e441649f5866627d27c9c78d10253e267b9832b26453dce63a8541144d3d5e31f82bb24453d1e2848cd09e8344bc2014f37936617744db4f359a0a17746844c7998f217dc63d4aa5954217745524e7b9cf63242799c1c914290a06142828120653cc66488a63039226da791c3f51c693c6619586c89e2b18d431d864122653c3e31f86350c7619046aa910e9e1b15148b647f18bc61fc26d8c6551b610fa601f83e88ab7070c2ad487388ce21ca1eac0f307a906be17e81ae88270f5c20941a18cc60682725c5e11c9514c629d85309deb06dc0ed482588c2209243cc45b10f122a633288a89133026444c4ef38126477276ec0e91e6d01de01d807692a319944a846b18bd63b7207bc19301ed03ee07d930e805f00bc3584ef18bba4aba291c6450a451a8e70286a286eb19241ba4eef8bda3d7a2d6c4770b591ede2ee87b69dc7195c8b14edd8d5641e276bc5bd1f853b4e35792e89d9701548c04eb7834a3e2237dc1530df5120e1e884828cbb17a4302906e824f197484d4121824e0484722467f8d5a19fa75acadd0b7e343a759c6610a2219ea758c3271af53abe6e186330f513ab634582ce8397196c0e54ea988821cca753c22d1ab615b42c44ea38a8e39a274fc65f1e6a37c471c829b1cd93a76455911f259d35ee1578d7a8f9719243e54e9b8a7a058c9134e998cca44c2749c1c925f51fc629f87f09d1f199425084ea9ce319147384e8d8b9e494a3aec5610eb93a26191840a9d0f0eb433c4e838b76086c82e414f829e3be273fcff31f3605447844e7d8bba179459d4db18ace36c2731c3230146150c886826e9cb3191c3248ca899f30e8c71144f989f2329c4cd850119f117e602b85f89c8715a48c54e3f89e2044495642d3843604d4169429985de0bc414c88a49c6f05840ef823703c9385e1a090869c1b3f7c7c281511db5375e17c872e8cff0bf433f470b82c60c740e4832703061c2c719467f858618d433f44c189821a6260dc2b3183536de8bb82ce9b470abc941468d8d1a1d726cec2c105e1001622d80049b37067c0e6460d8c2218326c8c63f05760ae46dc8e2296db17745b64d8f8746417a504ca0913ba0c644ed4a09863e0c6c5044d8b86460c8459a4d5986460c7459447d388e61f4a1dec649077935466a88d591599361e00f80310259076606781d89aef00c401a92030f9a0ee26accd591aa20e1c5604d73824a047c7224d7180ae1c226a8ce591ab11436211844c869b119c26983c1069a14321f4c3e902be49a44474baf82ae26a2231c463175d349e08b8faa8f37072c3cd875c8ba7174c6b8830e99fb0acc7a4929099371efc70b4c31809e408a07bc0f7174b013c05b4b998dde2e9259fc5e70bc62dc2564c031003a085a51cc31d10f928ae7ec85791ff128161bf82a29223151492547fd8ffa41ac81882351e811ff63fe8eeb0476405a483d01504723b4a482c38d1c6d162e2b4858a91ff015446048f185660b0c3ee820f028600da477c1c906a2173c2a1842091cb07246eb47818c461e02467c5bf040a17942be90190f72173c2e292cf02ae0902454c56f0b4920e6845907706163f2a3e9c37708451ece190831914251e062a087ca8967) (ReplayFast.packedGroup 6 0x1234336807d0a36008c2b8856f0aa21f5c8c0884e8aa3008c06e84930aa208a416b82dd0b4603923ebc01d018e3d022d1c56f0ae2008c2d181c52302075a2d1cd731469154606e848d0b52183c305856f0ae218dc01186992302152a247cd8b14110b9610780ab809e3bba03ec667004601f407180e123aa304c1a285710ade3e6c478830480fb0374766866700463184114822705ca01f42d18d670c7212cc7fa80dd18c2199c172807d0b46008c11382291ace18e4259848f106a44b42a884e1094e125c27b90e91d9a0b5c4ef81d702ea071407280ab0c8a008c7d687d6a25b0e94226900b810210027d6c78d23fa2d5420b9181096a231a41acc6101ba199c172807d0b46008c11382291ace18e42598ecd1fea3184114802301ba124c07282270cce0b9403e85a30aa2359c2708ecd05ae20d4630822900460374333807d0b46359c31c89de9c670c7c5904d6785ca3b3495c84f51b960d1407282dd0d1e44540038493109e44b40f4407d8cce0b9411382291d9a008c90688a91fc200dc31e8f9b25720b74072849300fa1004033872e85cb190417284f48aa3008c7c684ed0c720514259855101c9318606e8ecd004616a490886070c7a391495c80e5092601f402b840091e30b74478455189263f52017c021005d037606e91df18c215442d482270cce008c654c5a513e715bc4fa455181ba15444f98c618bea32a4713455181ba15442a689f318c23c648ee455181ba27cc2d485510cce008c6b985a493eb04ac4fa4cb3938616fc50b4ca999622b662e185bd15dd27ce56c89f30b7e32cc27d8ca893e72af427d8aba81bb03742fa8d6718c2316c19589f3182938a62de8aa081bb38cc06e4b678642282206ecd6716ce153406e8d670b52089c3338fad115219b4011852110520b748c0900a96cf359c336802305662d9c71482270b464b2c31c84b30cda148427682dd024a402e0eb92011fd938a63368d2725952d9e6b38b671c521546336852103ae48047f6900b200e0b5c2a84e29844e22a4011918096cf19b45b3863d0a4238a2900c7bb0b7e170c65e51dd953e16fc625518b8a723102849d323154a46327fac125109d02ae2f680ab041e09ea522d32525ee29127cdc63d09e9359e27b8d671f3612846ec84a11c513e6e6b38e339152008c09581231c8a45f401b4e298cce13aa6ecc829028a48826b3cad91ac732f42df8abe95b3170c2de850515b1349e31e9210982718142d44a35822605d2505c5e71cc527d6091803693bf0acc01181251ae61a6c4b1c2272421249e08882f08dd7150452f46bd86423b4234dcd27231515de089812c8aa31a847fa44ef9986009e2778bb70aa2009c60a8cbd196e0c74357864502c635fc2f185dd193a0d647864027804e28ca2a8cbb7004e15444938963197a329c65b831d0c8a126c0b18d7f24fe1d2c3f1869b0aee22f22a8cbb709de009c35e85510dd51e9e8ee8ca68aa31f143f08749063a154493f46eb8f8a1f843c686eb181d1d1e1918dc08dd7204c60946bd8f8a1f8450582a50e9237644ef90df048e28d2277c0270e2a1bac5db86bd182a317c65e8a3309de07244c446bd8dd61f1460a87e10e9238cc519855182c632da277c2af0ca60d447cd89f51bf6358c3a38db70eb616c42df846b09aa1af40b187490aa2437c3d3926d1c51009e0948859176e305465e85210666316c1578d67025e23cc2a687c50fc232c432986451982158c2fb8da3197e125c01384eea06f0c6c6e04cb1996e153c6584d7f82c614f46bf4fd7a1fa1fac2e792cc924f28c4284892692c7303c28489629f7f196420b92470e7e200c2a682cf05a21a9410c812f0bea40da38ac715173e1c541998bfa9f3f3e7c78981511fe90c5612383149eef355412e4d6f8c8e35ba650cca104362ae23d0c163093a1e8218ac40d093a058c18a8534998b16e466247a18f4235d27aec5f5048e386a7adc4a124013d66519854319393a760a882351fad20962968824962f2c5c213ce9d0852109c7ac4e9da12210c47ad4b179eba429421590928f733efc3a545c59eee2fec18f8b168b5f18f42d7423d840a22ac3dc85c504790a5e0e48e9c8033006414b507d803241f2259c01909653b2e00c8eca84270064109482d803220b27abc0191ead048600c81209b2300646c84c9b8032326a26fc01909bd35de00c8d7691e300644784d278032349a722c0191c89480600c92929ae700646b94cfd803233f242fc01910bd3f4600c8fd08f7f00643df517f803245fa8ffc01925c1064600c8190a3e700649724c1b8032306a8f5c01925b9441e00c9106890f006424347cd80321f326dcc0191b7100be00c802e9a570064695430780320c1a8b3c01922cd44fe00c913ea237006488d40e58032039201bc019006d129600c84a4a1ff006487f4a1f864207241aa48ef864223ba3c3c65109f61e1a295c52b143e0c8c59551e7863621f22ebc5e50bad47762a08a32a377072436e4e558fe239526c4c5091b1146e6329887ca36317942ee8b4aa35f17cc059827aa31f194c81d469b855e194c34d4ac38b7e16c45614801881a20026c4c7f11b113dde18d83191655332618d903a995f32bc94e8cc8814b24147bb88cc8083010413281e3014a4ad435d51818032049496f517d844e4a9a8bbc111029145c61b58390843f0dac10f51638932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17841919108976b2a4c5358a7f0bc20c6c8848a8a804f018c3368bb5004d2ee618c831f16452ed62e18bb915dd182e53c8af91102182a4fbc2470e251e1e3228bb3160e2ed44fb85410f0e3a227c4c7a710f92ee6031866d0b7a009a547c063151e170c5dc485d822221727b4cb610a722dba76bc39d26553ad608a812c98df31bc5a985df1675143667c83a30ad61432671c39f19c53a8625284cc9ceb15ac251915c958f33a429f8d0693972b1c2a189ca939314fc4e44e058ad622a2458c6310c7e18dc31e82990222052406f81bf11612ae658b8ab899c715a41d88550835b11c472740dd8a7a150c671406380c617a40d680dd01b215b46c8c023233227d2124cdb5191d088e7b48fcf02f6401a06ec063035a17a40118249042a083466980332302018c11181ad0492084433680dd11ce381432e8d5b891e38a2669c02319a5092601180630bd206b42c783ab23fe381485382490ee63bba124c66d00c606b411180dd0c9a008c2f4858f075647fc70288e70cba123c8fb887c81bb17a401182a911fe0bdc460820d1ab6092428d80dd19a736e43df858681bb008c088886701ba0baa124c8c1041a0bdc47f82a9004636442f486690492334c8978db901ba100232ec65d070a14fc2dc8ce89c5347dc8c64e278f1a105c25d920894470a3411648e78aca16e4944865c916315b411688b08ee703e43b9465d9a0e16e456b42238cda018c0d68e05004636442f48dbd2562483c32e8383073247bc88d91fd0446146c1c7822512d2125c72785f511cd088e1118e4f1d9a288c88a45a78cce181c11485a691cf1f1471387e111ce4b1a702ccf90ad618c41d1848d1b1e3d340118d910bd2446c10882490a1a020473a450d860a1432124c2f7022209226ecc669245136d653081c9136906b60d683b500fd3606160920a9acf048c88d4cc58c7e33124e6c8b7139933f612787250b1d334e17682a1045920361d6880d233d3316318824898c3446c2b58c1a946328c42e189ca915315b44fa424985e2092417747d9851a3eca1dac5c30b6e2bc2124d0a9053906b633680630bd2008c3338679241e15a402c81ad0a3e477c12491990b56089c8f782250aa109263368063005219e4907824900b24afa124c1ad0cda331403141ad8cda018c0d68679241e01642b486670bd2008c2d18c61076a46642508fd1222a47240e192b8844715a40118c1a835b19e490780590ad2199c2c885e9058a008c4548cc50fb246642d5822723de154401b855323964b4c88a8223021209241738221035a05fa3ecccc50cf2483c02c85e900461f648ad851723c647bc1128cfc998b19e490780590ad2199c01183ad073a145c8f185ab044e47bc01b8225022932a622087ee915319e490780590ad2199c2f480230b4631841da919909423f4488a833d22cd0ed633383b50fb214844548dd909d5318633c920f075a148442c8c61049e0892630c0230cf2483c02c839d220e15a4333896925aa019c6934c3182920bba203c31f064227aa023cdb5008e101a51fc53f147d302659b831b180d2b0e59c831b181128d664a85b91565282601a8021042d28162d885bf0bc62b3a4f9c54319a5018e031884fa4d6213c57749dfa35a34b249bc53f1a0923c667785b91599224e8b48ace909f16e469e48418aca16e42d88845126d20d60e883668e033b5c5618ed7198a2b02305ce291531168e30285a4898318148b344bda2ee0bc2031c063054a008c46088ff159237e47229210870b14fc56540dd867a0cec239406380c603741c28553097a12842878e09105112f615980230256048c72284c10aa612f428783fc8983154c287834723aa44541fe438580c6199c01183850256048c72286130b490e1606e8063070a12f40958ea10e020e1225ec6670566008c09581231c8a0e5c1d084c313ea472c32182270e0244bc00a43858566018c06e866709820e1430584bd0992131c321868f25a6001c2d181e88c1f17ac2a283a10b450e1626080dd00c63a3c30582b30cce008c095838509861294203822720de0bd21c2d1910c860e14856460b80c6008c42044c18046037441a860b0c1e122c24682b300c6199c0f480071082130432148418ae227ca41ac0230cce018c2d48227195116b632286a51006202c20b85cf069e39ea2d1c401010211521d4c3a90092101a2a8c4a51fa111e6190932488e7122c24980e4870b18141c28a050b490e16302847880fb01f456b85bf1a0902769638e0480fb418427d838480c70374333807d0a9a018c245860525a611cc44985a50ade168c27b80d1060a122c1729147225e10041c180c7117616b2031c0630aa601f2031c2b301ba0274113807d0cce008c2a880630b4a288c2ac80cd117e0b94259912f222a1002031c0dd0aa202742d184f700fa18dc114854d00c6033445f82e5225e10044ef83830b59018e2d184f70a9a008c03184010706015c722811f0b5b1b247c487c50fc21e3425d8eb5118e3604420455181ba0274114807d0cce008c246849301ca05140e182ef03d2001c2a885a50c1e182c4ef907a8aa338d427b80dd091a47f411382c113be30c47778b55091e463204ec07d0b5202742d6407d81ba19b403e851b0aa2122c2d142e5803e0b922a8c66d00fa037428d85510b4710147ea91548aa3154430986670b49154615980dd0926) (ReplayFast.packedGroup 6 0x9c0b78665176a01fc35780231da618641ab8605098207a400385a5159248f4736885f0ae216aa2d2c665004635cc09288ad0d3616ac41584008927018c27b807d191619945648bc0856302ec2d28493017e194c8b987e10f1a229c18d8c21187230bc1588c4a8b4b018c332861321b2169205fcb57063602fa249c0230fae229c5aa80270c8a105c3f0849311b629fc8dc47d7819a03448b3449380c6124c46d865322e613dc03e8665196a1f5c5e04cb580c6124c645c6650fae4ab431e90ff0b56007c4158f4097132e2418f831916052e265c4831b16092ebe43e8baf0b59229e45380271e9a322c59bccad16c60c6c59b4cad863e0c645ee4c8b914e009c7a688b7017617842f28d3e914f17ac03f8027091a018c3578ed30496181488b8c8b23a63e4401a822b114d322e31d82c318f747bc0364c2594622802608ce89179d01fe03f8537004e30449588c250bd6123462ec3a1239a11521dac6891ee62c440318e89076930968ab85bf182745a45654c119b7e01fa5fac5410a7e28f25dac02302de0b0c564805500d639142d5407f976a123c03f8bb500c6168c0138f4d2562018c714897923ee098e41b8262976b01fc01392b11e9a483c33c83ab00c64b6c5d982a90cda44bc1c786af0a3608942a587ee975f2c444ee918c816b02d45974b11a1fa2b4674687ea94df260c49e888112c127764ee8b0f0bba2c424eec5e10bca2fd205acbff110231ea03fc0b500c619b417f807e916f27045d7918d248a17d427b807d0a9a3a622d6ce7d21ba325a03fc063016a01fc568848f02ce32cc43f834104c641b4516824713b9051e1238a6e80ff02d40318341091e19344e0807f0bea16b203fc0b510fe41b403f848f117e0c140a38027211a2ed445b85db16aa12342a283a108aa490c7798e41058522de322841104c635fc0ad88b7247e2ccc7258c8a976b19145ee8b63223a17942e38c5480ff01fc05f4baf8c8a19344e087fe80ff01fc1238b569383018c4e0807296c72a5c2df8c06828f21fc05a80630682075c0a388db066641b47f287bb0b7e3f0445b4147816a123c45f806310960ad415b830d028e39045b185f5175d212e42582c2975f018c8498c5b138316fc41e417d8c0e16a205ac0b5138202d40be8ad11966194c43e84f70c8a0abc19992451f7e423a568d185238d270665989bf063616fc4f5417d80c627042df8a02816b304405a40bb94ee16fc5bb40b5804e2ed405a88db00c60aa405d8c5d18260d841ab8b5515a2048c329864510fa04ac95b82bd184a191420a925f02fa437c1998d7f04ca3d2c5d78e8482fb008c61080a302fa3d6c636cc390a0625aa62ec1ff15a32d54322841102b62b44612cbdd1afe2dba568c6451cc609ac610824715a216fc6784c1382de0b0a5dacbb518230c8c18e8bdc90972b244254bdd94da16fc5914bb591b61abc0138bb516aa123412582a90bea29fc5e1cc5b00c60ccc55285bf11f92ed646d865317692f06956863d243e43fa5dac06310fa13dc03e86651c7e361c87f4b6389ee01f43328e350b5529fe27b886691b7018c46d40bf80c629fc2df8b96816b1abc2f5848d049615141d080bf055218142118455004202d2542c063150a2f1a4fdd26116c6178468749cb93962f042a189fa9397150429f89f89393272c2a089c8976719946f846eb8dd6341256ecadd15ad2cde59b8b858b7e29ba5abc063161e16fc5354b43891a0e841fe40479cc2011a1dac06324de2f4203fc06317ea16fc5494027876a009c03f4b418a86298257ec6510ca62f7253dc5e70bbe2e124e6ccf5139a2f221dac027076927de29d8d2e939b2d5c63689f71849141657e8a9114f62a8c4fb8ab4804f009c4e685051ac52b668d88b470bc2331a54dc5f30e2d237e1cf82b513e914162828c0d15b1027e04f88df1e360f8c7944a8fa5d63c041ef909a950f42741ef8f029463150c29e8bc28a0b141401389cd8bd2466490780231acd22de59b8c97048e301a305cb37192e220460345bd86462cda282c5050b7a170c54790fd22d6182a282c50b0b7a26ca013c027181a1414013866d00c622dc2d191e2916f009c28289cd0cda00a4518864d22e61fac2e78a870a56170c45b4a8780c62a1c2e18c5d24a62eca543caad150e3f5c54d49cd8a0a009c031866d0b46478c03180270a0a168c33c83830cda00a45a086890a56170c45b89cc9683018c01385050b46193433c83830cda00a45da91730b861f843d38f890f1a206c5a185e11969168e907820d0cf2008c2b4866502de168c1a091150c8612a442f4add8a82274245bc323064229ba428c0730d491e1e96d85a88a0b009c90785e900c61914357850510a21e1c5d9824f168232b460781ed055e0ccc1238d5703ce1eb2428cc0d004d1e1e4288063004e17a490786af25b6141433c83830cda00a456e8df10c5e1a6429b85a90bea22dc3c34315855e0c5245bc8b71822316a3c3cbbd160e17843c34add80c6009c90792db049e15a4011866512a2304c0b7911b084612a400a86428a0b009c60685050b86009c907806303da1abc322824f150e2b745398a9b0666091c15781e71aae14dc3f74e898a822802282c5c30a0a0a945dac0270cf20e0c0318bb5004e19e41c1866d005236fc57986531d1226fc43e85e114ed26fe18e831b137d3a2653689c3153a)) (q (ReplayFast.packedGroup 6 0x2cbe0168b2e800b03bc00247cd966e1f325b1c34b16cd2d762b8917c96af0de482e4b3b820a3bd259bc56b1dad1e963228fc88f371a3c7af47818cb61e6a163c08b058d186e30d87808017017400541a983521e92598c28d1d4d2cbe00f8d768f6f14fc3db4b2d9af2326a592d1f30925090e8d7824322452c6e79885dd14be3f0473d4b15a13242841e690b0941f283c18e9016941f283c18d89e295f32be4191831b14352bf618e89d895f32c9c18e89ee95870c7c18c893a95272a4c597831b17fd2a4e18f8319163525864b083210632247a542c921064624f253fcd8b144d29ee18c8c4e92c3248418e8960949b289c18e8c04940b293433787df0e7a1f845c4848f0d12158c0948a7f140a0c6c5ff8a7b180128163228a05166244c458a4a7f891e2934094866f0fbe1cf43f08b890d120c7c18c8a05163a29ee24c925694df17bc2c44a6d94da28841918b2c94db0c7c19089e092cf259c59d83231459259e18f832113dd13ee61784fb0a12259a535c91f0a062842526c6510ca6476c18c8b909497292c605831d1459292e1908319143502c601080b100ae3eda524c1c9121528fe1c790b6946b1b6402b83ba8efb1df496144af8a3e42da1b9c6450ac634642578372942f14f481d4527a24e3422188d18f17d50c3e322866f0fc21d249418311061e149c1238b0a940b2cbc58d8b5d1d62250a4f5cf6913d6449c123918a93d734241238c2e93a70ccc6bd49c198e631c24dfc027231d25460138e7085631994158470388061c0c1fe4945937e270c1918a6c91e323c450b8323164523c618d831d13d521064208a170642301a427c94b063625b2420c319063a28a2415cbb3242a485a406c54d1f191e1e2fb9022829b053467b81b306cd127624e854f1d3519762878e8e8b1708542c546078bde20322dec53d199d0f262de83c9147d16e62dc8a4d0a7e29022dcc5410a86335a1d2c9d30a862b321cac31d1afd08ae5ed850312b9009e03f82a5004e213c03f407d874e482a013c07d0252018c013807f00fa0e5430382a51492082411585ed249227041a083a523de075c77c8fe5207a08e43dd43a580c601fc1528a4a872b0a94031866d241a0a7c1ca878725450e5632086351bc63902107c1c920f101f603e8027041e01fc2468da7074a0e5415280630cda008c8f592a30b6308248c0407d80fe0a9403e865d00fe28d4420882b0b620c644a28a0511e2177c57c85b91a9101f6107807f181a0a94524820900c6008c186807d12a24602525c66d05fd2926031866d02de4a8a427c84f146b018c33689ec841f01fc031866d1432083a4f6c2ff2295083e1078a3500fb018c33682ff00fa146c4f64a35854a01fa107c07f00c619b41078a19a29627ce15282fe841f213c03f80630cda19940b782a505fe0b0c6c3820f21fe04b471f811109ee13d42a689c10d9127b603189c11c2d2736561831f06322c9205fc0bf10f925e65dc8c0891532fd4454494580c621f431186530c9e2f4c542912517e51a6e3278afc80ff1a6c03f85e9004e008c09291ff041a334c01991f2926f256c2848bce91cf3b3c69748db8c7e0ad415b88b79b72388a2d8c8b7154216c455148b78b7e16e462948ad926e339a454c9f3149116f61e48a4a880f101c2de8a28908b17ac246854518b920ae51a85b10b7e2ad2286c5e901b24664454407f8d36009c03f80d90ada17a46c843b5876a27b418e8b24876b0c8c18d8a1884c72ddc2f08d3e817f29ec4e6407f817e123c031807f004e0ed4420882b0a1a40e48fb82631f72323a415c063017e01fc41b848f0c9a009c322848d207247dc20b875b10061a9441585b9191e1f445bc482b95e217dc57943b5817e123c01383b5108a143481c807f00c646346378b11105616e453d8bc88a1b14349218d8e908b02fc013848d2072356a415c6450a0a01cc5498d4f14d50ed605f848f00c619341da8bae873321144d940bf817e01fc47340bf80c601fc01380bf0d3617a400783990a961f021ccc637081e388c1cc91ef0546005234dc07f109d112e0198021025902fe03f86af004e17ac24686191e420aa42fa8475089614dc05f8d8f0746490c22640bf98b602fc34d88da817f02fc1998cb306462f7234dcbc3231902ee18d8c0480ff01fc09480ba8c0b199428782b1894238fa05dc0bb004e3d3434d40bb856247f403f8027017601f427b82b10a6e018c24683fd115a20ac1a08605222a1832456c5eb0cca008c35791190fae3e3427881c1227d229e53789548c1714fc5d04385978a14fc5e7434f870a2b5a05dc2b10c16270434487c50fc21fac3a485cf069e018c5b180bb17522204648482ba1b23f82305c60b0d3747f4158460b8046018c03f87d70d5e0ac429b80270cda17ac125911922c218148b381d10f82182c28d80fd0449182e31785ab0b4a0c348d480351f2116963968367038613d22d1c31b1279046e320811a89270b0c09291ea85630ac44538063092647dc2d285a312f2251418f82628b4b2cdc45b44938562229c03f80270046124c5aa88db0ca645cc43e87e1195a1d245b1860b06362e12260c1c3037e13b2158c07f004e008c15884938cf2483c1cc91f28563229c013866d00461f5c24982b10982146c43344c180c6009c03f8665176a1a6c34782c100c605bc01185a51ae613047f0469b80c6) (q (ReplayFast.packedGroup 6 0x25ea188c0ab0102194c00b84f7004e0c4433887e10f621d2419384a102520dcc3a283830763346c4b64373873a194c0138b5506e6463a1cec321063e2472193c01701560c4409480270ca60c9a1b9c6710fc61f843228347868e4c9429e8992868f24ac97b8924862302ac040893d12fe4a1c49840ab8102005c01385030a160c44055805f004e13dc61c813323ee30541d386b31d4614dc5b1918e8197032c5284311802e04a43298027015619c43f585cf0fc2142c281808106e60c445a2834714650c46013870f16aa0e74203915706210e7632986710fc234641c18e690a6e232c8c7832113d10dce00b8b6b2536294446580cb8a7a345a055c0170a16140c0408653004e191433887e118be3204387812918d229fc9928a26810319b4065808105fe02aa040c3730102032c00b8027125a0e642ee897d0642463c2a0899a86e719b41b982111af2297c1cf83b123d64a8a1b9c0810196194c00b84f7004e25f419384a1125a0c841b98f37231d0dce29b91ab13650dbe9928994864f4a6c2ee892d064240ec29e89a88103005c28480cb010231d42848a4706420724013832f0f69020600b850b0a06032c32980270c8a020402f86710fc20c9c1088b67061e327423c8a32864f194c33887eb0b9e0c9c5248a32864f194c1b78c390e1e409c8c7853722ae46847344081802e142c28180cb0ca6009c640808118bd0c3e1d38a5e81031c3c8b78c690bbe0202155c99109fe261a109c92909fe248a065c0cb0ca6009c33887e10f8e19b400b84f702520e3c10983990bba158c68c9113070607fc1218995071a266a109c21117864a8a065c0cb004e005c02f80170a1204a461740cb802e009c06581292592205c4bb8653117a1f843e382ab042625fa155c5dd0ac63464889838d070607fc1218974819719b400b84f7025226149648509116a032c1098c768197194c01386710fc219142b18bff2586368c6c18e13092e203463c405f8ca619c43ef873d06320abc19382d102a61ed200bc01717de032c588805e8197005c53d805f9922005e00b895b004e0dcc33a87eb0b9e0aac02f87d1143e059a02fc027002e017c15583731722276406588e48557017c00b866d05fe2a34336830f0bc227742ef8b09055600a2187c0270cda0c3c0948b891b1a00a41558384861f009c187839d17d50c3e0138b0f0ac640640ff8b8916060b0c6c680cb055a1934187439d8bc2361202fc02706e6017c00b866d05fe075c7f881c914010dce00b8ba880bf19b44f6802700be005c09483730bba2faa1b9cbeb0cea1f843e387b10ac6406468d81ff0706090c1c28d8d06322e3c3f88b8c80bf005c33682ff004e21ec33a805f0fc22eac3c681290fea2c945d18383073a182c25d405f8ac6177433a90190fc207fc3d887c70252346c5d183831fe6017a1a3c1c91971051e2b483468237148495640bf8c6a148408d4017828e009c00b86530cde0c845684017817e051c33682ff002e02ac01386530cde1fac2e78710828f009c33682ff002e02fc28280ab028d08fe10d8db0828f19b417f8373028e25f4329866f15621f9c3938b350bc20c8c62f8071047e45bc6c6423f96ce0eb40ff8679047e086c64741478cda123c0a383ad0cf2059c75d45058cda0bfc00b80bf0156009c282866d05fe194c33787eb0b9e1f840eb8ff10dee1c440e489491336178435e4711868627a237bc7bb0cda0bfc03e92b11cce1dbc6da4505802e19b417f80bf0156009c0eb8ff10f76141451386530cde1f8453f8b3518ea1784768450580fa4ac442282151cce02f43b78f630dee2ce2055cd7904221fd416188df0155051e8b78a210bbe363205fc0170cda00a433682ff002e0aac09489ed0ca618940f6820d004e42dc83b851b1056399c82581470a0a1dbc05f42ab966e0aac59240bf939a2b1c05f45058f0e14120a3cc990436051c54b46258bd219b417f888685a70abc16940ab9b0e02ac38843738a4242da126cda7032222ea00bc0170cda0bfc0138341107a422a00bc0170bba009c12690fd0fd6173c8ec931f231e0dbe1908a14849b005c2ee8653004e4c74040ca4d2075005e33680270ca6020488881ff254618ec31a8641049a3ddc8ca90fd0fc219142b182ad25060dbc094878d0fbe177438984cf002e0dcc4098625231e0c6458f4017a1fa1f843e38793004e194c8ca9111008a158c2ee8a93137e005c6174713804e177433682ff0a36281483989eb231d093633680270ca644440ff92a3056e18fc31a864105fe46541c1812921fa1f843e38bb907ce124c85b851b1f6248b2040c653004e19bc04087e10f621d243c680271c7604a405a8813247d0206013866d05fe194c09485630bba19bc3f087b10f8e38ec68d81ff07064a8c12182ad056a3bbc0408193049a25f41a086530cde1f7c39e87130efa39541998bfc8e270b3c1688e9d1df109365568e551555043e12385f71c35017e1218ba0802f43f43ef873d0fc21d243298645055e4bc4389824d1b46017c0878016978718d408d496d9296387c4b647378e6e0f4c7834bb98bba2ee25d7cd790be22eba5e0c5e10bbe2c225dcd1110ac646545dac1ff0706090a5d7c12523fd084e08f821297230c8418f89d8970b07244ca4b678faa00e47024b2d984e2c9a52fc12302562cb248bca5f1f823232380c701122d) (ReplayFast.packedGroup 6 0x47417e86df023a0bf428f811d00a21ddc38882fd1ca2154c28f8cb10e26436c81587351e751dbe57c911111e11c4638887398bd215b42c647118bd216342b589f48cff0c8c738411d9b92047230ac6df216d109e38090b684ff09fc76d411d854a014408e88c1058618ec13384270992237c265867f091313bc38f869c884f04741618051118218fc32084270cfe133436f86970b1a0a0a213c4370a3d047602886af084e147c36f82251e1a0a9408e928509961fba08ec051084e147c36f8225054a0474095867900d6104c1414427a26e1abc15280511b3218bc31889110256132426380bd1c461a645048e530c2a027c6cc862f1222183439c40b5813e1c4455c80b51b5e12242138bba8e7345041518cb110b63d84651411d8e7204ac15f820d023a39d43b7411d9162457431984a5023a03546a9476f9b5627d236fc6df20211ce686787010e261b7c7284713a02232c42a990f48dbf477c4534677a08e05547c245cd91aa1c4a132cf7b1f0609947a244bf897e16542cb90a2897f41042c9904c891339fc44e8e0c88830aa4042427fa0820f6482240519b92014413f8361088217a4443427f854a09fc220c051086e2304244427f80a210dc28e91e3044a230435785e90b1e103c3f7856b0a6e1fec6fa84410d3a09fc661807f097b402479e81511f5d12268f1851d09de1a74112871f0b9a394221bc2fd265a36621a4c0571d69096602b844b0771088e02b83b880a3093c1608050820b0bdc277405180a212f411182a50a32433c8f1822506ba041410a84bf05d619dc34e8bbf00fe42da082c84b05660b1a028c2a50a32433c8f180510bd217ac42583b3069101461118105097a0a9428c90cf23c6089435786990dbe037c0da82e904b2110421b8215265612fc4a986771ca22a0c0288bbc886f478c425834985660a0a188c63510950b1e34e84ee84ff263c03f898d124624fc4c783230621088e35782c100aa12f415282bf025a044c08b802b06ce45649218519244a04e416391a3044609fc34e89331316263c3b7895684ff0aa4335827e84471abc1608367057e490c02a812d0056045c08984bd058e468c28c84f9027216a41a48613258a088a163c2a510961abc28c84f9044a12f409c8367067a25a48b388b11c464b0424492c50aa6088e34e822312450a0e72884ee84ff1b3c8f182250e3e09fc7288abf00a2330213fc4410e7102d605a8437050609fc7808efd1d7a3c2474a8eed1df603cc2cb836b033e3d22141ceb91dc23b7c7758e811d223b64772836b08be164c141819f058d10de11c90411fbe413481f904501de117c2c9876a816b17ac72f921d1061014638f861300a2397c6d782390169014621b80508b9b11041d9428780aa07bc3218ecb0ad6085a13fc27f050e3bda213c44d0b9a109c65042c9a1123e5c164904892031a6c3d548e5a4fa0ee2465c45503d122ee51c8323127512f66fa82b30f69104e159866705da0cf415986670979027e04f8412916b0fcc6be477785ee1dda43dcd290a9e34e2406ca8f10f5049e093880d1c4a3c02453c9b90a0234922e6d0b3214a173483847178bde1c5a43dcf0721620f6485047138e264252422c9b9102f04d45f8480d9c2a0f3477d47f581c649621a4c1c306921d523e6c64716d91ed6161805503b91e1e1d382c124251d16851904d0b2e42f2389cf0307a64272388cb1719451bde1c683728d6727dc67445bd8a76150c52a422b8d1208ac2de8a368c17278c2a18b4e8c0f181c2a1853b13cd181e4f0853d16a1141698d8c1f0a7a283227dc53d0a7628ea258c9d10a7a2b9a251c96f1c8a3f4223cc97d0a1231d21d8ca010a7a2f8a1cecd090a7e33aa1b9c7b10f1a15ec31384b886df025c049827a868f360c2e390de864f158c68c8bb51c750c462f08d8c8457177c522405f80be0c6471942139a0a14e469640bb8bbe2c6205aceff1e121734776407581e201d2055cc7f1381020659b911b0f99017e05d8b34802f017c5f7805f136e005c02f80810ca6009c33887eb0b9e3cc44858a628103017c6484017802e142402f81291a11017e02f895b00be005c49b80ab002e017c27b802701022ea405a8133140230945e283210bbe084a05ac50317b1020605580170a16140c02f84f7004e2ea405a8beb140202042ee83210a6e084e81d864f05622fb205ac50313fa02d429e8bd6816b0c8411585dd1ce102ae00b805f025224da040cbeb17b22edc2ee86051cd24a945f6405f80be02043298027016a19c43ef87eb2206173c10980ab062211b43e843119f4e17d42fb9217129902ae00b808100be02d432980270ce21f843a487b101560c4418f85e1231e12c41d84311804e252c5618ef081570204055805f016a194c01386710fc21d244a18e1f12c9084e05a8653004e19c43f087490156020400b866d1202387c27d40b580be020401388bd0fc21d24453405f804e02d400b80ab0a12017c61740b5802e142405580810ca6009c33887e10e9202d2055c0810ca6005c27b80270c8a02ac1888129064e0e7433887e1042604cc1b7892c855717842ef89408427194c01386710fc20e7427b8645068e084c992860705550d1e32980270ce21f843f1839d09ee19141d389490bc2463c29b84cd022e128c1a3803922363f4a193c129015602043298027127a248454285e1142e)))) (q (q (ReplayFast.packedGroup 6 0x2df441d8315040a1a6a03fc07f13174a6c10289859292140c5b5497b95c2140c49a4977917624724bac02711e2455c6c6496da56e3db24b2cfdd1f02054476a4901871a337241dc36322ae20ea132c21b04c90c561b1831514f922de08384948f5f1efc45b431595da275c29e8aed1602275c5728a95154e0c54569476fa412179c2f08e2d19c902d63b78b7c80ff01fc94d87a11c761ebc24080b512d625244ca8d75135102d605a850316d630e46ba8d168f43348c28189b68d372d54359869b06c62df441d876f9a4a31446998d4714ca1e84676469b96aa1a6c03f876f12011ace8bc86b322ad254e685838d19d925360958f5a928739146f94845908a3492462cd1d026a26c22e5c5cb1167250c64945cb918a10842e58c5114ca324c699816325e22fc239bd0a121321cdc58a48778c9231da320c641195d20ee6798d4d18ae29a45fb8d3917060c546944723923620ec459887711a61c8c47d494386420c6450e422b8c8a1eac33785b9125e1f843f1822a92830e7c4fa44ab8db212aa49ec51b147d24c6195916e8fa7048c09580370db21f4a495c6210729167e2b0859e925324a42a0853d16bd24a64f1853913cd24960e489e89243072453241a9821606a2260c4c114c91c5e59f8ce08b4b169438b8b3c91d7191c98647178b4a1c5a1d0c5eb091a0e8447548e5999a32942068cba91ab0c6420b875b23b11ace86b86b29197232c0ab81531d2d232e75f81551ee9221e1cb89f48ff7132412c47d382563a82249c51d09251f06290885921a1110675e84411fcd1dde56385f70739165668a85f71a25164e2ca859320a11cce13d81970d311a9632c86a51d5a2012377cb9906661bbc6004717864227c22ebc5d7193e179c5a346418c8234441c3838b19e519061c4838b19b117be2f28d048b63191c324899c8b4b0c8c18f8a2e898307246494493a3c6421a220c3d31fd1109e31f864111be1c4a1cac6471f990d7670483fe850f39742a085391255046e28783970805041662a831b170102d62818cda80a3110408d80b50252014417d835c80a3046c05a8051233a00a2028c11b054a230447f83950d5e02d408d811f00a219a415988ff118204142138d6100d60a1c244c4e105e1109e08d80510cd223fc15980b5020a04a408f88c110b2148403582871a4e109a1cac02d042d0d7629085ee82370a9408d41478b62124a08dc0b5020a014408d81470051046e05a810500a2046c1ae812511ca051c29088d487034954653435d825202d208dc0b5020a014409482c3023e190431a8d99023502d6082806d016902fe348868f000e445446540b5820a01440a382a500a202fc47f88c1016a041433482b306ba128409181ef050e00e410b4363958a356450e41e994d234e462b839517ed02fe0828363017e0afc02882a90d5e14840f4855706ce13048e840bf80a202fc1614363a27a02d605a810500a2051e3308d98816b1abc0828051054a0aa405a88c111fe0acc334814706bb14843da8e351d69051e33482b30942048c0f78287042e035c2f48147092a3c8205ac2a90d5e041405a80e11b261fd405a41e98a421ed427640b5854a099c05a810500a207a415282a10552039439686af06ce148469584ec83d3014415282a104ce0aa40728521098102d63578105016a03848a8910e816b041415282a10552099c072872d00a20d8c35780b506ce34ac2768929098e1fbc24440b5854a0a84154826701ca0d8c0f4835d020a0a94396927300a2128497f86af0b4a130431a86310cca24a426382c307021f04306827101690d8e15482e903aa0ba4357910f020b0d8c08282fd060617be094885904490d8e0828363098b152487d4363820a0d8c17e802886c70414163810512420bf4181c1290a41041617e82f700a20d5c08286390c5e001c1b183f30606381c31b868f05821632181c00702ca13bc21d91150fa611d4181443b8442081c1e8816087e74ab401987a286c73ec401982a2820b0bf417b8051020a0fcc262843b06c6457c2f7852112490d8e1b181050e2e0fca21dc43d08751c5e7868258898b110c75443f3820a0d8c3bb82fd00a20fcc0408b370e2e417c99584a90a42490c3188e350f4611347048f6a8913027c27743f3924204141b182fd07e504162448887020a0bf43fd85850e66131429047fb910e122408283630ff524a626492c08ff7103c3f7856b098a1fea443c2c124160416244810509920eca082c887013e0bf4082488789120bf438f84c70a411226160848905ee01442f48886924b0b04443c8870b11122617e82f712420ecc2658488924708145a6492185fa0bdc46ac3db09dd22d651e8a4113c2290c94389f8916318fc38848a780b223921ecd00507b2400a1f9cf0d0a410f6e72883f307b622d2443c63d0c6238fa418c03307711c4e26686970b191c462f4858c80a33724028411d8ad222c2028c0510506433c08e44138a8e15241d942c782520eca08ec051058e04a40288029023a1abc8f183b3044a45b2163c11d00a2151c2a480290765047608e8051050704a428c411d80a20474867812923c60a9414180291ca213bc86791e31bf2104c213428380a2433c09491e300522304141411d85ee014486780290252478c14140519b92047417b86af05fa147c36f822500a21fbc4d082c680a30144265811d0582) (q (ReplayFast.packedGroup 6 0x6a645e87e10f6236943a4838d053205e415b82d1070a14e44ca8c211b0623cc46c92e30666240423581a885a322f43f0903718410ade2848994856b2d84336882f0c9a39545a942ab856a045c45682ab16aa39c418d8c228557045c2f382ab1ce10ad608b8b76826f045c09b8a7114e622f43f0838d0a7e0dca03fc66d04ce04a403f42ab8636312a14cc66d00fd09960a1829883d3013c0f4425f8c6e163212eccc50b1108ae6208e2d185d07f63778715077e107208bc09d1af202d408b41638cd2190c27882d9000d045e04e82a50cda07f45b38d8f05ca005c096811702c6027417281fd16ce0a9409685f1241e363c013858f117a1f843c68117002e19b41c1839b1b7e376425d92c7045507f604e85f105ca082c77781e9a6322e94067825e82c713dc6ec91e2816b02d4207409d813a482a05ac56b0ada460204ec09d0cda02d44608125023e00a48538b9b0f5d02d604e80b5002e01441d5811f0f7e103a04ed20f241602740b188c103d219b401383ab074607f427b840f071e04b4088913b0a9a22f463e87df0eee440c23c8565109202ea0fec09d004e058c46081e907460e0c247864d0cde1f843c681fc8457238c33a87e7093e193463c8f19186a30ac607859d18650276905809d02c607a433692c1075e04b408b85211bb107f6115876f241238b45a885df16e902760b188c1091e19b41c181e9004e14748f18d8704ba075c33a87df22061f843c685531b7e39c425d92c7013a401c84085c71e6107a601388bd0fd6173c0b188c1091e2d9c0fe81e91ce107f65b391f683d345bc0f487d10c0d07a6498850482c702d4336807f002e363c02840b584ce005a03fc07f016a009c00b864d02c6014445e87df0e7a07a41328843055607f41998d83055e19947098901059e17d42a6812f043216bc27a42ab917a1f843d882ab141e0ad458c87f10a1224ea15ac3231b4a0e3450642ab917a1f843d880510c0a0ed44558b2084cb07a43268b5520761414612864d207614dc45e87e10e921ec4199927f1c261494497860721e636941c18e691a0507a632688f122ae2d5481d4163928a058c01380bc82c70144342853713920e9473483830c0a36b444941379fb204da05ec64d117a40ec3f081371b82178c53840b580fe189405a8163017a009c0f491f703fa39c44e58d65079107f64218d65076907a632680270ce21f9c24f87e100fe189405a8163017a191405d9039082e210c57c823f0769058e02886650ad238e42c5868f1d6902ee5968c27017502f64e48945004e193432286711ce21f8490592090706389c28482aa816b014425083a70246143c3028713084e18c40fe407f80fe02f45ad836302c6314203fc0bd03d201fc05a834105fe2ec446d849283d301fc31f88df0e2104de53c85e7159902f605e816f00fd02f603f80bd056a0adc0a5822f057a193409b81e90d12210c4788945076a435c10d898b040a3e144bb81351aca2c720f4c64d0d6640ec43e929b0b7e25ea09bcfd925363f644ef8136817b01fc31280b591b6014203fc07f016a0b445278363003a02f408881e90222007405e803104ba483c117826515e90b4e483823b046e3b9a168c0b500fe007495182d1018e014428d870285a3009c326840f0d5e18dc3f7920b0a6e0e0c1c7866f0fc21e3425d8a0f2412188a05ac12300ff01fc05a82d1149e0d8c97f814b241e07a65ad81e9071e1e9421083150d8e0b4a18ad163077a194469442d3934633ec4e98bd485a302d403f864d025a4a8c028858b004e0b442dc89c9115234648798e570c150b4601386710fc22d5481d8a0f11e2251437b88b4816b052c97f80b505a60d8c5ad816303d32e7450e897118ae30fc5948c29154e04d410280a31e85058e8bc816314d229745038a531486191c1998c8282c74a7c0b18647082a1cf40f48be1093a2fa20f4c2af066635fc46282d082c707a45fb8d3910f6187419981630a650b4e05a92a305864bfc0138b550c9a19c43ef8797062a210c478894515f222d416990f311920abc199891d11a2279218ac6710fc21d2481d8c250c0e141486f833306ae23e2169c2d314d60c8c49d850316390b4e34482d311760c8c58f8ee316390b4e48f8a111dc6284a05ac07f254601443c382c280ff172c169897b00fe02d46a042d396aa0c543268465004e19bc3ef873d12ea1a6c16945cb8cd607f42e580511b0e146c0968db90092100a2e5c5530682005c5c38bb1216a39242e541fd82564a8c3df8051074e16343478643001e129443f81fc939b047c15982092302217c1be91228acb009c02f85651b19270636c8750937f2dec2ee8b76936307dc3df80d5045924e60498eee85570aac49c46b39826455c35982050c0d15968718564890f121c20249a1825a1ed408b8298930b26145be497b92f62bd2320c641212909ae18f826b24e21f423a8c1ef0ea111964bd8a9f14ee11948f3486da04a21b24cec50912d5240632982af1ad5210e421831b15f91eae10d8c448f1f0c6419089c28ca3240467d46238c8a102c3d5878f0c46194432984b5179522d645a8323063a2c624c9c2050729263e1178e6723f12116422892c931b0b0c10489f4908b140c528483b841a1eba132cb7d17e23514422826485a725245bc8b6b161a0b4c590469b804e19bc3f087b1040a22ac71d8d42862b) (ReplayFast.packedGroup 6 0xd418681e504421e5c05f42218042020c01a8787061a079431b862f23a609cc0b281e704421c5418585ab0b2e0a941ac824716911e5e31b862f043216aa3c3c02101060582080c051068102fe5c58a9904363062041cddb0106034408091a5017d1dde02880168edf01445cf475d8cb20b3c959917a8e8f084408b47358bba330238dc2f9035d072e19981ca8ba70ccc2e947118cbe467437b4703804e396a37bc6ab035e19f2349cc6506563072340c5e91ee20a8a335c32b18290f661ec8ec88ccb28040518b0c8ca3014417f4625999617dc66645d78cd23cba295c10101f9146636c8eca89d30c7c88e44e7837e45da228c093013211421e8ceff1e0a14b4755415580c604da0a9c15302aa3b22169c2d307a20fac76144338c8e179c3d885ff082e3694219826e88cf0d040034133826635043878cc315ea17044dc8dc900e2014409481d71926248476444538cca38fa1f3c4e709d207ba1edc6610d010a6e3559224850748148fa84dd08ce208c42641fd91963e7a0f9cf9d15fd06be02882ff03e6197c0d786370682001c79385ab08ea0a6c93b8422835f06bc14181fc835f07cc02882ff07b6006c015812d04a6131c0d743db857a014417f81f30cbe07f428c81230256250a169cff707be3b020fec05105fe094c0f9c05103e637241a0816503fa088214bc3e7173507ce1608297025237240f982d3052e131c38f41f385a607cc32887fb013d0b4e169829707b6104e265871e87b70f6c0f942d38d3a07ca14bc1f300a20bfc32882d3249e37241d9829685a707cc3288dc904b20a5a163cdc907b50a5e28c83da83e707cc02882ff0d560a5c40486511bea3724163924f082613e428c85531962003c8328702858f37240f980510ca2096434941f380a20bfc35582971012132c328805105fe1aac14b88091962154c2a381d7153617b46e4812b263207cc33587bb05a640bc79f823520d10a5e14b865100a20bfc229924f058d114e028852b1962114a14bc05105fe18943288283168a014428c89110bae3d6437b8c5f197a28cc65f82971311189631281291b92014432886928e072aec4998a83157a354409a84fd1f491896328805105fe37d46e48b450c4a361c11784f90f4e1c0c56085e50ded1c0e0eb8f6d0efe245c2da8cbe8c4b24442eb8f590aa632c40eb86f70c4a19aa37bcac1138e2a0c55487bb0c8e41e2349c4f90a321a4a377c01d106116be2d78ab28d672a3409a8ae08d371a5433d469386821c5486890c1203e1cd47894625922e1894102881c8cd73fec7ed8ec70e6a4032328cd81257a014417f86ab0bd20b043fb4625927e255c93c89728c47033c38d461d9466072462f460b80b6018477e4607a082119c824426580aa08341328c1a890f13848da8487146a1c0a243d165225e121a2e5c2110e5d16f628a918684cb18f431b856b0cd2441c13280368b3719a42cd4533891a0e8c91e8d8e8a4b048c4a645058cce14921aec35d054a0cf402882b30cd20bb419d847305e223048f788ff042e28240f885050eb20a8c00a82b323e20ffa282c6af0a9217ac708435d856619a417888c123de014447f87b50a1e12841ae82a50dfe00d4299429d8cc60a742888680853b0bec331850484070acc14e820304121cba29ccad70a722b9a2dcc7f30c4e35ba2d7caad07162aa214ec2b3053a1676159872f024a047c0358e2a853b361c101c203053a249c715420385de0bb41019176867b0cf40a282ea8aa300c400e803325aa154428c459b857647b2128c145036e09443f2458b9bc20a8a2b2c33d10690c562ba8cd5071a0c5229ecd55263113ee2de84fa8a671e8c00a44fb89f6337a292d0d5022238aa284d1e518e9115608084548a0b0acc01580d302da30c21aec50f09420acc1618055110e36ec8a9907d225e0d72126c11f0499140e05e8016815f15240578e7689730fd485b40bd804e0ec409480bd0a060a9425c45038d5e014423c8937084e360a05ec3b102520ec4281807f03fe193433787e10f621e3471d80bd1a11140e2a490fb1b561f5c07e8160817b02f467544b98cda20bc45e87e123fa40dc23c449d858204e2249cf47132911e64ce8c2e88d717944c943b18762005a232d0cb0b36414a1d8c027054a22f43f087490c8e15d4232846b0762235c3a389be88d722f43f0931f0e8e2c82232c8bd0fc21d243268465076240dc4f443b1a62a0ed444083b088cb286c4ed90f31385109e2fa824a87930c7458f43b596de14f44f440a98dc202a21b9c11706e60e9467343af8d0e1b0a1d2c3a5022e0dcc03f9157004e0eba1d2c027074a0dcc08b85df14ce22f43f589bd0b9e287a1d7c8411ce10e9603f8117191a0dce1b987db074907a60f48f5e874b0dcc03f8a4c873b0e3425c437380fe0e741d2837300c639c48b785051f562e1451d43a5873a1774675439d8b7a0dcc2f1838980c639c21c2c543026d0dce03f8016869f280418e8b9485a308141684315871232aa168c0a31e9d0ae62da875c856f0acc5e142b584222eba155c7cf0d25060e18e8182853303cc44b41a985723d5a03fc2a500fd04de495903a817b14fc1c692d91ca901fe460802700fe06a414c834f022e02f409b831b153d0a660d4834f022e29e405e831b154106a613382ab056a06a415a864d21e60e7445e87e1056a193487990371869))) (q (ReplayFast.packedGroup 6 0x3adc7dd4119865a3b7207fc553209103b682086cd085a45c205bd2c5209101de2a280419c161c7a00cc61320990046020904d2096008c00c904500223f7c8f4903d0d42412459d82a1060d010600c8613208900660088fdf0082075c00c82a5240d010600c801103263f7a00ccf5100223f7c00c81b11f7606dc824904101da11ec13f80771f0a137405b9043008240fc76d8677099206d481e80e11c1603fc08c817b832a183208cc44b084503b6020903f01a7033402640b78852209200cc0771f0a3d440088fdf01a6006482386771db6453482583cb016e40f4147833e816f410426b8023016e0174076808b03560464824917f209a12fc4489233078d046682080ed01fe22648218429225103fe350904c803300447ef92a900223f7c1b280771f0a0334020903f1bda3b6c8f4903d035601747a880ed1c1607540bc818b11ea3eec08580192092117439d9033051609d412d401981da022c066904108b61cec819828b0032137c8269043051248ec60b40d380223f7c8f482ea80ef00447ef86bf00223f7c0d98077083d02a670580a880ef010481f80111fbe382c825802300ee02a61bc837b1b9501de02b91e905e5012e07681d28083033402083cb07ca021476d40419ea210c41c1847b00223f7c020807723d2012a03bc0111fbe02dc21880ed00ee0984054407780223f7c05b843101da01dc0bc80fe80ef00447ef80b71db610c4076847f0f0a10d4933807700223f7c8f4903d1db6016c045921b0336080414081ed1029012e81e8095012e02647dd9033089a0c2c44a40419ea2010400d801d0096404c8258579208210c402180111fbe0dac2348393097e1d9c8bf91f5209221e426e84cf1b9e3e1205bc45f08ba41348bf904880230334008806981fa3b6a020c0cd225d00460208069038e055c82383e72092383430380b7023200443da84c9207e00fc0df903d1f7602340d180ef00b60b0c921872d04e23d44130828102f61c12008c1bf01be034c82481a3022203bc7058179058604a40a584e109ca1464008414b8296146c33182ec802301a46d9903f207a3eec303904100b6382c26784e109ca065c7a891330021046605b8069038e055c82383e7008238340888e0b0426052433484e123e204647a88093009e1efc70582c304ee1bfa08cce0b022205248f884e10cd23eec82480ef007605ec7dd82c30232008c82541199c1607bc765885f06fe40fc1869042816f01a40e38157208e0f9c30380411c1a044407781b91bba3d44438811909c21d5c08880690076133c33480952082382c16181ef00aa318442f86ff207e36cc13086170e19010615980b71ea201a40e38e0d01de084c376875701be3eec0bd8fbb207a0afc80980411e2a40ca0cbcfbb207a00ec045904900b60c3438690432466219491c90330512379482640b78c7e18d403481c702ae411c1f390490346383408880ef00b60334705804f053206fc0dc8fbb056637d40cb80b7057e3ad43ea84c90a1e3df46d984ee832f181c82084cf011a40f402780931c1605e40cb801103f200dc1b48445078248cc91c82890c1a4132222c0cd079609fc6d9844524610046820808d20660a0439d88652542004c008923325f21aec1e0826104fe1b8c6d942998566084a0e9c6e1014d041e21880ff8dc2074a07cc88b0e31039e8de8fba81a3116c82040cd81fe03e4820829901a2033c06480cd1a563f7a066cf511db6041c822845b0a4e039c0668785060240fc23e84250852138e6fb90428603116c218847e8533412482080f91ea20a640818fde85330a6407f8eda85330a64083904508ba149c07380cd0f0a11f421284290862410c81f83770601033601d8069038e149c0839045019a0324705923324ce3b744478e0d0426411c0889177099e19a42708d4b06d23b2c3974299a09a040c7ef80610a4e041c82282990d6e1e143008527019a48cc1e38873099e138a14ccfdf0116041c8228527053116f60bd8fba8a4f0f2c083904504fe41041e68725207d14266e88fba89c745dc7c243e79c1a138c42e42a787ce217a109c41f1c190276109809d0a11084e15385bd0426149c123887484274a648ce82128a73447c45542138426230c45e87eb0b9e027428492cd0b79084e031919d1185027615382610a6e14e446086e50c76230c05e809d042518ee17e88a10c760b0a372c5eb23f914e68fe85eb0a711a2635682fd10c6366229cc53904261abc6df91fd00a20e8c37245398a6e14e446182fd18f6228229cc539054e19348798526849b123412642a79ed20a948fe82a711860a9c3c387a51b7e1e5c34286890c9a22f43f087b10f8e0c9c64846898b7a0a9c34487970d8722f419586c28f4b36fc15a87970d1232346a08c4b07320cac7004797804e230a3c3c2a716fa2c8459a8689065617ec58680630d8622f22fdc2c5002d0a9e7b482a70b7b462c61742a78a6e4ca4284832b05ca118c1a08165054e44ba231c2f922aa01b221dc66321a50bce88382f287b318dc108840e87af09c4460426b865609aa101c2f90cc6014440c8da90b7a080a1accf4d260907ce0f98afa861b0db421584630bf6029a139cdf51f5108861ec822107be0f5c76242219ffe0fc476141cf804e073a05fc021010602fc1108021006600d40c8843a8443040400340bf8042020c03680210106) (q (ReplayFast.packedGroup 6 0x3b6c001903f0022064c7ef80ef00261daa002cf852086000c81f80870796412c00290470016013c02480551ea23b6c004d013102a15e47104005800640fc0008087079600441fd8edb20821184004811910a630f47a88771102a4524002924280130004043904108c20fec76d904b0122000c81f83cb099e1374824846f001205e401291391fbd0096237803f2082008c02e8011019a03bc0cf8f87264e1dac36584bf00f617f42ad827d207a039419481bd02d23eea004c001010e4104001903f07f63b6c01f904b0796002436591f51efe004e30984be80173e140098f852086000c81f80870796004482088530eda1dc492691491d6e3eec00581790316063c7ef8f51008603ac012400b8022021c1e5904110a61dc48a48eb71f7601042bb40099db6004403c8edd102a490c7a840038002021c1e5801107ea0fdc8238edb2082000c7c284d70836410c08c88531ea21dc407d9149000b063c0cb40038002106c70580cd0082021c000904b004600147ef904107ee3b6c1fa90470796004482180030372002c0bc818f00123d44824811908de0b2a005c1b9002203ec7a88119099e134c1229048800701040888057025a382c0668041010e00048258023000a3f7c7dd819d2082410c23083f71db603bc1fa9047079600440bc8009209211bc0e080e504fa0b2c001400989a601dc0af40058222015c0d981dd021a1afc0ed866905661cbc3628c610db23b2c19d8486800302a4824800b207e41140088e0b001200147c280d100010016088810d0d7e208433482b3054e1cba000c005208e0004009c4d7208100060049041000206940734001800a411c82280870796004400080130d9600ec03a8eda80774aec004c005208e411404383cb002203347ef800904aa41047c284d708b6067c009878307a9004e8fa92050782004c09e4009a08a3f7c005903f00ae021c1e58edb001200ec02d8f50807703cc00880cd174a109421f904308b211f43c29267007a490c80940099db641147ef80a92092002c81f8087079605e401d80091ea100ee079801100763b74366924d014e305c21284e2801305e476d8005208e4114008818f1f760674149842f2082002426780b8815300148239045010e03340618179016e3e1412a8edb0152034c7ef40a9819a010405b8f850222030c005903f00ae0044705818b032a04340d986bf1f762084159872f0152318436281db13520eec1af852d087a410a069c3cb01f2057a05bc005208e1354097854d002202da061c005208e1534005903f00ae010400881dd1f0a135405bc4ed1349016e02080110aee16f4496400b800a411c822808707960044066805b2092117405b8fdf00163e1412a8edb05aa0fa436a8179086a03fc35c400b834603cc22e801109aa002c7dd810b206a1bec37c8179086a03fc23e400b8022044c06180ff02e211f40dd8785001640f490c8337027d030e0bc818f020e3d4205bc0cd01a6016c8248005208e411405b8f8509aa00440769040816f03340d98255016d016e02d8fdf2576033402d8fdf036e411405bcedb016e075202dc383000a021c066805b1f0a09541ff405b80b6030c76d405ba08a03cc04383cb00220b5436886d5085e10d46cd817901fe1212002d045019a016c002806881db405443c4005800a3f7c07680f681ff03342128431174a3d4207bc011207e0b5436a843501e6021c1e580cd01ee3d445d28425090903de00882d50daa10d407983cb06024102076c011000a40fc16a86d1085e3f7c07981790e563d440c78fbb033a0732002cfdf01e6021c020801107f23b6c82080ed02f200147c2811125e641240d18935039a205421782bf0012133c273814a800b021c82083f9000a3b6a076c08720820fe476d80571fbe010409681111f0a001600284cf09ba03fa02dd045010e0f2c0208011019a016c81f805707f23b6c82080ed0aae04b40ee904902123e1426e910d109903b68258023208a3b6c078801102f2064c7a8803b1dba1b3492680a7182e10948218377164a377a02dc05b25763b6a02dc011019a016c07882d50d96481405b855703aa41240d981b1036a11747c28fbb207a0cd4369833112d502de0088179032602da069cfbb031605aa043c0410536021a05bc72b1ea1021e04380410a41021e823804110b20f6c823804109f101de8df885280830044020904500ee411c05b8989019a0f841f7903f010e3b6a05cc4d309ae412442e8f84816f01dc020840500ee010406983fc80ef010482284ad019a132481f80b900ee109403480b7002200fc07682d48173010482284c9207e02dc0088988816f0f34820407780ee132481f8041208a0044066850f132210c47a88129174901de264903f008241142568011099e01dc1e5904106d602e40618edb007e02dc16a40c3819a03f205cc4c9207e03342188f5101ee013c5d28fdf02f2063c7dd80b9225e3b6a05cc19d01e6004406182d480ef4104264903f098e010482283cd00ed02de70e86cc80ef00440668e0b130e147c2188f51009e4ca405c40418022033403b8041207e06fc821836d016e420c0e383fb1b6626220e3d049208212b40089047079e0d3205bc041037e410c05b83cb207e0db425684cf1cd2111c7a8804308560e443b391f510a6410205bc0110aa602da0dfc0771cdd01062658040832f) (ReplayFast.packedGroup 6 0x141c06b8c210fe203fc6274109821203b2086cc15153e25ac0388051180a312c2e08c510a1619d43f4810d0dfa04a47998158823304a450a410d8c9a312c00c9321189d03de0288c05153e305417c80f7025225ac0eb8f3300e2372475e40f785f2305454f8c4b0b8200641c5909905f2198c159872500da35c2076c96b172a1aac626810d18963acc61c8135153e16d407690e101ed03b661c8c4d172a30541df80ec821b1aac6268b9505563acc60a8c39077e2a7c0078e8281af2e542818c5101ae30540868c051882494461c8eaf003212644b584fd0a9e49ea086ca9f172a08cc17e8c4d020f003c01240d7953e170462783cb172a140c6288c41020e4c7c06b8019093603846ca40d780a2301406b8c4d0213415c3884107953e170462785dd025200642b181070f621f1c980857b0afa1f0c590838303fe090c61041078a0631445ca87bd01fe3084927823f189a08cc41b83411c9903fe3de8b9501de313432d821b1ba6167a077c50318a2158c00c825309ee03bc0528c1524a230e207cc01718a103de1558c4b0a2a2a7c5ca82530f52313410d85b5106e0d0482981a11f4503ce28890ba81df094c00c838b12d608cc54f80710b8220dc1a090c31bda3c5a076c13504e503ae626896b153e30e42f48c1519fa20fa074c6ab0cc219f417c9251182a2a7c4b58071049e2e540738c4d1cce3ba2073c5e91d3d0386283896a81af02b462740d38f6238ec62740d180e225aa066d0031ffa0f4c76440c3902e3492060c425074902e60948372816f0ae422b8e30815b17dc11f88071f4d02a60e4852e814f24642fb891a8143416430c4087848e09aa03ec5e11ce101ee32a8dfc80f315ac2c6405b8a86179c2054053897e4072026c081077101260138160804b086c0004019809a2f3c02d8053003200940244069931e000202dc0490466006663a80190eb64b34617401998ea00646828647013a30bc18c8f35082d006600c8b61042200645b085ed179e38e4029800f009200645b085ed0d561fdc9058c7515ae0ad44cd8ded148e075c0e4877f1fc501368ce804980923414685803d0a05012668580190e8e2d8201ecd0b007a31d40318c2f00921b0a01ec019054a2d82008c5670bee004200cc04d18ea027456b805b1a0a179410280191a1602f403481548033016c6828ad7009a31d411982fd00a2341c44d85b50cc6006401e8bce80b7013463a805b05f62f3c1198053004b003c012405b809a31d4685805b00c601de028807585ee002449e405b80b6342c326804d18ea02740288f4d19a2179c013903b00d30c6c617405b95ae342c5e78d071aca30ba026c04d179e30bc43a82471a1101360268d08809f0274738404d863e02742f0919d12a2342a024c319185d010e18f8041865e37f201ec6310cbe014c02085ef0079010667c8cd10bce014c01ece19013a00948858c74804b0bf400040198cbe003a008c5e1048e0abc2e9400980322ecc009800900da09941e5801917660094000801101ae035400c8bb30c11009604c80232156024c7b18097122a397c30983c3085242c200cc0130012133c1e581eb0032164441582c50c16009404a8097012602640118f631e0e41dc85590a11f9603a47bf84610ee248cc8a481411f320b9c845803b834e2192012c0190ad2004c0f5882b001201b460d4019802600247338d5301aa01b413240138012482c207920f0bd20eac0098019004a205412e8143136100960099251022e483c6a2840f0c6e18f400487d9004a035406b891b0c1217dc3fe4025a41e103c31e86370fb2006492881171a8a002490583ab002618c431f87bf02860bd401280ad0ffa17dc6a34025a4a20024905920f081e18f431b87d90c7e0064318814305ea0c9408b8d450caa01f404e801307063b34917854d08ee13dc35387fd1006391c2ca4019881e18c431e920b075617a401282a90d5e0a9413380190f7e0384245913f022213d200cc0250012004c207856d241e08bc40a86af241617a492880191e42382479140258012004c207856d241e08bc40a925105fd00662f48019012e024c13d80a08033103c90583ab0f7e0bfc8b3836106ae044c08881c48027045c9288af4801347bc905840f07560fe471a800902221efa004d1ef0bd200ac0044011913a1d12005d055211500262c785890756013406487be800b11dc05640038d321aac28b40018022033404383cb0002000c81f8005001205e4005842508723d4402180131db60fec12a904720823e1426b8019014e1b6c36b921905063adc28490488033021c0008011079600240bc800b084a001421c8f51000640fc02180131db641041fd9047019a09547c284d7018203ac6f78fdf0ee2062c8a4819680273b7407487288017412c000800b1ea2000c81f808707960044820836b0026411c1fd8edb1dba1b2c8fa88f70031004e0018087000a033427b84030d9e0954009922b09d9004e020838e8017000470584470e3d00260028001019a002421c8ba4801303340348f51010e0f2c0088edd0d96412c8fa8001000640fc309904d09064102002c003207e021c1e58041019a410c002811104aa3b6c825800b025a013c02a80091ea1002e001903f019a001412a8edb007e410c04383cb002205e40058f511dba03a421587288017001482180012082118482580cd04aa))))) (q (q (q (ReplayFast.packedGroup 6 0x11600e8669000a12840cf8055056625bc1db85f30992149427884eb1c12114200ec005049e1552002c129000a2304287870f0566128402284cd21da0e5c39780651b9a017400e857112710196334868f03d24c648e58257000e07ec16c84f480bb1c3c0cf82b30cd212846e685ed03110116002870f0cd2128434b869102ad00162f6812b06de19a42508045000a01740fa89f480bb027c33482b305ea01146e68065094213c442384c703860d6c8e44005856601146e6809f225603140cf81070cd215bc076884709ee131c2a6805d00ca0bd4192835b000a04a406381d70e02403c7ee8ffd1fc603348018fa1043d017602282b31b9a15bc01a8a22808b027c89580c5058a133c0ef820702fe011402e8121006a0da47af92811b8a05dc0a0810b0de20ce40f081e303ca4b9c0f3412180da04848a1800705ae0052090c669108d031633484a1099213c200ec4a11b9a128c090801c813f0dbc0cf8107056619a42508143028a027c2648057225602c46e686d909460edc01b8d5503ee46bc13d80c500a21cbc38091c50eca016c09986a902e206744b089a9136a3cdc29189b682e3069c55f40b183460ddc3d1409f833e041c094809f0d2205c400f80b103d105c631b912b00da058416e92110e01027e09486690942055c2a281a12256014439781d705ba1c7c04f8171034f26240d2c61d1f41055e0ab81e8834701b48e2800683431514058419f85660f646e685f104220dbc7024107833e0acc28884a121da19a423182f91bae0a74083419f8a2219a434d41898ae61d440abc01f0a7900760a18669003a2382063c6c9013713044dc401d82ae143c00e85131182004c04e84f700620e0c063819f03421a1c2ed809b117d031e0ab850f0952050c33484f5003a004c0638513118213dc1c18559033e0684343809d006217ac182809b9ebe026c00c84bb0f2a173c2cc83550312289a0d0c09d03420ef400c41a191660684420419f813a245c58d819f1166068646380632001067e04e918d077a342a00ec15707f219a4254814309ea0aec00e82c10fba01b400481c30dfe0a948e4419d8a1604ca0abc033033a048c1114153897a054c0ab419d803a44ac2548143057600cc334819d105a166c0368e43114906760a1866911c20be41cd40978046026404b80951072157485541978ac216d423541579d4a055c7bc40f9920a189c07c41939b920892065c0cb004e19b478f81930f424a6c0948747108a26142f0867e83271e8478f81290bba032c0138e71108a0c7463640cb8196063e094809c819713dc06584ff1f6a13ec5a1809c82e3075c0b88abe8317084416141818a22145438d416b82d625220b8c7bb044105ae4928b3482d3191c43b415f961e02f4589414b863e17942ff86b525f9036e1a580510796036a03bc07702c104fe0318670827b14e43e840878bc2021a097c52121e904662838018821b0b4c066410984ca15a460d4107894207bc3e940438cb2010a07fc1b504a103e629f839c81ef15c44b140ef87961cda076c4a709e103a610a883a81c319dc76d40c981921f5a008c31b0021035e05f919281a7177419340d180c622f2052c4890dfd02167398bf080ef376c042872508a9016e0528c0501ae314402d8c4b017a23040ff8a9f0b7e034a02dc0d718a2029460280d1113e016c031850d00ed016e06b8c51022e083406880e1189a20ac61c8f4d18422e5407f8b210c8a25ac6369101026a1f8c02d8a15025237d428d80271f5d016e191805a81c3035c6288a9f172a045c1068591043608bc160800081af02946028a9f04660bf462682fb020e2e52052ca9f01a20d2c0708b9501d2312c07b8c510d56494406b8c391842178c0528c4d04a60c2427b8c4f12d6006446680ef0ac604d41c687910f16124439e857f046e20dc16640a5953e035c61080d124a230e42c885610b6a03b400c80a509fa25aa07bc0e1069619b407c40eb82520062074c0e1069603e407f8b2101d20d2c02f80eb01c22e5407b80d081ff03442f88211056a082c6c781e881ef0aac00c8649229d03ae070834b01a2027415580f881c30d2c8ce8c5100c622f43f087eb0bfe173c0708c4b022e1d1c0ff8b2100be4b3c0748e7104de02740c0811881d3178462740e1953e46746288063117a1fac2e787e10f1a25ac07482051642038450f8a1481c325ac06881290032027423c8d8901c212ea074d19d18a2018c069c8bd01a61f82070c38321d63082068c0e118a203449328c1501d231342db864f0cde1fac2e780f700a2045c1088c05164200a44b58f33259d03a606880e118a2499407b867907061f143f0878d0455038606880f70d560384626920f01ce03a421d40e1982a03fc2c880e1153e25ac07b85e9182a01c40758cfd01d23b52070c0e103fe03dc44f80b481c307fc07b85e901c201446028a9f01a2027400c8c1502120e0c4b580711e6614ba070c0d10032038460a41098b1e03da07fc5bb153d03460848c51182a2a7c2e180ff021a3134327866f0fce1c9c07b811703fe0344120410d821a04246288c15153e170c07f80f7113e045c0ff86750fce1c9c1598215041a12944b4800d04810436084805101f1042607b85e9233a3a7c07640ff81fe314460a896b0a0203cc61c40ff982a142c4b540f7982a312c54f85c112d6043407b81090032) (q (ReplayFast.packedGroup 6 0xddc36c8067a42246a40034059803e01343928051241e01643fd90590d390166114817c803f007c264801f022600aa00fc04d00560be439282b300a21a7400f816d05b60b5c02c8b2f00ce478c0378117011501be39282251ae1019e02b907c80b3019c6d0805880cf04a4028816d0c7a18dc1bd8057024627d46aa87bf06f603ec028905b088609ec39040598e4a106c00a8b570c85007e392869d009a00ac17c82b3058a016417a85d70c5e18c400f80890e4a1a743cc80510826478c14b806723020ddc207870120ce3db486890e71e7a3ebc81690f1050a24d403781ab043a11848e1406784b229bc960401f805a00d4209801e80b31c9434e802b05660b7c146822d005a00d40fb801f0986190c20d8006809b0b04015c72505660144036804d0cce4354177822702da0b0c033805900561bbc2c185512269016611386670e4a01b4159806700561bbc08491e30a3a2a1c85b402b8566338c015404d8e4a0acc028811b05de1f741758663265a01646a981eb101a035406780e3010201ac02680332302076428f81391372018c04c411b8566046c33182f12336375a08dc2b305860acc8cd82f10cd2014439080818e4a062c38090a11e0e0f74257404d8102125200fc031003e0134901411385f21482085d1ef086d02de2ee85f7016d041e2a78bd881eb38ec69d8b7511562baa076c9a903923212066c5e9053e4b5a063d16317ad01de2f5854900ee445a062c2fd046601a2060c62b01e902c669e8aef04362faa053d0b90b2e427a01cc30f0252143401c872281230c7c0cb408f8646065a046ccb10aa643d4877802711c9022e85a855321c9022604580a701120d2c00b80b1011a023c04480a70696024400b408b814e02241a5801701160234047809181a21f843a480c48117029c044834b002e022c3e487e301a1022e05380890696005c0458903011a023c060809101a2031c3f04091814e02241a580170ad2483c2d380a7004e024404791fb0d0241fa060c0a701120d2c00b808b12060234048808f019a18843138629027e1f843a4879f01da3a1c060809d0bea14d42ea85e1014e1d1c43440ed8112023c87c88a2819b029c044834b002e022c4818091011e17642fa80c1019a1f8406840cd8112023404780c78e920c4c45140c1814e02241a58e4f002d022e048808f1cf102260538089004e22f2044c8b901121f843a480a7011602f444480c11145022e046808b011e0bdc1eb8f5525023ef2044c0a70fc2031c031805111fe1d1c460820d01121ebc08981ed1f89031e05387470e9217fc02d80a7022e07fc06380c110c1031e045808f063609a2060c08d011e0c5a01bc667022a0df401b40b181a21e243c940a78162029c45c40b1816221bc0608321011a022c04780c7019a09b434281850a521d8496740c7818e0302066c15b0ebe4b3a063c1c9103d030606088328163029c45c805b011a023c189874f0a520c6448680c10162023404586ab1066202429b8186818b0c4c45740c1814e04a40468091011e22e4476805b00321de418940b182e63712053c90d05fa08cc17d898f10aa240c01288848133032c85b402b805600cc4c68ac8812f0c6402d4045813204a405880a7017a03443f087b100c6026404b85e504c215d41b981ff21ae16041c1805105ee0acc6fc8a61008a1412058c0a7017a026404b85e504c215d405888c100a20bdc15981ff1bf21c3c86b850514c1029e05380b182520262053c64d012e029c4e290f31459029e04b89d1076203443f585cf0c9a025c96690f31435026604c809f8636016a04cc50300c602742f28e70812f05e41d88097040a07fc0bc8063064623043dd8ab11f56016a04bc1790762018c19185e504c215d409b80970566026402882f71bf2396c04e85370762435c03186210ac619c43f087b10b020e0c73485051a85025e1d88063118222f43f087eb0f62173c71d8af3012e324204cc3230bca0ec40318137117a1f843f585cf09624c7404bc14b259d019606081ff00ca0ec42f18063012e026419183848133025c06081ff00ca0ec403189d1144e0c7c06884330fc1025e03289e90762178c06081ff0a86123c0aa406596ee179c2129157080e03040ff86450842105c2e787e100ca28a41a180d1140501963228a0a80bb0bfc0eb8ff101360ec448b401d8a1e001425082b7003a0b0c09192ad0cc227ca00ec50f041201741d383830e1e001425084531c7e221c6d580170039017615280051cd21a5402e806505fe47bc38782090682046c04b89f480cb0b046cf405d80ba19843d4405d800a0a9417f850f056e0b0a00ec0230cc2029c469891311f6200448d400589420acc0cf8005003a1c3c2878045072e01741518007013219a48cd8d9d00b219a4032409980b219a4414806582864554058405d800a0acc0cf801d008a19a425081ef0a1e2704414814300b20e5c8a3865d028a1562022c50f0cd21284734869100aa07bc022875109d603b48a98e090dea0ffa022c50f094220a432e896f028605148a38558803b04a400e8005033e041c159805100ca37342af805d03ae07fc38080451fe10196380824f02c101761608004808b026c48b8b1b0e0500762508669000a0074159896f008a15140f782c113ea01440b68096808b0acc00e800500a2011429282c1012602640b68763012d) (ReplayFast.packedGroup 6 0x2edc044806706420d2c02b8711009a1d6c4c4861d1215022e5db8659065e02241a5806700ae197c045818f09d22d14606825309ee02346608cb700ae493c64e840d197a158c55f81290032372424d838107660dd43db8c37055a08ec2c58f1c811b119c05f92d30845022e32480ea809b015c01d90571cb20132044c08900ae00ec56c408980ce303439a8cbc80cf019c65f40838c8e1794274406780062edc660805700ce2afc01d8cbd0b6a02b41528c5e8103178c3ff406780ae00ec55f8067197a02040488003160e16d40568b4a810301440408cbd1656019c55f85c5032d020601d805680cf14dc02b808100ce01440018b070e2a0d04355880902ca0b940414067858a14dc03380570d56014434c8715068237240b240878ac20ccc1578655043616d40e5875d0e7e1d0c6d1849f09b21682040c081157e015c01d8cbd010e19ac09e408780061dba040cabf00ae08f401d8cbc80df19ec34186610e35019e03380570d1e1a5c99440678d2e1a3c02b924b157e01448ce871500ce063c7ac406780ce32f432380510b8a176c88e84211656318c2e48bfa80cf1a5c34791d700ad01860288003002d015e001877700ae2d340018a1909dd015e028800318ca2efc1a1875b0e9230744408ccc80ab252c2f089bc809b027420b403b809a0bec2f4805505fa10dc6d580e90d1200cc592803a80ab0144026d19d0d5617a402a804d117e2b8c18286ab0bd24454073806100ce1fdc02b8ca9116d019e355804d1736018410682c112821a0c1fa922480c3039c026870720e9015e35585e90b1e0fd479040558b1e161c3188810809b17c43f685f1019a01346bc8211016a3cac3b98d6c809b1aac06686370be23cac40484491ad900ee15585330a9500de2c98464805f0e7c03c401f8ad2388c00f83ab0cce15a407b872f23de01b42c2811519a5007e39780092142393c00f8f4d079616448f78f07006e11c433c83a707ea12e46f3913521563dfc3ba86d5005e024c47488dd1ec613f476e402f8cf215a407b8667005e36e201bc569242247bc8508e4f080a00dc200401f9c9e15a408b92112142007c85b8e23006f47bc78383f50b0a42c401b90ab08ea0d6201bc0f108b6002403083cb0b223dfc919803703523c3c171809520ee422c01d8fca806f0e9c71e85690cce12ac017ce3d0229007e00480ca800700bc00f8003006e000c8ce8cc2806f018c02882c100ad00be8ce801f00aa467401487010cce00bc0118086805f467400f824f00060144017803700d900be001919d005232f40338129003e0154380806300460c0c42c866705661da416089cd0c81007e0018abf00de375c6e48081005e17b402681290052148442c870112da007c6ae90f70c221cca026c06f005e37246eb8003157e01440448a230416361c380804c811326240eb81a4810337246eb872f00062afc0288e37006f05848d3816500c61a4a017c06f0bda0dbc0018c0d197a0acc6e48dd70e5e262455f8051006e075c30e818d1f4200bc16e822713ea088c2908859010100de6eb8003157e04a42908859006e089c4b68063198500de0378c0d0cce0acc0948dd710b214840c98d710bda0dbc6b98125000612cc01b91230119021e6b985aa810328ac0a9406780062afc028806680df021c0288003157e375c040920f197a019e03780668103000c55f8dc91bae014438387fd01021892043cdd700062afc028808700ce32f42f4920f1661021e0018081822e32f4037c0451689019e4918c65199a2d340438c1c80af26240eb861d1fe10156181871d0252216200fc2b30586375c00f804d800626241598dd705862afc02880050252147c36f81d712da0b740a9401f8006262455f80510a4221644b682dd05ae054c3e0810303b606dc350812e8007000c00f82c68007000c17c801f00a2147c2908129000a075c1608dc9021a026c08b804c8007007c028805700da049c2e680550882496c6f581d70d8203fc2f58129032a000a02ac0550252007c02b85cd233a148202cc669056601ac052405580aa007c02b812700a201642e5905880b301443dd801f122e170407740558e5e007c02b85cd024e01b402c80d500aa014431180670a3e026c2908109000a00aa033c2b30cc624448e089a080b3007c02b85cd024e01b40948623249e148202bc24f0e5d007e00f80510e4a015c333805900ce0b746f840678ad2199c159806d12d20acc36c85cb09860d245cd8b2480b3015c3338725056603dc037806d0db2019c011805880df015c00f82dd24220dec2fc8057003e0b742d487250c261a72033d0a11e0e0f742fc90b680af015c392801f05664674033870102c201bc09487090cd20b8449e406f803e1c948ce80670ff60acc037866905c21852037c05103ae096426187250ff61a740b086431c123dac36f90091e7a43943dd80712589019e088805700520e6c096869d09860eb417481490cd2448427540598db227d46b8404d813600ae0b58045122d007e02687250566007c33380f70056058436c805900a2015c3798b9b13e9016636c8c0d1ae2416c4fa85f306dd00ae00f80f7009a00ac39282b300460164606805700ce1fec12c869d0246130c07d879b0945019e02b8c0d01ee199c1598129023e35cc384819100cd0166011801f0cce013401582b300b204a409286f31ae6))) (q (ReplayFast.packedGroup 6 0x140a015c3b100c601942ba8045166a016c0158faa80cb019454980a30c9a19cc01240a380b62b0c2d140658aea0184023812900c902661c3804c812b1a443478f5f23c20662047d1ef0aa901ae84b90910a5a3f1a023c48d0c1d010615982f70a090096012806b19090096028804124a2010401d806b190a010410182fd0466003c047804717ae2b7c0128d20811f0104119893512b202944d6404797c60104356800f0aa604d40238ae7004a239a035c06b1a5a00ec020406b808246745f18ae7058a01ac2c8800f0b6a086c197834b0682414a035cd2f00d634c42ee8647010f235402d406b8082380c1298181013901060208d33002e016c0208c851a66018c027c3190d850106020804f1a6602f42c880d10fc21ec403188c103fe0a9407a404f854a34cc02080bd0aea23fc460821703e2013c33388ff118201ac2d5404f9a6601040228b728083013c02d8d33004e22f43f080870c8a010401486af0dce023c5ba929519ca0c6c407408f810e34cc357811703da17a45b7824700fa38bc3d640878e8e34ca027cd331356013c69b4083800606ba02bc38b0099011e0a68f96808302d402b80bf0082011c17e90cf0a2a212c31a888c808f02fc02b80470cbe1ea402080eb016a34b45f18c85013a0cbc0418b6e808f03ac02080bf00ae02d404c8047010e2dc464386eb17ca33fc0218649229e17d43588094810f011c055804115ce021c6448f73011e2cca043cae7008e03ac0558041010e2c2c5f38c11011d021e5738047015601040438541125208f46804087865e2b9c3238041017e015c0418b7324a22da40438b1e808f03ac0558041017e015c05a8099018e18cc3258dc3012a034c3238047155e2a2c49a8c13041d011e04c80b5015603ac05f80c70c96015c3198dc300820254069804717ce32245b980dd019d011e04c80b5015603ac05f80c70c96015c3198dc3008202540698515008e16d40738ba718ce2ccc91f821b01463d3c7338f5281cf02d4020809501d602ac0738b0b1462023a073c6470082026411e832f128e0ed48dd40d395d2321c4d58d3517ca338419781c9043623bc30f8db6818f02fc3d48056815702fc51280ab233a27fa055c9cf0082279c05a8a570bca191c02b809924f208f48a7854d14b2423c32e809c808302fc02b809901a6039c07580ed04661aac928824b1d5e094c2fa84f7008228944ff908f1bfd01060208c851bfe2f8a020c09d1a624b1c2ee87cb018e186c02080aa81db0a9464280eb01a602fc02b80990d6217d407691cf17cd03b632a80eb013237f4020931681d7467405f40e7816a34b2069c0b51a5a0a9405f919d09f6191c6428a5519be2f8c07680ad8bc641e202bc0ad0006014402b8aed0ca2019a067c32f0105015e02b80510006013405a80e7019e295c5f28c87135633fc0e480710a0e0564316890a819f033c04c80571332039c0698287009a1f344d740cf80ae039c028804d00e2033c5128f7300320e2c28380ed0a5d033e026805701ce01c400180cf13fe30445e681c90716141c29740cf819e072452a40cf80ae013408c804d00ae039c0388099065e033a073c0510006013405a89cf15d22abc56a8add151624d40e4838b0a0e375448540d380a2000c02680b50132170452b8be5190e26ac67f832f0392141c03880cfa15e0d4202bc04d016a034c01180cf0b8216ec69a80571c05033e0678051000602d44e78a7515d22abc54589350bca191c0e484b10dd1034e02880030d563acc38d86f72282075c7f890b901da423a067c0030d5617b4759806f0dee131c43140578cbe01440018181035e015c15e8524817f02b469940b5815a00ec69940ad817e02d4001848d015a045c1d1923c815b02d406887eb0b9e02b406780d3008a279c58f8b331d26251a069cc43259a321a067c0b50566000c05f80ad05ee230492183a1109502d605f83b1019e2f9462185fb00a21abc21380b4819f02fc066c53300c102fe27d80bf01322542024c0490fdd02fe05691f6816b2f9419981ce815b1d1c05683b11a5902b6056834b01a21fac2e78a5501da4bec02d40ad854a321204cc0b50f6602fc18e8a9d180602646248203018a08cc3d58b92813302fc18e80b518861ecc60180ad0762230404c8c46817f1ecc05a89cf144a295c05f8a5d076216fc06888c10fc207fc3d88e3b14b502fe4e780b50406031411989ff0436296205ac7b3016a1d1c10880bf063a289421b8a5c817f300c21b8c48816b02b41e489e6815b0c6c1918a12814b086c062409981a21f843d8802703fe38ec6218747163d01f6013831b00f9013e69685dd013202940568a550a06009c32686710fc21ec471d81ff118217743e380d3025248fc18c804e815b009c32686710fc21ec471d81ff1a320dcc0948019071a337a052c64d004e19c43f087b11c7607fc2ee878d014a0dcc0948c1f01f230b2052c5030c9a009c33887e10f6238ec0ff88c10ac61f1c05280d3163e48fc4678a9c814b284c04cc5030c9a009c33887e10f6238ec0ff88c11a320e0c030864502f20dcc04c85371ce2235c1908c0281331234805927480cb019453640958e2e2cfc2f28b50812700e4001409183c208d439887528117117c025408986320dc2033c9b9009a000c6e4807117620d0477c40578c720fcc233404d8006014462f808b1466) (q (ReplayFast.packedGroup 6 0xe401980f3003a04a404580f3002a012c079801d00920814022404b81e604a4032801501461584023801d00fe03741ca40338a1e0ac4002c00500660aac00140358d1e097a019c093000b19a400284a10256025c04788c1002a001409484a10cd204ac04b80910942001433482b3000604ac091808f0a1e025c023807f00562e6c019865d1c8a48ac0b1872e8067028c323812900ca1054240840b0c06012c7348383219200cc0878034811f023c37f409788c61bfc6eb4095812e017a025c0a300960254024404b8096009402d805f0656026c0c140958b6a14dc2a4854700b601542f1805f012a0c6447540d3827202aa060c0c1110502b63dc8880806302ac0eb82ff099204e2011c0ad01a6008c44380f7083600c40949197099618142a9802502ea1a7c38f40d381a603b600a80eb81860122069c0ad25620eb431182e9241e034c20c80ad004607ac73681ad19c60d1488a40d3815a4ac402840ad815a028c06983a7002a03762da804881a702b405180c7009102b606980dd07ea433c07580ad191e16d455840ad8c8e123409480ed0b6a2b2c60987bb015a2742076c64719d229845a08249015903ae01d89b301ba0fd486780d30d563acc01d8d1f01cf04d41628c8d01620cbc16686c71016277c6e340dd81ba039c0138af081cf00ec57740dd8076031c0618d3c81a74674069803b17d616d454640d9951216d45ed40d397da462428a8002809b0f3402640d187a60132067c3e5009903361f8804c81970f7c02640c987da0132038c0710099031e2dd804c8187170402640bf87c6013205ec3eb009902ee283804c816f16d405b40b99af22e6a01cc2ab007102d63248bf316fe3254677831f065e37a2059c0610a62015200ac0151a8102be00a80c2812700540494067802a019a01cc015007102ae00a89b8810b0054042409b802a026a051c0151a89027e00a886c812b00544a94091802a1692045c01506c501fe00a8b5a80fb00545d84075802a46da032c0152365018e00a890e80c30054692405f802a324a02ac01519d9012e00a8a648093005457a4045802a2df201ec01517e100d600a8aa68067005453e402b802a351a013c5b30099008601980e91411005e11c8f02802b00840138017002a018417b80d900120472010c0150e8e009c09480270eee011c015802109f600f2015c015004e4ac43bb4027802a1d1c0248015005600d4025864d00c2045c02780cb1e9a009c33887e10f1a02748c685db017648246de8383008a206c5ef404f905607ac5d9404b802a00d42b4802b013a009c02488bd1ce21f843a4877719f202ec1a38bc08093016c01a802b004e0c6c5868045917a1f7c39e864d0666360c15785f5026100d6022802b006a0052022c02b013a005c01082a5007b193402d91f7007a350c03e8b78807b009c66490c68057005c00a80270cda01d40304017802e00543a3802b0a6e033401e83890e8e017a01ec01701a231bc1d7832b017500ae00a80610a6600f400a874700c200ac2478747002e47dc1c4402b889e00aa01ec7f9002a045c030811f01d10056030804b0092011401e8015004e011c5aa91571ce1012e022803d002a23c2024c03d0092011404e8015004e23c47384049808a0054131403d807a011600a8027054a016c0278c8c807b0054030803d008a2d544ee8055008e194c012867313f5011601e801701920184013804500fe17ac24680af098a44bc0b04045807a005c133866d002a009c0108129013a0e6473887c5020a1f9c24f8045058235cc96d8e0f1279011600a866d008a0c6c0af8d6516fd01165cb823f18a500f6094803d01a21f843368015004e191404e841712f2213c35788c111fe0bdc08f8df9042e15948f792f5005a0d7428d814923d2127201ec0d10fd6173c0308027002a176c5aa803d0a92123422892cd0b5a1abc46082f710c637e41ae859c807b31542f08b22806b14cc3bb402180c200540108ab115de215c3a38a77063e2bcc2f089510057143404e40218d5e018400a8aef022e0a94154853314ee1bd456580490bce14dc04f8950802b012c281806301a21f843d8801500420dcc0ff8e3b0fc60094015864514964512010c129004100ae01588bd0fc21ec400a802119d638ec0ff80b88057018c28140218a06005403180d10fc21e343d8866d004a008407c803c804303443f0878d0926011200ac02b00c200540108035008e093422540158a0600ac03180d10fc21ec400a8e3b03fe1f1c2ee85631a360e0c1218061008e230404e80250712231c4358960802b19b401580610a06018c06887df2206019400a87eb0b9e012c5258f3106aa3242025c2a5005500560a382f7024a02cc16091af25ce45540258095002a3dbc954404b811646bc05985f31ebe4b9c2a4829502f20f2c16284250c1a12345ae80910096117c22e86a281233d9c79c90631f1608d4732404b81223e2c02540919eca3a2c7a9828501e20242045c0b30a9205e41e5842503be18342468f4f206240a47c5808a80cb00ac06887e10f62018c2f9836f03fe38ec484404590260062015c045005602f42ba806100ca018c59380a316ca04a402389ef16aa23245ac40a38c9a01940128673129d019601580bd01a21f843d880631c7607fc460402b8056011409480a300ca15d4322809d137e105a051c7e101a2) (ReplayFast.packedGroup 6 0x44080400780d6001a05ac0b5016e02fc0678f16816f3c4405e90cc816b42fc78580cd218502ce2388007800e16a2034c06900310216042805711f9017600c805701320172009c12900a1002e0058012815f002c05a40ad8016039a046c00b011902ae00592968143002c05040a7801605a2052c00b0b5d028e0058836813f002c4b0409b80162c6a04bc00b122d0256005885080e7002c03940938016059a048c00b0839023e005846c8117002c3dd408980161dea042c00b0ef9000e927800281073cb4001407f8612000a03ec253000501e68c1800280eb144c001406f8cc6000a036c661000501ae32f800280d3145400140678d56000a032c00b192d018e0058ab280c3002c640405f801631a202ec00b18d5016600589c480ab002c1a0405380163232028c00b03ad013e005897e809b002c4be40498016260a022c00b192101060058c0a807f002c55b403d8016260201dc00b12a900d60058baa8067002c55a403180162cd2017c00b175100061608000805b494400140238016008a015c003000a145400fc0830001005600180010302005200dc0110036000c00580051902145400a82ab008e007c35587a904a618cc31784cd10120e0c2d6916f004200a401580e712fd00ae0058647219202dc2488967082100a60058c8e8043002c558401f8006002c0238ba115020aac5d580010a2a005435587a904a618bc5d688090b6a0b0497f82d11609006e00d8021003e07244ad40218006145400a85db0d56218c3d4401f8006002c1908515002a011c35587a90c5e202497f8c25178a075c332815c80370c846ff8003065e0aac0238005004a153c00d8647134a336c2f188ee8037269c3858c3a80234674001400b80060bf40004007800608c46f1863d1e4d0006001919d0006004401680010076494470186cf113633dc28a862f0c6a00a43fa8755000e36ac21b82a9054a47bc072802110964a2c0cd81b502f2493c2118025104e0f44035801b007e3fbc25b80da800f0d04000c011003e08c400080070056007c0058af0805b001c08090850202001c6e48ef90196422a00dc01b020d002e00885910462014c00885910462001c005859100221fd43044011851e038c06f80d5000e00a401589350022459c3a0402ba116086411b910523de406a014d2730001007e70180028037007c10d8ece8023001c95b8028800f000c011881904661ab419283670056001c081801b004a00445f68107014e0312008c00300462064356832506ce040c003801b004a00ac0a68233001e0b2400f80a51d9d001e00380030046014486780090a2a366418882a50045001e01280030046206400380110d5a0c94148828b00560534119800f00a63b3c164885b17f1001e001800900461ab4192836703a2001c0158dab00a200b49278473086e042c3ac8400805b000c1928007004600b431a8d98805b000c01186ad064a0d9c1618279032a2282015c2fb0005008e001919d106d007e2a78ae0802f13f400c401580061a54037801507524554202401580061a543418005010614ac2658402802720f42da8072801300ec001c003002e002401c80930026001417f86df003d000e004812900b6000c02a80150c8e00c4009805f00ca00d2001c0030012011c0764003802600240238005000601f41a080832115007e0098009000a147c011401b8022137a00bc1290011004e0048051008e00ac15280390252019400a8647013e022c20a879d004a002400280750165004606f9174801300440098009071e00cc4608009015637d428d80af1f29004e024801100264b6c000801b0012146c8f780171279006e004838e802700241c78009006602741528019008a01240308013093200546fc84b50f22124445580410145004e01980510012018c10680e9003e044451180ab0a3647bc49e801701c1002601982a50012004c016801b1b56085c3974013801200cc02882a50026230447f82b31bf219a48f7833d05da01b419d805908e60aa443340138026002401982a525b60004017884b02de0212017d2db005e35cc707402fa5b602140004013858605bc0174009806601440098009009e00be042806880230064008803305ee02ac030803d054a011404e8649005e016c18d930913a5012e10280ac802300cc15282f70056011402d803d00220ccc4408659055e028c3a5874d0d1613cc1678219176616a47ae80148067016c0198018806b026c0444033812a192404e802f082e1d6c966805e805f00bc02a80318bbe00aa017c02f002a1774015402f805617840178533000627b4022402f8a660142011c1d701363fb200ec0c31f85001600e80f30046005407580f300460074002805102520172014c41f029d008e00e80f3000a1284019802f005200c426482c100a2075c04d8ff11fda008c064804a806300a42668051009900be0948035003a03cc002802f1b920144018402f8bd200bc00e873900a202e44fa404d85fe075c04d8fe71fd20134068804b07f63af2025c2ff03ae026c7f54035800a00740798651058600d40028d5f11bd00d645880051abe00cc25084cd006a38148f84033800a128434b84cb098e012c019871300f215b46af89f4806700740798032809703cc00e84c71c6a132c34b858d098e151c16080511b92075c0694033858201440338048803b)))) (q (q (ReplayFast.packedGroup 5 0xdc5488aa313aa001c32c8ff8806f002405b8dc900e200dc02880c3012e3afa018c015016e372400885eb006201cc32a803f02ca0254023880b0f1e173c0458350806f02dc6e480408063031c00480b71b92004400d803111fa01044ae4031818e17ac00880570062023c03880bb010e02a403380928063031c00d803f016e37240088165008e0d3c03d4013807e004a014c015005237240088009007200c4039800b011e00140388f248063002401c80b70062031c01b8057218500de063801b007202dc6e4801112ba2f1c03880991e1500c60048039016e0044025803f218a35a4861904f004e02c2014c011012200c40148a9115462b3c0048649000e196418c853f01022bda018c011012202dc6e4805f006e00240388031007201fc785405f8022024405b8dc90c92002401c805f1e1601c44dd895f132e001c32c85e30a7e01de02d83190ffd017e04c805e80d701ac0594005800a021202ec00500b9005e002801680cf019c03b409d800a029a043c0050139020e00280a480ff001418a406d800a16c2032c00504b1017e0028cd4809700146a8404780ce445a01cc005076500de002899e80630014686402b800a2f42014c00515b5007e00284f709f201b403c401b807e086c1978fa70d4a2014314868c8033001400c84fd00c100560028018802716d42b08780800b00440518005003e0014009806100ce00e403f80471a42016c68f8bd919b60c6432385e30cb200dc3ff853b0049004e0098055000a00ac00f8df5002a102409480fd003607f44964015800a00ac6fa805503e5001e041803f000e00542f585ed005226ec0578d0d000a02b46904029802a001c041803f0c8e00c4014812900362982014c09d007e012c01440318bda00c200ac03f0106001c00a4031803e04046e4800501222bc400c80570186019478b90c3046a229c81040159a7a016c014803100ce0054015886300f100c618c8647013a453c2ee8d42800f020c2fa807d005602ac01880070c8e0274025c5db010d00c605585f500fa00ac0418019008a016c01080070bd617b402f8031071a012a003c067000e47040504007853e483400340ab80fa00ac0418053013a34fc02d8019063219248a785c710e9020e5f5803f17da028c03e802b013a00bc3238bef00b61774981403f802217dc5f780378bee16441628037007e0404010821b018e02ac032c00f20a501060388f16807f00dc2fb800900ca00fc3238561043616d4162804101560abc0414037865e0b142c8800f00aa00da041c2c50caa0b3c39f87432506127c24b85a10106018426d849909a201a46fa8fae8107020c2a6875c816f) (q (ReplayFast.packedGroup 4 0xc0048029000a01d40038bd91f4e200c7c98024805300240088007004f00947358f931005008e004849900222fac4ef927a8027004c026401f801200444d9895b003716d400d401d8022001a009c0090022001c036808712b6023c79b865900ed002e0088935151a2b84359832f0182153c0124005800a01e4037807d00aa02447894005801201e40378f3d000a002c789400580f201bc02a4003803e0044004801d000a000c49a804f007a016c009803a800702dc6e4801d000a05940048023000600e402e8f0b00e2018c01980272185008e00a80bb003a0014004803700b200cc0418c590caa00fc6cb400580123724008809100e6002c047800500e23c9401c806700c9007600880a30022023400480150042007402b805d009e17ac0238036803b0084008808d001202dc6e4801d000600e478590c300e2030c027401d8042021c0048037009e012404f801c803f02dc6e480110052007c06b80090072008c05a862300d622da00fc029002200242f5808d010e007c0238015006201cc0478005012601c40544031801200543248087002200c449a878f0112001c36e8aa51bf61964546403180120054324801f010e00dc04f8031012e026c02b80c30b7100c60438f370db900a605b8dc9002200a4018809102ca00242f58047136a) (ReplayFast.packedGroup 3 0x8d400f800112c9007e003803f00a200140068001032a18343fe401b800600b4006906b00363e3c0a88fe302f6014200dc0111be9002e001800900221954002802d000e002c00a809d00c2126402985610061002e10d803f1f4e0cbc402880b0d16173c166815106a5001e001802d0042001c005400f8022003a002c003005a001200cc9b5003e0132002c005000f13dc03e8015000e006427e8935003e26d200cc009000e004427b807d1a3e2b84690801b17b1001e00c804c800b0024001800500ea004c0038015013a018400886570932014c017c02f008a158c018c0a300b60abc1e28d7a800f000c00280690022))) (q (ReplayFast.packedGroup 2 0x4c00880070c8e00b400a80610cae126401740078002004c00a8003001201f427b802d00a6008c68f400180060004003802d1a42005c01480148017002400e4007936a000600080191269000600180090022002c0168007000216d406c8035005613f401140018006003c01680111bea0014003803f0036) (q (ReplayFast.packedGroup 1 0xc004800b0022001c0168005001a00045ec8d231f4e010c2ee880316d61f1c35e85ed0ba22944023813b00490006000800b00fa13dc01340098006) (ReplayFast.packedGroup 0 0x12b7002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38094 : (runProg 6 (evenMask 217) (s38094,get4 s38094 0) p38094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h74 h76 h84 h88 h90 h93 h94 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R Z7471 u99 99),(R u1 Z3 1)⟩,⟨Z868,(R (R Z4959 u48 48) u112 112),Z868,Z868⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5512 u93 93),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u63 Z2843 63),Z6384,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4341 u48 48) u112 112),Z7682,(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R Z5089 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5618 u48 48) u112 112),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6718,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4654 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1449,(R (R Z5188 u84 84) u117 117),Z1449,Z1449⟩,⟨Z2251,(R Z5763 u109 109),Z2251,Z2251⟩,⟨Z3441,(R Z6843 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z667,(R Z4833 u76 76),Z667,Z667⟩,⟨(R Z1706 u99 99),(R Z5299 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2586,Z6020,Z2586,Z2586⟩,⟨Z3670,(R Z7213 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4024 u48 48) u76 76) u112 112),(R Z7537 u116 116),(R u65 Z23 65)⟩,⟨Z941,Z4980,Z941,Z941⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5535 u48 48) u93 93) u112 112),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6460,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z265,(R Z4397 u93 93),(R (R (R Z7752 u28 28) u99 99) u116 116),Z265⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R Z5109 u84 84) u93 93),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u121 Z2112 121),Z5658,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z3231 63),Z6760,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4738 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u62 Z1516 62),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z5797 u48 48) u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3501,Z6859,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4864 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,Z5432,Z1749,Z1749⟩,⟨Z2637,Z6092,Z2637,Z2637⟩,⟨Z3738,Z7262,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4132 u84 84),(R (R Z7590 u28 28) u99 99),(R u1 Z41 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5008 u117 117),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1961,(R (R (R (R Z5559 u48 48) u93 93) u109 109) u112 112),Z1961,Z1961⟩,⟨(R u121 Z2963 121),Z6572,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4486 u48 48) u112 112),Z7772,(R u7 Z306 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5132 u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u74 Z2169 74),(R (R (R Z5689 u48 48) u112 112) u117 117),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3328,Z6785,Z3328,Z3328⟩⟩,⟨⟨Z519,(R Z4773 u76 76),Z519,Z519⟩,⟨(R (R Z1601 u93 93) u127 127),Z5248,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),(R (R Z5841 u48 48) u112 112),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3575,(R Z6883 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R Z4906 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,Z5454,Z1787,Z1787⟩,⟨Z2682,Z6236,Z2682,Z2682⟩,⟨Z3789,Z7337,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4195,Z7623,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R Z5037 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),(R (R Z6648 u99 99) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4594 u48 48) u112 112),(R Z7823 u99 99),(R u71 Z331 71)⟩,⟨Z1377,(R (R (R Z5158 u48 48) u84 84) u112 112),Z1377,Z1377⟩,⟨Z2219,(R Z5726 u109 109),Z2219,Z2219⟩,⟨Z3380,(R Z6811 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z606,(R (R Z4813 u76 76) u93 93),Z606,Z606⟩,⟨(R u88 Z1649 88),(R (R Z5270 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u57 Z2509 57),Z5942,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R Z6998 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z814 1),Z4926,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z5479,Z1829,Z1829⟩,⟨(R u62 Z2781 62),(R Z6312 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,Z7420,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R Z7484 u116 116),(R u1 Z7 1)⟩,⟨(R u90 Z895 90),(R Z4966 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,(R Z5516 u93 93),Z1871,Z1871⟩,⟨(R (R Z2877 u117 117) u127 127),Z6404,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z194,Z4347,(R Z7738 u28 28),Z194⟩,⟨(R u7 Z1149 7),(R Z5093 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2059 120),(R Z5627 u109 109),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 Z3193 62),Z6728,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z387,(R (R (R Z4660 u48 48) u112 112) u117 117),Z387,Z387⟩,⟨Z1459,Z5211,Z1459,Z1459⟩,⟨Z2258,(R (R (R Z5770 u48 48) u112 112) u117 117),Z2258,Z2258⟩,⟨Z3447,(R Z6847 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z678 u10 10),(R (R (R Z4842 u48 48) u76 76) u112 112),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1724,(R Z5418 u93 93),Z1724,Z1724⟩,⟨(R (R Z2608 u116 116) u122 122),Z6040,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3706,(R Z7220 u99 99),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4064,(R Z7559 u116 116),(R u65 Z27 65)⟩,⟨Z961,Z4985,Z961,Z961⟩,⟨Z1928,(R Z5540 u93 93),Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6476,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R Z4404 u93 93),(R Z7756 u28 28),Z270⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5115 u84 84),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u121 Z2125 121),Z5666,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6767,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4742 u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1555,(R Z5233 u93 93),Z1555,Z1555⟩,⟨Z2304,Z5805,Z2304,Z2304⟩,⟨Z3515,(R Z6864 u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4876 u48 48) u76 76) u109 109) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R (R Z5436 u48 48) u112 112),Z1753,Z1753⟩,⟨(R (R Z2662 u99 99) u116 116),Z6180,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3754,(R (R Z7276 u99 99) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4142 u84 84),(R Z7594 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1034,Z5015,Z1034,Z1034⟩,⟨Z1968,(R (R Z5564 u93 93) u109 109),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6589,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4526 u48 48) u112 112),(R Z7779 u99 99),(R u71 Z318 71)⟩,⟨Z1358,(R (R Z5140 u84 84) u109 109),Z1358,Z1358⟩,⟨(R u74 Z2177 74),Z5696,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3341,(R Z6791 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5253,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),(R Z5853 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3591,(R Z6922 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z770,(R Z4910 u84 84),Z770,Z770⟩,⟨Z1791,Z5459,Z1791,Z1791⟩,⟨Z2729,(R Z6256 u28 28),Z2729,Z2729⟩,⟨Z3805,(R Z7358 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,(R Z4223 u109 109),(R Z7630 u116 116),Z141⟩,⟨(R Z1097 u24 24),Z5045,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u7 Z1996 7),(R (R Z5601 u48 48) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),(R Z6668 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4616,(R Z7829 u99 99),(R u7 Z335 7)⟩,⟨Z1386,(R (R Z5166 u84 84) u109 109),Z1386,Z1386⟩,⟨Z2234,(R (R Z5733 u48 48) u112 112),Z2234,Z2234⟩,⟨Z3386,(R Z6816 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z620,(R (R (R Z4818 u76 76) u93 93) u109 109),Z620,Z620⟩,⟨Z1659,(R Z5277 u109 109),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z5968,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z7031,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4930 u48 48) u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,(R Z5486 u109 109),Z1833,Z1833⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6328,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3863,(R (R Z7446 u28 28) u99 99),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3980 u76 76) u84 84),Z7489,(R u1 Z15 1)⟩,⟨(R u90 Z908 90),(R Z4970 u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1888,(R Z5523 u93 93),Z1888,Z1888⟩,⟨(R u120 (R u88 Z2913 88) 120),(R Z6424 u99 99),(R u120 (R u88 Z2913 88) 120),(R u120 (R u88 Z2913 88) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4356 u117 117),(R Z7742 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5097 u84 84),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u120 Z2072 120),(R (R (R Z5634 u48 48) u112 112) u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3198 126),Z6751,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4680 u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1470 u61 61),(R Z5218 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2271,Z5777,Z2271,Z2271⟩,⟨Z3469,Z6851,Z3469,Z3469⟩⟩,⟨⟨(R u74 Z685 74),(R Z4850 u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1734,(R Z5422 u93 93),Z1734,Z1734⟩,⟨Z2613,Z6052,Z2613,Z2613⟩,⟨Z3712,Z7232,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4094 u48 48) u112 112),(R Z7566 u116 116),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z4992,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,(R Z5545 u93 93),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6492,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,(R (R Z4408 u93 93) u117 117),(R (R Z7761 u28 28) u116 116),Z292⟩,⟨(R u57 Z1254 57),(R (R (R Z5120 u48 48) u84 84) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2147,(R (R Z5673 u48 48) u112 112),Z2147,Z2147⟩,⟨Z3317,Z6773,Z3317,Z3317⟩⟩,⟨⟨Z496,(R (R Z4755 u76 76) u84 84),Z496,Z496⟩,⟨Z1564,Z5238,Z1564,Z1564⟩,⟨(R Z2316 u61 61),(R (R (R (R Z5819 u48 48) u109 109) u112 112) u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3524,(R Z6868 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4881 u76 76) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z5441,Z1758,Z1758⟩,⟨Z2668,Z6200,Z2668,Z2668⟩,⟨Z3776,(R Z7290 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4160 u84 84) u109 109),(R Z7598 u99 99),(R u65 Z67 65)⟩,⟨Z1046,(R (R Z5022 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1974,(R (R (R Z5570 u48 48) u93 93) u112 112),Z1974,Z1974⟩,⟨(R u57 Z3021 57),(R Z6604 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4540 u117 117),(R Z7792 u116 116),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R (R Z5144 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2191,(R (R Z5710 u48 48) u112 112),Z2191,Z2191⟩,⟨Z3355,Z6802,Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z4782 u76 76),Z551,Z551⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5260 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2423 u48 48),Z5878,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3596,(R Z6961 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z787,(R (R (R Z4914 u48 48) u84 84) u112 112),Z787,Z787⟩,⟨Z1821,Z5467,Z1821,Z1821⟩,⟨(R Z2740 u61 61),Z6272,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3830,(R Z7393 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4228 u48 48) u112 112),(R Z7647 u28 28),Z161⟩,⟨(R u88 Z1103 88),(R Z5062 u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u71 Z2013 71),Z5608,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6684 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4628 u109 109),(R Z7838 u116 116),(R u7 Z341 7)⟩,⟨Z1391,(R (R (R Z5173 u48 48) u84 84) u112 112),Z1391,Z1391⟩,⟨(R Z2239 u99 99),(R Z5739 u117 117),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3424,(R Z6822 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4824 u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5286 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z5984,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7185,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R (R Z5492 u48 48) u112 112),Z1837,Z1837⟩,⟨(R u126 Z2816 126),Z6348,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3873,(R (R Z7451 u28 28) u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u76 76),Z7503,(R u65 Z19 65)⟩,⟨Z917,(R Z4974 u93 93),Z917,Z917⟩,⟨Z1897,(R Z5527 u93 93),Z1897,Z1897⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z6441 u116 116),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4392 u93 93) u109 109),(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5103 u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5643 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6756,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4704,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1504 62),(R Z5224 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5791 u109 109),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3475,Z6855,Z3475,Z3475⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4860 u76 76) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1741,(R Z5426 u93 93),Z1741,Z1741⟩,⟨Z2629,Z6072,Z2629,Z2629⟩,⟨Z3722,(R (R Z7255 u28 28) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R Z4108 u117 117),(R Z7576 u116 116),Z35⟩,⟨Z980,(R Z5004 u109 109),Z980,Z980⟩,⟨Z1954,(R (R (R Z5552 u48 48) u93 93) u112 112),Z1954,Z1954⟩,⟨(R u121 Z2959 121),(R Z6552 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z296,(R (R Z4443 u48 48) u112 112),(R (R Z7766 u28 28) u116 116),Z296⟩,⟨(R u121 Z1276 121),(R Z5127 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u10 10),(R Z5682 u109 109),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3322,Z6780,Z3322,Z3322⟩⟩,⟨⟨Z512,(R (R (R Z4764 u76 76) u84 84) u117 117),Z512,Z512⟩,⟨Z1574,Z5242,Z1574,Z1574⟩,⟨(R u62 Z2354 62),(R Z5826 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3531,(R Z6876 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z5448,Z1762,Z1762⟩,⟨Z2675,Z6216,Z2675,Z2675⟩,⟨Z3783,Z7320,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4168 u84 84),(R Z7614 u99 99),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z5031 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6628,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4564 u48 48) u112 112),(R Z7810 u116 116),(R u71 Z327 71)⟩,⟨Z1373,(R Z5151 u84 84),Z1373,Z1373⟩,⟨Z2200,Z5715,Z2200,Z2200⟩,⟨Z3373,Z6806,Z3373,Z3373⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4805 u76 76) u109 109),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1638,(R Z5264 u117 117),Z1638,Z1638⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z5906,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3614,(R Z6993 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z808 u112 112),Z4922,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1825,(R (R Z5474 u48 48) u112 112),Z1825,Z1825⟩,⟨(R Z2745 u61 61),Z6292,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3840,Z7407,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z165,(R Z4316 u93 93),Z7654,Z165⟩,⟨(R u88 Z1115 88),(R Z5067 u84 84),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R Z2024 u99 99),Z5612,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3116,Z6708,Z3116,Z3116⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4636 u109 109) u117 117),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u90 Z1424 90),(R (R Z5179 u84 84) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2244,(R (R Z5754 u48 48) u112 112),Z2244,Z2244⟩,⟨Z3430,(R Z6839 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z652,(R Z4829 u76 76),Z652,Z652⟩,⟨(R u65 Z1694 65),(R (R Z5293 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z6004 u99 99),Z2576,Z2576⟩,⟨Z3663,(R Z7200 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z854 65),Z4955,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R Z5499 u117 117),Z1859,Z1859⟩,⟨Z2837,Z6368,Z2837,Z2837⟩,⟨Z3877,Z7464,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R (R Z7472 u99 99) u116 116),(R u1 Z4 1)⟩,⟨Z871,Z4960,Z871,Z871⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5513 u93 93) u109 109),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2848 u56 56),Z6392,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4342 u48 48) u112 112),(R Z7683 u116 116),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5090 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5623,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6719,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z4655 u48 48) u112 112),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1450,(R Z5208 u93 93),Z1450,Z1450⟩,⟨Z2252,(R (R Z5764 u109 109) u117 117),Z2252,Z2252⟩,⟨Z3443,(R Z6844 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4834 u76 76) u117 117),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1712,Z5301,Z1712,Z1712⟩,⟨Z2596,(R Z6024 u116 116),Z2596,Z2596⟩,⟨Z3689,Z7215,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4028 u76 76),(R Z7547 u99 99),(R u65 Z24 65)⟩,⟨Z942,Z4981,Z942,Z942⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5536 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6464,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z267,(R Z4399 u93 93),(R (R Z7753 u28 28) u99 99),Z267⟩,⟨(R u88 Z1222 88),(R (R Z5110 u84 84) u93 93),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u121 Z2117 121),(R Z5659 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6761,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4739 u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u62 Z1520 62),(R Z5229 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2297,(R (R (R Z5798 u48 48) u112 112) u117 117),Z2297,Z2297⟩,⟨Z3503,Z6860,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),(R Z4866 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,Z5433,Z1750,Z1750⟩,⟨Z2652,Z6100,Z2652,Z2652⟩,⟨Z3739,(R Z7263 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4133 u84 84) u93 93),(R Z7591 u28 28),(R u1 Z42 1)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨Z1962,(R (R Z5560 u93 93) u109 109),Z1962,Z1962⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6576 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4488 u48 48) u112 112),(R Z7774 u116 116),(R u7 Z309 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5133 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u74 Z2171 74),(R (R Z5691 u48 48) u112 112),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3333,(R Z6786 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z535,(R Z4774 u76 76),Z535,Z535⟩,⟨(R (R Z1602 u93 93) u127 127),Z5249,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),(R (R (R Z5843 u48 48) u112 112) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3577,Z6903,Z3577,Z3577⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4907 u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R Z5456 u109 109),Z1788,Z1788⟩,⟨Z2686,Z6240,Z2686,Z2686⟩,⟨Z3792,Z7338,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4197 u93 93),(R Z7625 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1081,(R (R (R Z5038 u48 48) u112 112) u117 117),Z1081,Z1081⟩,⟨(R u7 Z1992 7),(R Z5594 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z6652 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4595 u48 48) u112 112),(R (R Z7825 u99 99) u116 116),(R u71 Z332 71)⟩,⟨Z1378,(R Z5160 u84 84),Z1378,Z1378⟩,⟨Z2222,(R Z5727 u109 109),Z2222,Z2222⟩,⟨Z3382,Z6812,Z3382,Z3382⟩⟩,⟨⟨Z609,(R (R Z4814 u76 76) u93 93),Z609,Z609⟩,⟨(R u88 Z1650 88),Z5271,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u57 Z2512 57),Z5950,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R (R Z6999 u28 28) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),Z4927,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R (R (R Z5481 u48 48) u109 109) u112 112),Z1830,Z1830⟩,⟨(R u62 Z2789 62),Z6316,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3860,(R Z7421 u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,Z7485,(R u1 Z12 1)⟩,⟨Z897,(R Z4967 u93 93),Z897,Z897⟩,⟨Z1876,(R (R Z5517 u93 93) u117 117),Z1876,Z1876⟩,⟨(R u120 Z2907 120),(R Z6412 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4348,(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5094 u84 84) u109 109),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u120 Z2062 120),(R (R Z5628 u109 109) u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6729 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4666 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z5214 u109 109),Z1461,Z1461⟩,⟨Z2262,(R (R Z5772 u48 48) u112 112),Z2262,Z2262⟩,⟨Z3451,Z6848,Z3451,Z3451⟩⟩,⟨⟨(R u74 Z679 74),(R Z4844 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1726,(R Z5419 u93 93),Z1726,Z1726⟩,⟨(R (R Z2610 u116 116) u122 122),Z6041,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3707,Z7223,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4068 u93 93),Z7561,(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z4986,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R Z5542 u93 93),Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6480,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z285,(R (R Z4405 u93 93) u117 117),(R (R Z7757 u28 28) u116 116),Z285⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5116 u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2131 u109 109),Z5667,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6769 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4743 u76 76) u109 109),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u63 Z1557 63),Z5235,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2306,Z5809,Z2306,Z2306⟩,⟨Z3519,(R Z6865 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4877 u76 76) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,Z5437,Z1754,Z1754⟩,⟨(R (R Z2663 u99 99) u116 116),Z6184,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3756,Z7283,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4148 u84 84),(R (R Z7595 u28 28) u116 116),(R u65 Z64 65)⟩,⟨Z1038,Z5016,Z1038,Z1038⟩,⟨Z1971,(R (R (R Z5566 u48 48) u93 93) u112 112),Z1971,Z1971⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4528 u48 48) u112 112),(R (R Z7780 u99 99) u116 116),(R u71 Z319 71)⟩,⟨Z1361,(R (R (R Z5141 u48 48) u84 84) u112 112),Z1361,Z1361⟩,⟨(R u74 Z2180 74),Z5700,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3351,(R Z6796 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z543 u76 76),(R Z4778 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1606,(R Z5254 u117 117),Z1606,Z1606⟩,⟨(R (R Z2396 u109 109) u112 112),Z5855,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3593,Z6937,Z3593,Z3593⟩⟩,⟨⟨Z779,(R Z4911 u84 84),Z779,Z779⟩,⟨Z1818,Z5464,Z1818,Z1818⟩,⟨Z2731,Z6260,Z2731,Z2731⟩,⟨Z3806,(R (R Z7360 u28 28) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z157,(R Z4224 u109 109),(R Z7632 u116 116),Z157⟩,⟨(R Z1098 u24 24),(R Z5058 u84 84),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u7 Z1997 7),Z5602,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u127 127),Z6672,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4622 u48 48) u109 109) u112 112),(R (R Z7830 u99 99) u116 116),(R u7 Z336 7)⟩,⟨Z1388,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1388,Z1388⟩,⟨(R Z2236 u99 99),(R (R (R Z5734 u48 48) u112 112) u117 117),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3388,Z6817,Z3388,Z3388⟩⟩,⟨⟨Z621,(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R Z5278 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z5972,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7176,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),Z4931,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R (R Z5488 u48 48) u112 112),Z1834,Z1834⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6332,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3864,(R Z7448 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3990 u76 76),(R Z7491 u28 28),(R u1 Z16 1)⟩,⟨Z909,(R (R Z4971 u93 93) u109 109),Z909,Z909⟩,⟨Z1893,(R (R Z5524 u93 93) u109 109),Z1893,Z1893⟩,⟨(R u120 (R u88 Z2914 88) 120),Z6428,(R u120 (R u88 Z2914 88) 120),(R u120 (R u88 Z2914 88) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4372 u93 93),(R Z7743 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5098 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2075 120),(R (R Z5636 u48 48) u112 112),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3201 126),Z6752,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4688,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1471 u61 61),Z5220,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2276,Z5781,Z2276,Z2276⟩,⟨Z3470,Z6852,Z3470,Z3470⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4851 u76 76) u109 109),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1735,(R (R Z5423 u93 93) u109 109),Z1735,Z1735⟩,⟨Z2619,Z6056,Z2619,Z2619⟩,⟨Z3713,(R Z7248 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4095 u48 48) u112 112),(R Z7568 u28 28),(R u65 Z32 65)⟩,⟨Z969,(R (R Z4995 u48 48) u112 112),Z969,Z969⟩,⟨Z1942,(R Z5546 u93 93),Z1942,Z1942⟩,⟨(R u121 Z2956 121),(R Z6536 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z293,(R Z4416 u93 93),(R Z7762 u28 28),Z293⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5121 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2157,Z5674,Z2157,Z2157⟩,⟨Z3318,Z6774,Z3318,Z3318⟩⟩,⟨⟨Z499,(R (R Z4756 u76 76) u84 84),Z499,Z499⟩,⟨(R u63 Z1566 63),(R Z5239 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2318 u61 61),(R (R (R Z5821 u48 48) u109 109) u112 112),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3525,Z6871,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,Z5444,Z1759,Z1759⟩,⟨Z2669,Z6204,Z2669,Z2669⟩,⟨Z3778,(R Z7292 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4162 u48 48) u84 84) u112 112),(R Z7603 u116 116),(R u65 Z68 65)⟩,⟨Z1047,Z5027,Z1047,Z1047⟩,⟨Z1975,(R Z5572 u93 93),Z1975,Z1975⟩,⟨(R u57 Z3022 57),Z6608,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4548,(R Z7798 u99 99),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R Z5146 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,Z5711,Z2194,Z2194⟩,⟨Z3357,Z6803,Z3357,Z3357⟩⟩,⟨⟨Z553,(R (R Z4799 u76 76) u93 93),Z553,Z553⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z5261 u48 48) u112 112),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z5886,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3609,(R Z6969 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z798,(R Z4915 u84 84),Z798,Z798⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R Z2741 u61 61),Z6276,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3833,Z7398,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z162,Z4232,(R Z7648 u28 28),Z162⟩,⟨(R u88 Z1105 88),(R Z5063 u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u71 Z2018 71),(R Z5609 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6688,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4630 u109 109),(R Z7844 u116 116),(R u7 Z343 7)⟩,⟨Z1392,(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),Z1392,Z1392⟩,⟨(R Z2240 u99 99),Z5741,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3425,Z6823,Z3425,Z3425⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4826 u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1677 1),(R Z5287 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2556 u117 117),(R Z5992 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,(R Z7192 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R Z4952 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z5494,Z1838,Z1838⟩,⟨(R u126 Z2818 126),Z6352,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3874,(R Z7452 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4014 u76 76),(R Z7522 u28 28),(R u65 Z20 65)⟩,⟨Z926,(R (R Z4975 u93 93) u117 117),Z926,Z926⟩,⟨(R Z1919 u109 109),(R (R Z5528 u93 93) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2933 57),(R Z6444 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z247,(R (R (R Z4393 u48 48) u93 93) u112 112),(R (R Z7749 u28 28) u99 99),Z247⟩,⟨(R u71 Z1174 71),(R (R Z5105 u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z5645,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3228 63),(R Z6757 u99 99),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4716 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1509 62),(R Z5225 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z5792 u109 109) u117 117),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3488,(R Z6856 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z705,(R (R (R Z4861 u48 48) u76 76) u112 112),Z705,Z705⟩,⟨Z1743,(R (R Z5427 u93 93) u117 117),Z1743,Z1743⟩,⟨Z2632,(R Z6076 u99 99),Z2632,Z2632⟩,⟨Z3725,(R Z7256 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,Z7577,(R u1 Z36 1)⟩,⟨Z986,(R (R Z5005 u48 48) u112 112),Z986,Z986⟩,⟨Z1955,(R Z5553 u93 93),Z1955,Z1955⟩,⟨(R u121 Z2960 121),(R Z6560 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z297,Z4448,(R Z7767 u28 28),Z297⟩,⟨(R u121 Z1277 121),(R Z5128 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u10 10),(R Z5685 u109 109),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3325,Z6781,Z3325,Z3325⟩⟩,⟨⟨Z514,(R (R Z4770 u76 76) u93 93),Z514,Z514⟩,⟨Z1584,(R Z5243 u117 117),Z1584,Z1584⟩,⟨(R u62 Z2356 62),(R (R Z5828 u109 109) u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3534,Z6878,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),(R Z4889 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z5449,Z1763,Z1763⟩,⟨Z2676,Z6224,Z2676,Z2676⟩,⟨Z3784,(R Z7322 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4170 u84 84),(R Z7615 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5032 u109 109) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R Z5579 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z6632 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4568,Z7812,(R u71 Z328 71)⟩,⟨Z1374,(R Z5152 u84 84),Z1374,Z1374⟩,⟨Z2204,(R (R Z5718 u48 48) u112 112),Z2204,Z2204⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z599,(R (R (R Z4806 u48 48) u76 76) u112 112),Z599,Z599⟩,⟨Z1639,Z5266,Z1639,Z1639⟩,⟨(R (R Z2452 u112 112) u127 127),Z5918,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3615,(R Z6995 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4923 u93 93),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1826,Z5475,Z1826,Z1826⟩,⟨Z2772,Z6296,Z2772,Z2772⟩,⟨Z3841,Z7408,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z166,Z4320,Z7661,Z166⟩,⟨(R Z1127 u94 94),(R Z5068 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,(R Z5613 u117 117),Z2030,Z2030⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6712 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4644 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,(R Z5181 u84 84),Z1427,Z1427⟩,⟨Z2245,Z5759,Z2245,Z2245⟩,⟨Z3434,(R Z6840 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z654,(R (R Z4830 u76 76) u109 109),Z654,Z654⟩,⟨(R u65 Z1695 65),(R (R (R Z5294 u48 48) u112 112) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2581,Z6008,Z2581,Z2581⟩,⟨Z3665,Z7202,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z856 65),Z4956,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1862,(R Z5509 u93 93),Z1862,Z1862⟩,⟨(R u63 Z2839 63),Z6372,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3878,Z7465,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R Z7481 u116 116),(R u1 Z5 1)⟩,⟨Z877,Z4961,Z877,Z877⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R (R Z5514 u48 48) u93 93) u112 112),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u120 Z2857 120),(R Z6396 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4343 u48 48) u112 112),(R (R Z7734 u28 28) u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5091 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R (R Z5625 u48 48) u109 109) u112 112),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u62 Z3191 62),Z6722,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4656 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1455,Z5209,Z1455,Z1455⟩,⟨Z2256,(R (R Z5768 u48 48) u112 112),Z2256,Z2256⟩,⟨Z3445,(R Z6845 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z676,(R Z4836 u76 76),Z676,Z676⟩,⟨Z1720,(R Z5303 u117 117),Z1720,Z1720⟩,⟨Z2605,Z6028,Z2605,Z2605⟩,⟨Z3691,(R Z7217 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4030 u76 76),(R Z7548 u99 99),(R u65 Z25 65)⟩,⟨Z943,(R Z4983 u109 109),Z943,Z943⟩,⟨Z1924,(R Z5537 u93 93),Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z6468 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,(R Z4400 u93 93),(R Z7754 u28 28),Z268⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u121 Z2119 121),Z5661,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6762 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4740 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1553,(R Z5230 u93 93),Z1553,Z1553⟩,⟨Z2299,(R (R Z5800 u48 48) u112 112),Z2299,Z2299⟩,⟨Z3505,(R Z6861 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4869 u48 48) u76 76) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R (R Z2660 u99 99) u116 116),Z6172,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3752,Z7268,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4136 u84 84) u93 93),(R Z7592 u28 28),(R u1 Z45 1)⟩,⟨Z1027,(R Z5013 u109 109),Z1027,Z1027⟩,⟨Z1963,(R (R Z5561 u93 93) u109 109),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6580,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4496,Z7775,(R u7 Z316 7)⟩,⟨Z1341,(R Z5136 u84 84),Z1341,Z1341⟩,⟨Z2173,Z5693,Z2173,Z2173⟩,⟨Z3337,Z6788,Z3337,Z3337⟩⟩,⟨⟨Z538,(R Z4775 u76 76),Z538,Z538⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5251 u48 48) u112 112),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),(R (R Z5845 u48 48) u112 112),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3579,Z6904,Z3579,Z3579⟩⟩,⟨⟨Z754,(R Z4908 u84 84),Z754,Z754⟩,⟨Z1789,(R (R Z5457 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2722,Z6244,Z2722,Z2722⟩,⟨Z3801,(R Z7341 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4200 u93 93),Z7627,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5040 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5596,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z6656,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4596 u48 48) u112 112),(R Z7827 u99 99),(R u71 Z333 71)⟩,⟨Z1381,(R Z5163 u84 84),Z1381,Z1381⟩,⟨Z2225,(R (R Z5728 u109 109) u117 117),Z2225,Z2225⟩,⟨Z3384,Z6813,Z3384,Z3384⟩⟩,⟨⟨Z615,(R (R Z4816 u76 76) u93 93),Z615,Z615⟩,⟨(R u88 Z1652 88),(R Z5273 u117 117),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u57 Z2516 57),Z5956,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,(R Z7007 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),Z4928,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z5482 u109 109),Z1831,Z1831⟩,⟨(R u62 Z2790 62),Z6320,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3861,(R Z7444 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3918 u93 93),(R Z7486 u116 116),(R u1 Z13 1)⟩,⟨(R u90 Z899 90),(R Z4968 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1879,(R Z5519 u93 93),Z1879,Z1879⟩,⟨(R u120 (R u88 Z2908 88) 120),Z6416,(R u120 (R u88 Z2908 88) 120),(R u120 (R u88 Z2908 88) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4350,(R Z7740 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u120 Z2068 120),(R (R Z5632 u48 48) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3195 126),Z6748,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4667 u48 48) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1464,(R (R Z5215 u48 48) u112 112),Z1464,Z1464⟩,⟨(R Z2264 u48 48),Z5774,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3456,(R Z6849 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z680,(R (R Z4845 u76 76) u117 117),Z680,Z680⟩,⟨Z1729,(R Z5420 u93 93),Z1729,Z1729⟩,⟨(R Z2611 u122 122),Z6044,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3708,Z7224,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4080,(R Z7562 u116 116),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4987 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1933,(R (R Z5543 u93 93) u109 109),Z1933,Z1933⟩,⟨(R (R u57 Z2948 57) u61 61),Z6484,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z288,(R (R Z4406 u93 93) u117 117),(R Z7759 u28 28),Z288⟩,⟨Z1235,(R Z5117 u84 84),Z1235,Z1235⟩,⟨Z2136,(R Z5668 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3303 126),Z6770,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R (R Z4744 u48 48) u76 76) u112 112),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1558,Z5236,Z1558,Z1558⟩,⟨Z2310,(R (R (R Z5817 u48 48) u109 109) u112 112),Z2310,Z2310⟩,⟨Z3521,(R Z6866 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4878 u76 76) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5438,Z1755,Z1755⟩,⟨(R (R Z2664 u99 99) u116 116),Z6188,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3763,Z7287,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u84 84),(R Z7596 u28 28),(R u65 Z65 65)⟩,⟨Z1041,(R Z5017 u117 117),Z1041,Z1041⟩,⟨Z1972,(R (R (R Z5567 u48 48) u93 93) u112 112),Z1972,Z1972⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6596 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4532,(R Z7789 u116 116),(R u71 Z320 71)⟩,⟨(R Z1362 u28 28),(R Z5142 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2183 u122 122),(R Z5703 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3352,(R Z6799 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R Z544 u76 76),(R Z4779 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5256,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2401,(R Z5858 u117 117),Z2401,Z2401⟩,⟨Z3594,Z6947,Z3594,Z3594⟩⟩,⟨⟨(R Z780 u48 48),(R Z4912 u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1819,(R Z5465 u109 109),Z1819,Z1819⟩,⟨Z2735,Z6264,Z2735,Z2735⟩,⟨Z3820,Z7367,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4226 u48 48) u112 112),(R Z7643 u28 28),Z158⟩,⟨(R Z1100 u24 24),(R (R Z5059 u84 84) u93 93),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u71 Z2007 71),Z5603,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6676,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4623 u48 48) u109 109) u112 112),(R (R Z7832 u99 99) u116 116),(R u7 Z338 7)⟩,⟨Z1389,(R (R Z5170 u84 84) u109 109),Z1389,Z1389⟩,⟨(R Z2237 u99 99),(R (R Z5736 u48 48) u112 112),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3390,(R Z6819 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z623,(R (R Z4820 u76 76) u93 93),Z623,Z623⟩,⟨(R u1 Z1666 1),Z5283,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z5976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7178 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R (R Z5489 u48 48) u112 112),Z1835,Z1835⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6340,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3866,(R Z7449 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3996 u76 76) u93 93),Z7498,(R u1 Z17 1)⟩,⟨(R u90 Z910 90),(R (R (R Z4972 u48 48) u93 93) u112 112),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1894,(R (R (R Z5525 u48 48) u93 93) u112 112),Z1894,Z1894⟩,⟨(R u120 (R u88 Z2920 88) 120),Z6432,(R u120 (R u88 Z2920 88) 120),(R u120 (R u88 Z2920 88) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4380 u93 93),(R Z7744 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5100 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),Z5638,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u126 Z3202 126),(R Z6754 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4696 u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1472 u61 61),(R Z5222 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2282,(R Z5784 u117 117),Z2282,Z2282⟩,⟨Z3471,Z6853,Z3471,Z3471⟩⟩,⟨⟨(R u74 Z691 74),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1739,(R (R (R Z5424 u48 48) u93 93) u112 112),Z1739,Z1739⟩,⟨Z2620,(R Z6064 u28 28),Z2620,Z2620⟩,⟨Z3715,(R Z7253 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4096 u48 48) u112 112),(R Z7571 u99 99),(R u65 Z33 65)⟩,⟨Z973,(R Z4998 u117 117),Z973,Z973⟩,⟨Z1951,(R (R Z5547 u93 93) u117 117),Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,Z4432,(R Z7763 u28 28),Z294⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5122 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2159 u10 10),(R Z5676 u117 117),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3319,Z6776,Z3319,Z3319⟩⟩,⟨⟨Z503,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z503,Z503⟩,⟨(R u63 Z1568 63),(R (R Z5240 u48 48) u112 112),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2320 u61 61),(R Z5823 u109 109),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3528,Z6874,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,Z5445,Z1760,Z1760⟩,⟨Z2670,(R Z6208 u99 99),Z2670,Z2670⟩,⟨Z3780,Z7301,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z4163 u48 48) u84 84) u112 112),(R Z7612 u99 99),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1049,(R (R (R Z5029 u48 48) u109 109) u112 112),Z1049,Z1049⟩,⟨Z1976,(R (R Z5573 u93 93) u117 117),Z1976,Z1976⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6612,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4554,(R Z7799 u99 99),(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),(R (R Z5149 u84 84) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2196,Z5712,Z2196,Z2196⟩,⟨Z3359,(R Z6804 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z555,(R Z4800 u76 76),Z555,Z555⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),Z5262,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2449 u109 109) u112 112),Z5890,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3610,(R Z6972 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4916 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨(R Z2743 u61 61),Z6284,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3835,Z7399,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z163,(R Z4240 u117 117),(R Z7649 u28 28),Z163⟩,⟨(R u88 Z1106 88),(R (R Z5065 u84 84) u109 109),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u71 Z2019 71),(R (R Z5610 u48 48) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6692,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4632 u109 109),(R Z7849 u116 116),(R u71 Z361 71)⟩,⟨Z1393,(R (R (R Z5176 u48 48) u84 84) u112 112),Z1393,Z1393⟩,⟨(R Z2241 u99 99),(R Z5743 u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3427,Z6826,Z3427,Z3427⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4827 u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1678 1),(R (R Z5288 u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2560,Z5996,Z2560,Z2560⟩,⟨Z3651,Z7193,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),Z4953,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1855,(R Z5495 u117 117),Z1855,Z1855⟩,⟨Z2825,Z6356,Z2825,Z2825⟩,⟨Z3875,Z7457,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4022 u48 48) u76 76) u112 112),(R (R Z7529 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z938,(R Z4977 u93 93),Z938,Z938⟩,⟨(R Z1920 u117 117),(R Z5530 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2936 57),Z6448,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z261,(R (R (R Z4394 u48 48) u93 93) u112 112),(R (R Z7750 u28 28) u99 99),Z261⟩,⟨(R u71 Z1175 71),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R (R Z5656 u48 48) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3229 63),Z6758,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4734 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1510 62),(R Z5226 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2292 u76 76),(R Z5794 u109 109),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3498,Z6857,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R Z4862 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z5429 u93 93),Z1744,Z1744⟩,⟨Z2634,Z6080,Z2634,Z2634⟩,⟨Z3733,(R Z7258 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4124 u84 84),(R Z7588 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z992 u24 24) u28 28),Z5006,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1956,(R (R Z5555 u93 93) u117 117),Z1956,Z1956⟩,⟨(R u121 Z2961 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z298,(R Z4454 u117 117),(R (R Z7768 u28 28) u116 116),Z298⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5129 u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u74 Z2166 74),(R (R Z5687 u48 48) u112 112),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3326,(R Z6783 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z515,(R Z4771 u76 76),Z515,Z515⟩,⟨Z1585,Z5245,Z1585,Z1585⟩,⟨(R u62 Z2358 62),(R (R Z5838 u48 48) u112 112),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3572,(R Z6879 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4890 u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z5450 u117 117),Z1764,Z1764⟩,⟨Z2680,(R Z6228 u116 116),Z2680,Z2680⟩,⟨Z3786,(R Z7333 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4176 u84 84) u117 117),(R (R Z7616 u99 99) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5034 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z5588,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R Z6636 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4584,(R Z7813 u116 116),(R u71 Z329 71)⟩,⟨Z1375,(R (R Z5153 u84 84) u117 117),Z1375,Z1375⟩,⟨Z2207,Z5723,Z2207,Z2207⟩,⟨Z3376,Z6809,Z3376,Z3376⟩⟩,⟨⟨Z602,(R Z4807 u76 76),Z602,Z602⟩,⟨(R u88 Z1640 88),Z5268,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5926 u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3616,(R Z6996 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4924,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1827,Z5476,Z1827,Z1827⟩,⟨(R u62 Z2777 62),Z6300,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3854,(R Z7409 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z180,Z4328,(R Z7672 u99 99),Z180⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨(R Z2052 u48 48),Z5615,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6714,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4650 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1433 90),(R (R Z5183 u84 84) u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2246,(R (R (R Z5761 u48 48) u109 109) u112 112),Z2246,Z2246⟩,⟨Z3437,(R (R Z6841 u28 28) u99 99),Z3437,Z3437⟩⟩,⟨⟨Z656,(R (R (R Z4831 u48 48) u76 76) u112 112),Z656,Z656⟩,⟨(R u65 Z1703 65),(R (R Z5296 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z6012,Z2582,Z2582⟩,⟨Z3666,Z7203,Z3666,Z3666⟩⟩,⟨⟨Z859,Z4957,Z859,Z859⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5510 u93 93),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u63 Z2840 63),(R Z6376 u99 99),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3879,(R Z7466 u116 116),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,Z7483,(R u1 Z6 1)⟩,⟨(R Z885 u26 26),Z4964,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1870 u116 116),(R Z5515 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2858 120),Z6400,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4344 u48 48) u112 112),(R Z7737 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5092 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R Z5626 u109 109),Z2057,Z2057⟩,⟨(R u62 Z3192 62),Z6725,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R (R Z4658 u48 48) u112 112) u117 117),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1458,Z5210,Z1458,Z1458⟩,⟨Z2257,(R (R Z5769 u48 48) u112 112),Z2257,Z2257⟩,⟨Z3446,(R (R Z6846 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z677 u10 10),(R Z4838 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1723,(R Z5308 u117 117),Z1723,Z1723⟩,⟨(R (R Z2607 u116 116) u122 122),Z6036,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3696,Z7218,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4052 u84 84),Z7557,(R u65 Z26 65)⟩,⟨Z958,(R (R Z4984 u48 48) u112 112),Z958,Z958⟩,⟨Z1925,(R (R Z5538 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z6472,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R Z4402 u93 93),(R Z7755 u28 28),Z269⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5113 u84 84) u93 93),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u121 Z2123 121),(R (R Z5665 u48 48) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6763,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4741 u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1554,(R (R Z5231 u93 93) u117 117),Z1554,Z1554⟩,⟨Z2302,Z5802,Z2302,Z2302⟩,⟨Z3512,Z6862,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z719 7),(R Z4870 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R Z5435 u109 109),Z1752,Z1752⟩,⟨(R Z2661 u116 116),Z6176,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3753,(R Z7275 u99 99),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4140 u84 84),(R Z7593 u28 28),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5014 u48 48) u112 112),Z1032,Z1032⟩,⟨Z1965,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1965,Z1965⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6584,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4524 u109 109),(R Z7778 u99 99),(R u7 Z317 7)⟩,⟨Z1355,(R Z5138 u84 84),Z1355,Z1355⟩,⟨(R u74 Z2175 74),(R Z5694 u117 117),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3339,Z6790,Z3339,Z3339⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4776 u76 76) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1604 u127 127),Z5252,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,Z6920,Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z4909 u84 84),Z758,Z758⟩,⟨Z1790,Z5458,Z1790,Z1790⟩,⟨Z2723,Z6248,Z2723,Z2723⟩,⟨Z3803,(R Z7354 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4206,(R Z7628 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R Z5043 u117 117),Z1086,Z1086⟩,⟨(R u7 Z1995 7),(R Z5600 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z6664,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z334,Z4602,(R (R Z7828 u99 99) u116 116),Z334⟩,⟨Z1384,(R (R (R (R Z5165 u48 48) u84 84) u109 109) u112 112),Z1384,Z1384⟩,⟨Z2228,(R (R Z5732 u48 48) u112 112),Z2228,Z2228⟩,⟨Z3385,Z6815,Z3385,Z3385⟩⟩,⟨⟨Z618,(R (R Z4817 u76 76) u93 93),Z618,Z618⟩,⟨(R Z1655 u94 94),Z5275,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2518 57),Z5964,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7029 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z828 1),(R Z4929 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1832,(R Z5483 u109 109),Z1832,Z1832⟩,⟨(R u62 Z2792 62),(R Z6324 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3862,(R Z7445 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3978 u76 76) u84 84),(R Z7488 u116 116),(R u1 Z14 1)⟩,⟨(R u90 Z907 90),(R Z4969 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1885,(R Z5522 u93 93),Z1885,Z1885⟩,⟨(R u120 Z2912 120),Z6420,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4352,(R (R Z7741 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5096 u84 84),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2069,(R (R Z5633 u48 48) u112 112),Z2069,Z2069⟩,⟨(R u126 Z3197 126),Z6750,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4668 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1469 u61 61),Z5216,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2270,(R Z5775 u117 117),Z2270,Z2270⟩,⟨Z3458,Z6850,Z3458,Z3458⟩⟩,⟨⟨(R u74 Z683 74),(R Z4847 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1732,(R Z5421 u93 93),Z1732,Z1732⟩,⟨(R (R Z2612 u116 116) u122 122),Z6048,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3710,(R Z7225 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4092 u109 109),(R Z7564 u116 116),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z4989,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1934,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1934,Z1934⟩,⟨(R u121 Z2954 121),(R Z6488 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z291,(R (R Z4407 u93 93) u117 117),(R Z7760 u28 28),Z291⟩,⟨(R u57 Z1248 57),(R (R Z5119 u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2141,Z5670,Z2141,Z2141⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6772 u99 99),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z493,(R Z4749 u76 76),Z493,Z493⟩,⟨(R u63 Z1560 63),Z5237,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2313,(R (R (R Z5818 u48 48) u109 109) u112 112),Z2313,Z2313⟩,⟨Z3522,(R (R Z6867 u99 99) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z5439 u117 117),Z1757,Z1757⟩,⟨(R Z2665 u99 99),(R Z6196 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3775,(R Z7288 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4156 u84 84),Z7597,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1044,Z5019,Z1044,Z1044⟩,⟨Z1973,(R (R (R (R Z5568 u48 48) u93 93) u112 112) u117 117),Z1973,Z1973⟩,⟨(R u57 Z3020 57),Z6600,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4536,Z7791,(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z5143 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,(R Z5709 u109 109),Z2189,Z2189⟩,⟨Z3353,Z6800,Z3353,Z3353⟩⟩,⟨⟨Z545,(R (R Z4780 u76 76) u117 117),Z545,Z545⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5258,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u63 Z2413 63),Z5874,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3595,(R Z6957 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4913 u84 84) u109 109),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1820,(R (R Z5466 u48 48) u112 112),Z1820,Z1820⟩,⟨Z2738,(R Z6268 u99 99),Z2738,Z2738⟩,⟨Z3823,Z7392,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4227 u48 48) u112 112),(R Z7646 u28 28),Z159⟩,⟨(R Z1102 u24 24),(R Z5060 u84 84),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u71 Z2012 71),(R Z5604 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3092 u64 64),Z6680,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4624 u48 48) u109 109) u112 112),Z7837,(R u7 Z339 7)⟩,⟨Z1390,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1390,Z1390⟩,⟨Z2238,Z5738,Z2238,Z2238⟩,⟨Z3422,Z6820,Z3422,Z3422⟩⟩,⟨⟨Z625,(R (R (R Z4822 u76 76) u93 93) u117 117),Z625,Z625⟩,⟨(R u1 Z1668 1),(R (R (R Z5285 u48 48) u109 109) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2547 121),Z5980,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7179,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z4933 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,(R (R (R Z5490 u48 48) u112 112) u117 117),Z1836,Z1836⟩,⟨(R u126 Z2815 126),(R Z6344 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3868,(R Z7450 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4000 u76 76),Z7500,(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z4973 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1895,(R Z5526 u93 93),Z1895,Z1895⟩,⟨(R u120 (R u88 Z2924 88) 120),Z6440,(R u120 (R u88 Z2924 88) 120),(R u120 (R u88 Z2924 88) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4384 u93 93),(R Z7745 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5102 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5639 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z6755,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4702,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1473 u61 61),(R Z5223 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2289 u112 112),(R (R (R Z5789 u48 48) u109 109) u112 112),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3472,(R Z6854 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u74 Z696 74),(R Z4854 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1740,(R Z5425 u93 93),Z1740,Z1740⟩,⟨Z2623,Z6068,Z2623,Z2623⟩,⟨Z3716,(R Z7254 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4100,Z7572,(R u65 Z34 65)⟩,⟨Z974,Z5002,Z974,Z974⟩,⟨Z1952,(R (R Z5551 u93 93) u109 109),Z1952,Z1952⟩,⟨(R u121 Z2958 121),(R Z6548 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z295,(R (R Z4442 u48 48) u112 112),(R (R Z7764 u28 28) u116 116),Z295⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5123 u84 84) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2160 u10 10),(R (R (R Z5680 u48 48) u109 109) u112 112),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3321,Z6779,Z3321,Z3321⟩⟩,⟨⟨Z509,(R (R Z4762 u76 76) u84 84),Z509,Z509⟩,⟨(R u63 Z1571 63),Z5241,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2348,(R (R Z5824 u109 109) u117 117),Z2348,Z2348⟩,⟨Z3530,Z6875,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,(R (R Z5447 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2674,Z6212,Z2674,Z2674⟩,⟨Z3782,Z7308,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z4164 u48 48) u84 84) u112 112),(R Z7613 u99 99),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1050,(R Z5030 u109 109),Z1050,Z1050⟩,⟨Z1977,(R Z5575 u93 93),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6620,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4562 u48 48) u112 112),(R (R Z7801 u99 99) u116 116),(R u71 Z326 71)⟩,⟨Z1372,(R (R (R Z5150 u48 48) u84 84) u112 112),Z1372,Z1372⟩,⟨Z2198,(R Z5713 u117 117),Z2198,Z2198⟩,⟨Z3372,Z6805,Z3372,Z3372⟩⟩,⟨⟨Z564,(R Z4801 u76 76),Z564,Z564⟩,⟨(R u88 Z1637 88),Z5263,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z5898,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4919 u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1824,(R Z5473 u109 109),Z1824,Z1824⟩,⟨(R Z2744 u61 61),(R Z6288 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3837,(R Z7401 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z164,Z4248,(R (R Z7650 u28 28) u116 116),Z164⟩,⟨(R u88 Z1114 88),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u71 Z2023 71),Z5611,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3107,(R Z6704 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4633 u109 109) u117 117),(R Z7851 u116 116),(R u71 Z362 71)⟩,⟨(R u90 Z1421 90),(R Z5178 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2242,(R Z5748 u117 117),Z2242,Z2242⟩,⟨Z3428,Z6828,Z3428,Z3428⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4828 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5292 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2561,Z6000,Z2561,Z2561⟩,⟨Z3661,Z7199,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z853 65),Z4954,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1857,Z5497,Z1857,Z1857⟩,⟨(R u63 Z2836 63),(R Z6364 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3876,(R Z7461 u99 99),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4023 u48 48) u76 76) u112 112),Z7535,(R u65 Z22 65)⟩,⟨Z940,Z4979,Z940,Z940⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5534 u93 93) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2937 57),(R Z6456 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z262,(R (R (R Z4396 u48 48) u93 93) u112 112),(R (R Z7751 u28 28) u99 99),Z262⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2105,Z5657,Z2105,Z2105⟩,⟨(R u63 Z3230 63),Z6759,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4737 u76 76) u93 93),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u62 Z1515 62),(R (R Z5227 u93 93) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5796 u48 48) u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3500,Z6858,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R Z4863 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5431,Z1746,Z1746⟩,⟨Z2635,Z6084,Z2635,Z2635⟩,⟨Z3735,Z7261,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4130 u84 84),(R Z7589 u28 28),(R u1 Z39 1)⟩,⟨(R Z994 u28 28),Z5007,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1957,(R Z5557 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z6568 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4456 u117 117),Z7771,(R u7 Z305 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2167,(R (R Z5688 u48 48) u112 112),Z2167,Z2167⟩,⟨Z3327,Z6784,Z3327,Z3327⟩⟩,⟨⟨Z518,(R Z4772 u76 76),Z518,Z518⟩,⟨(R Z1600 u93 93),Z5247,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2365 62),(R (R (R Z5839 u48 48) u112 112) u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3574,(R Z6881 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R Z4904 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,Z5452,Z1773,Z1773⟩,⟨Z2681,Z6232,Z2681,Z2681⟩,⟨Z3787,Z7334,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4184 u84 84),Z7622,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5036 u48 48) u112 112),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5591 u48 48) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z6644 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4590 u109 109),(R Z7822 u99 99),(R u71 Z330 71)⟩,⟨Z1376,(R (R Z5157 u84 84) u109 109),Z1376,Z1376⟩,⟨Z2212,(R (R (R Z5725 u48 48) u109 109) u112 112),Z2212,Z2212⟩,⟨Z3378,Z6810,Z3378,Z3378⟩⟩,⟨⟨Z605,(R Z4808 u76 76),Z605,Z605⟩,⟨Z1642,(R Z5269 u109 109),Z1642,Z1642⟩,⟨Z2507,Z5934,Z2507,Z2507⟩,⟨Z3617,(R Z6997 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z811,Z4925,Z811,Z811⟩,⟨Z1828,(R Z5477 u117 117),Z1828,Z1828⟩,⟨(R u62 Z2780 62),Z6304,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3858,(R Z7413 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4334,(R Z7676 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5088 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),(R Z5617 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3120 u122 122),Z6715,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4652 u48 48) u112 112),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5185 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2250,(R Z5762 u109 109),Z2250,Z2250⟩,⟨Z3439,(R Z6842 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z661,(R Z4832 u76 76),Z661,Z661⟩,⟨(R u65 Z1704 65),Z5298,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,Z6016,Z2585,Z2585⟩,⟨Z3668,Z7211,Z3668,Z3668⟩⟩,⟨⟨Z864,(R Z4958 u109 109),Z864,Z864⟩,⟨(R Z1866 u99 99),(R Z5511 u93 93),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u63 Z2842 63),Z6380,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3880,(R Z7469 u99 99),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38094 ok38094)
