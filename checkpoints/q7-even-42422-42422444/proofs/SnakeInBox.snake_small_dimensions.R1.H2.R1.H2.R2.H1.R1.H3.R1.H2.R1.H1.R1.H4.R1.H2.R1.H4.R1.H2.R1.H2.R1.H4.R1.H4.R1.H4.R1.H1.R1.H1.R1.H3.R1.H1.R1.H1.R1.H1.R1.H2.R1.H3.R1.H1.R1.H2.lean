import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s35180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959367) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 9150611975841031946284) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 8855464099248444571744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369535652) (lf 909809593067487254) (lf 15369535652) (lf 15369535652))) (node (node (lf 9740205143287027277830) (lf 1053944576715079738) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26391299309580) (lf 7379562422871689527354) (lf 26391299309580) (lf 26391299309580)) (node (lf 14027432133) (lf 7305631303900850290696) (lf 14027432133) (lf 14027432133)) (node (lf 110621361574202983892762670) (lf 8191237162221244547104) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 1117012562409111563) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 9372062987713613070400) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 7305577262904345001996) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 972888581327110182) (lf 2023655) (lf 2023655))) (node (node (lf 1744994316) (lf 1080973869248479256) (lf 1744994316) (lf 1744994316)) (node (lf 106115288670369) (lf 9372062994310682837068) (lf 106115288670369) (lf 106115288670369)) (node (lf 52232909938767) (lf 972865490374623252) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178789) (lf 108858631045182) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335429) (lf 125353654517784) (lf 1335429) (lf 1335429)) (node (lf 1324114368627269638) (lf 900818887292551220) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 119310502125765) (lf 9150639028225121796196) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108012517094375590) (lf 118757322981398) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017446539126980612) (lf 1116998270033264704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1008908577555529786) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 7305676339897124077576) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452463) (lf 8781650066171335786528) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 1117018060974129252) (lf 14161240211) (lf 14161240211)) (node (lf 12416606375) (lf 9150539933640156676168) (lf 12416606375) (lf 12416606375)) (node (lf 14295802005) (lf 828750301761896460) (lf 14295802005) (lf 14295802005)) (node (lf 69826907979838) (lf 7305793452179133595690) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10671579287) (lf 126450683002904) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 8855473099850629562452) (lf 15235342531) (lf 15235342531)) (node (lf 1144036915530023070) (lf 101165002375188) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211569) (lf 909835983359918150) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 981883680853770292) (lf 11879620745) (lf 11879620745)) (node (lf 58829040083011) (lf 6272523563778688778248) (lf 58829040083011) (lf 58829040083011)) (node (lf 13282196226605860028488) (lf 118759605092378) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1302673) (lf 1117004867103031372) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 8043681241621995257920) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 118756383113224) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 7453367401470543560740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087049461892) (lf 1117024658312331376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2039993) (lf 8412724213885960978504) (lf 2039993) (lf 2039993)) (node (lf 136354476007624) (lf 882806691430170636) (lf 136354476007624) (lf 136354476007624)) (node (lf 3350935) (lf 7674737344151785357360) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 1144039658134208536) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 1144037459110920278) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709622460577) (lf 972886381095862292) (lf 123709622460577) (lf 123709622460577)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 1080962874132037639) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 9150593965840568942644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 666607518621007880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 7453232291282698944544) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 131950455947350) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 1144019866924793920) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724066449) (lf 936823496263729160) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 6107389979) (lf 1053944574500093976) (lf 6107389979) (lf 6107389979)) (node (lf 102816283967642) (lf 9150639012831959007304) (lf 102816283967642) (lf 102816283967642)) (node (lf 999919527894007962) (lf 8781559983183671934988) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 1071965575314260038) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 918828887755554860) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 8855446081551400173658) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772475619) (lf 7453178242589612261398) (lf 15772475619) (lf 15772475619)) (lf 3244383)))) (node (node (node (node (lf 548869) (lf 109960223064088) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 9150666019036560490540) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 9150621011627589025888) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 7674728322658879438870) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 1116994971498381370) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 7822320309438543102010) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 720650714149552136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090799) (lf 972886381901168672) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 1035951068658057312) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8412634141893413404744) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 8191020978444014092300) (lf 14698569923) (lf 14698569923)) (node (lf 991350) (lf 8191291208715307974694) (lf 991350) (lf 991350))) (node (node (lf 2214846487) (lf 1035940071326973976) (lf 2214846487) (lf 2214846487)) (node (lf 106115221553312) (lf 1144030862041071700) (lf 106115221553312) (lf 106115221553312)) (node (lf 105784551419033653416149022) (lf 828752501322055700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 111057654333502) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 128652189450264) (lf 1597575) (lf 1597575)) (node (lf 1433767) (lf 8486403092794760036404) (lf 1433767) (lf 1433767)) (node (lf 119310502125705) (lf 9372063007504822370404) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755045) (lf 7453205266386399789082) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 1026930675532202056) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 8412724206189379584058) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 7231916385199915925512) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762365821102) (lf 765702100767555620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801122323) (lf 1080990363466727526) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577405079) (lf 1026930672914841672) (lf 16577405079) (lf 16577405079)) (node (lf 65426780905495) (lf 8191075021639542636556) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114775774) (lf 891806191687614506) (lf 17114775774) (lf 17114775774))) (node (node (lf 1318945) (lf 1008926169741606936) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9150639019429028773972) (lf 1613893) (lf 1613893)) (node (lf 6510329888) (lf 936849887495585812) (lf 6510329888) (lf 6510329888)) (node (lf 3326257) (lf 999917877820375110) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483200005) (lf 1080958477897957420) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275492) (lf 1053941275965440052) (lf 101166882275492) (lf 101166882275492)) (node (lf 99739700883462732043010058) (lf 972854494452875272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 60480320978986) (lf 882790196339834906) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1433739) (lf 1035944469373550603) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 8855337980866691924032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 8191237149027105013768) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124760752) (lf 7674755351953225105444) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256524826167014998022) (lf 1116987273641295896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 9150593976835685220424) (lf 1531963) (lf 1531963)) (node (lf 51683154083914) (lf 999900281742016524) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260681) (lf 118759067811888) (lf 3260681) (lf 3260681))) (node (node (lf 123158188531870) (lf 1117024657037197336) (lf 123158188531870) (lf 123158188531870)) (node (lf 117111747322053) (lf 1117018059967332438) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 972888580119150612) (lf 7181475939) (lf 7181475939)) (lf 3293511))) (node (node (node (lf 319495) (lf 1116991672695062580) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 9150611980239078457396) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 7453160220494521352200) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929839) (lf 828755800662294560) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957257) (lf 136347495612427) (lf 5435957257) (lf 5435957257)) (node (lf 16174686353) (lf 9150566950839874437184) (lf 16174686353) (lf 16174686353)) (node (lf 123709085524113) (lf 999873891047030792) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 118759605190694) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 981890277923356696) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956079) (lf 9372062992111659581512) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843413) (lf 675621314945531924) (lf 1843413) (lf 1843413)) (node (lf 3227927) (lf 118761215950928) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 9150503889449974857772) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 8855464095949909688410) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772442787) (lf 972865490508840982) (lf 15772442787) (lf 15772442787)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 116557292929048) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 8412553066105004310580) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 9371999954911015813216) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 972886381230080022) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 1026926277485690944) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 8412616119798322495546) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 828753600028393480) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735759) (lf 972888580924456992) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 1117015860944044039) (lf 10134659219) (lf 10134659219)) (node (lf 29140413874196) (lf 9150503904843137646664) (lf 29140413874196) (lf 29140413874196)) (node (lf 5704925252) (lf 972859992279531532) (lf 5704925252) (lf 5704925252)) (node (lf 16712122552) (lf 972874287944171562) (lf 16712122552) (lf 16712122552))) (node (node (lf 4228112411) (lf 1035944469373550616) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8634085149367948017748) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 738671709728833556) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 972886384317087812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 136347495104523) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 8855355988668131672116) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013001) (lf 9372063008604333998182) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500755017) (lf 7453223280784909303834) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253969) (lf 1117002667811340360) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 9371972912422530613306) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 909828288926007304) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 8781415881189735350308) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3556941829) (lf 1117019160754192486) (lf 3556941829) (lf 3556941829)) (node (lf 1107986675349635222) (lf 1144024264971305032) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123709622493385) (lf 828753600296828940) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 8191264189316566958122) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 1144034160575987736) (lf 4362346521) (lf 4362346521)) (node (lf 55530505183301) (lf 9372062998708729348180) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321425) (lf 1071957876316946452) (lf 15101321425) (lf 15101321425)) (node (lf 3244351) (lf 972891882277961802) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 900818890849321012) (lf 10000343173) (lf 10000343173)) (node (lf 101166882259080) (lf 8412697181293080428596) (lf 101166882259080) (lf 101166882259080)) (node (lf 129207314784459) (lf 6272559592575707807752) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 7674755346455666966554) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 8043735284817523802176) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461164236816) (lf 7674737322161552801800) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974899) (lf 7231889380094826070054) (lf 974899) (lf 974899))) (node (node (lf 10671546515) (lf 1026919677798285336) (lf 10671546515) (lf 10671546515)) (node (lf 34088820293674) (lf 8855464086054305038408) (lf 34088820293674) (lf 34088820293674)) (node (lf 14967070923) (lf 7453376395475658784780) (lf 14967070923) (lf 14967070923)) (node (lf 3195149) (lf 891820490707484740) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 7084387488397454164012) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1144040757645852758) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 972891878654083092) (lf 6913024067) (lf 6913024067)) (lf 3244363))) (node (node (node (lf 1368199) (lf 900822189384204346) (lf 1368199) (lf 1368199)) (node (lf 8633913990596238000266) (lf 9150620987438333214772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336164282380) (lf 675614717875765256) (lf 42336164282380) (lf 42336164282380)) (node (lf 69826572574767) (lf 118759605141536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731940489) (lf 139646433148939) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 9150611986836148224064) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 5903624713299868942348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800679) (lf 909818389160509478) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983751221386) (lf 1116998268757737496) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11732696719620923834398) (lf 9150566957436944203852) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 130856380727406) (lf 3162395) (lf 3162395))) (node (node (lf 55528357404707) (lf 8486484153190006341676) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687948871) (lf 8855491117547673960538) (lf 56630687948871) (lf 56630687948871)) (node (lf 57181383442500) (lf 972868789043773462) (lf 57181383442500) (lf 57181383442500)) (lf 3260783)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096296984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8412580087702768582708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 8855473108646722584676) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 8191264178321450680342) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 1080969473014235200) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 9150485882748046737466) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 972868788104249352) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 972891879459389472) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 1035953267681312868) (lf 10403111059) (lf 10403111059)) (node (lf 101167217918116) (lf 8412670170690432434248) (lf 101167217918116) (lf 101167217918116)) (node (lf 119311307530389) (lf 7305604284502109274124) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089087) (lf 118759605223466) (lf 2089087) (lf 2089087))) (node (node (lf 6375858207) (lf 1144030862041055256) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 8855464092651374805076) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 828755799856988180) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 936856481612562500) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 837764098019508268) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 8634031088580233429044) (lf 12416589991) (lf 12416589991)) (node (lf 972891882211803272) (lf 9372063014101892137072) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66528037642313) (lf 8781415875692177211418) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647215) (lf 981896878281670732) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 9372062984415078187066) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434573) (lf 101164197412872) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129789796432) (lf 118759605174308) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 98966046916740) (lf 1117021358502264839) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515701) (lf 8634058121173113978952) (lf 1515701) (lf 1515701)) (node (lf 1117015867454554312) (lf 7453250294686092181516) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260675) (lf 1071957878195994672) (lf 3260675) (lf 3260675))) (node (node (lf 6510092321) (lf 1144037459110920216) (lf 6510092321) (lf 6510092321)) (node (lf 55530505150469) (lf 1117012562409111638) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025113761) (lf 8191237155624174780436) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 130856380121192) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 981883684142137396) (lf 11074117765) (lf 11074117765)) (node (lf 58827831861283) (lf 9371927873127721943092) (lf 58827831861283) (lf 58827831861283)) (node (lf 8043708269824413548682) (lf 7453151213295266594824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857656139946) (lf 8781559990880253329434) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7600842271574581133446) (lf 125353386082390) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 981890277923536960) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595529) (lf 7674755336560062316552) (lf 132505178595529) (lf 132505178595529)) (node (lf 64877763379250) (lf 828759099599880230) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 18143619768329) (lf 1116991671687872536) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550815914) (lf 8855473093253559795784) (lf 12550815914) (lf 12550815914)) (node (lf 122610245066955) (lf 891789699013197836) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 909835988728627270) (lf 3162383) (lf 3162383))) (node (node (lf 6644080675) (lf 7822320301741961707564) (lf 6644080675) (lf 6644080675)) (node (lf 7822338331541218279556) (lf 1117024657037197398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 118757188763668) (lf 15504023779) (lf 15504023779)) (lf 3211601))) (node (node (node (lf 9739988966106397196292) (lf 981886982677020730) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 9371999930721760002100) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 7453178234893030866952) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324271) (lf 118757993725984) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10805715081) (lf 1035947770391609434) (lf 10805715081) (lf 10805715081)) (node (lf 1482931) (lf 8855491103254022799424) (lf 1482931) (lf 1482931)) (node (lf 8855446076609772716176) (lf 6493920523659648335884) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712130791) (lf 7674737338654227218470) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111373) (lf 981894675969933336) (lf 1812111373) (lf 1812111373)) (node (lf 4362584112) (lf 9150621000632472748108) (lf 4362584112) (lf 4362584112)) (node (lf 69825498701911) (lf 828750302298767380) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 909834881834975294) (lf 3293467) (lf 3293467))) (node (node (lf 55528357404677) (lf 8486511174787770613804) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768159698950) (lf 9372026973210245202010) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369781444) (lf 909828289865531414) (lf 15369781444) (lf 15369781444)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 94567328481304) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 9150620983040286703660) (lf 12148056227) (lf 12148056227)) (node (lf 1035937878814244998) (lf 9150612004428334268512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 118757322637334) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 1080966174479351866) (lf 13490004101) (lf 13490004101)) (node (lf 24741830492172) (lf 8043645209526441345082) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912724033677) (lf 7453205256490795139080) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090855) (lf 882793494874718240) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027202705) (lf 1117012563684425818) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 7822338331533634011208) (lf 1466531) (lf 1466531)) (node (lf 14698586323) (lf 7453151215494289850380) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 8191264187117543702566) (lf 2039929) (lf 2039929))) (node (node (lf 2147647500) (lf 1117002666804314136) (lf 2147647500) (lf 2147647500)) (node (lf 12953518256) (lf 1008922871206690900) (lf 12953518256) (lf 12953518256)) (node (lf 69825364451415) (lf 8191075026037589147668) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 936859778536783934) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 126452897726488) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8043681235024925491252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 9371999957110039068772) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720617126) (lf 6272613645666841002010) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 954873081494143048) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 1026922976333447226) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 7453250292487068925960) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762366017742) (lf 828753601907441700) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 1117018061242564708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606359) (lf 9371900862525073948744) (lf 12416606359) (lf 12416606359)) (node (lf 972894631594852500) (lf 7305631306099873546252) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204310388959) (lf 7453367404769078444074) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579355) (lf 131948912230424) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 9150621005030519259220) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 882806691967041556) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 972891882009526342) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 1008900883859898412) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 1008905279020646452) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 6493884492663606050824) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 909811792090742810) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 116557292945492) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 8265042170506912530496) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 7305793433487435923464) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175186128) (lf 7453376408669798318116) (lf 16175186128) (lf 16175186128))) (node (node (lf 116560313360516) (lf 1144050653250650119) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953526453) (lf 8486511190180933402696) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454554312) (lf 909828289194442764) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178761) (lf 972886382974910512) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454609) (lf 1080990361923141656) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 1035953265466703958) (lf 125907571876035) (lf 125907571876035)) (node (lf 1013431976446263456) (lf 8191246162823429537812) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591))) (node (node (node (lf 1105927) (lf 1080962874132037643) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 8486529193584326639668) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 828744803935240200) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 7674593220167616217120) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957261) (lf 131950724382806) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 8486484164185122619456) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 999917873659625480) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 1116994970222805016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 9371999941716876279880) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843419) (lf 828744804740546580) (lf 1843419) (lf 1843419)) (node (lf 3326223) (lf 936859785516154954) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 8412634126500250615852) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 828750302432985110) (lf 15504007363) (lf 15504007363)) (lf 3277151)))) (node (node (node (node (lf 548871) (lf 109960491499544) (lf 548871) (lf 548871)) (node (lf 11611185285) (lf 9372062976718496792620) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 9371981940512506298464) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 882787997316579350) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 918839886428602432) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 900822185827434554) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 6272631650169745866760) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 8191246169420499304480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812111379) (lf 1035951066443415563) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8486421118188385828936) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 666609717644263436) (lf 14698569875) (lf 14698569875)) (node (lf 991336) (lf 118758396723238) (lf 991336) (lf 991336))) (node (node (lf 4228128799) (lf 1117004865827602456) (lf 4228128799) (lf 4228128799)) (node (lf 106115221553312) (lf 8634058127770183745620) (lf 106115221553312) (lf 106115221553312)) (node (lf 105785658228184424664121374) (lf 7305649324896429572116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 1071967769371164734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 131950455947288) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 8633977045384704884788) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013061) (lf 9150639029324633423974) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731273498697) (lf 972865490777276442) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891648401546) (lf 1035937874518523976) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468967) (lf 9150593969139103825978) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 972874285662470152) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762097385646) (lf 7305676355290286866468) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3556974613) (lf 1080990363735162982) (lf 3556974613) (lf 3556974613)) (node (lf 101167016493206) (lf 1035937872303800392) (lf 101167016493206) (lf 101167016493206)) (node (lf 531476438915366982) (lf 828752500785184780) (lf 531476438915366982) (lf 531476438915366982)) (node (lf 17114710238) (lf 8781541985277836836906) (lf 17114710238) (lf 17114710238))) (node (node (lf 4362346527) (lf 1026940568519524376) (lf 4362346527) (lf 4362346527)) (node (lf 46734412128323) (lf 9371999948313946046548) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332622835744) (lf 118759605043220) (lf 53332622835744) (lf 53332622835744)) (node (lf 3277107) (lf 118760544206918) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630683653) (lf 1116987273641295879) (lf 4630683653) (lf 4630683653)) (node (lf 96768164659336) (lf 1080962874132316212) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291179273090748661770) (lf 5534689829625983565832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 60480320782378) (lf 7453376403172240179226) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695883) (lf 1053958868151468039) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 9150485886046581620800) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 882780300735184904) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16174940336) (lf 972888581192892452) (lf 16174940336) (lf 16174940336))) (node (node (lf 84023517438318590189256710) (lf 900818886352863256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576115755) (lf 9371954905720602493000) (lf 34638576115755) (lf 34638576115755)) (node (lf 51683154083866) (lf 909804095509348364) (lf 51683154083866) (lf 51683154083866)) (node (lf 3293449) (lf 1071953475720249392) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079184) (lf 1144050653250650136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840344261) (lf 1144039658134208598) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806339) (lf 8191264177221939052564) (lf 6778806339) (lf 6778806339)) (lf 3342663))) (node (node (node (lf 581639) (lf 1116991671687872523) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 9371972909123995729972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 7674521149379438624776) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 7453250305681208459296) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288604689) (lf 136348770959446) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 8412724209487914467392) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178546321) (lf 1071931485487693832) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523817079) (lf 999900283486847014) (lf 8523817079) (lf 8523817079))) (node (node (lf 837756402512576650) (lf 1026926274868150296) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956063) (lf 9150539935839179931724) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843405) (lf 5903651739295679725588) (lf 1843405) (lf 1843405)) (node (lf 3277079) (lf 114361558171728) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 9150539918246993887276) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 9150612001129799385178) (lf 56630687899719) (lf 56630687899719)) (node (lf 8634112179769926238370) (lf 8191075027137100775446) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342697)))) (node (node (node (node (lf 286739) (lf 116557561364504) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 9150422829054728552500) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 9150666047623862812768) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 891795196571336726) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 1035933476472012864) (lf 1155211) (lf 1155211)) (node (lf 96768634470540) (lf 8486403096093294919738) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449747535) (lf 7231871349203642138632) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735727) (lf 8191264183819008819232) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403094675) (lf 1117015861950873696) (lf 10403094675) (lf 10403094675)) (node (lf 3557064724) (lf 954873077937373256) (lf 3557064724) (lf 3557064724)) (node (lf 5704925204) (lf 5903651734897633214476) (lf 5704925204) (lf 5704925204)) (node (lf 136905708208312) (lf 8781442906086034505770) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 6375596059) (lf 1053958868151468056) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 9150593983432754987092) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 828753600833699860) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 8191246189211708604484) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 136348770959384) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 9150503893848021368884) (lf 11879637157) (lf 11879637157)) (node (lf 936859236700815496) (lf 9150666053121420951658) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66528037642341) (lf 828753601236353050) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385041) (lf 1117002666804314123) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 9150620990736868098106) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 936849886690279432) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 972874287541518372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704687637) (lf 1144040758250029158) (lf 5704687637) (lf 5704687637)) (node (lf 135252279607446) (lf 8265123239698251857992) (lf 135252279607446) (lf 135252279607446)) (node (lf 136904298930389) (lf 7453232280287582666764) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 909820590197129258) (lf 3195139) (lf 3195139))) (node (node (lf 6509830169) (lf 1026943867054456856) (lf 6509830169) (lf 6509830169)) (node (lf 55531042054213) (lf 1008926169741606998) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321377) (lf 909808493555859476) (lf 15101321377) (lf 15101321377)) (node (lf 3277119) (lf 118761215295568) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 918833289358835764) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8634058110177997701172) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 828743704423596040) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 972888580521803802) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 1117009263874179083) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 8486457142587358347328) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858317001) (lf 972886380290555912) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 7305676356389798494246) (lf 811091) (lf 811091))) (node (node (lf 86871553228934) (lf 1035926877187244056) (lf 86871553228934) (lf 86871553228934)) (node (lf 34088820293658) (lf 9150611991234194735176) (lf 34088820293658) (lf 34088820293658)) (node (lf 14967070875) (lf 7674737324360576057356) (lf 14967070875) (lf 14967070875)) (node (lf 3244301) (lf 909834889216999492) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 9150422824656682041388) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1080992560946430038) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024035) (lf 936830093333495828) (lf 6913024035) (lf 6913024035)) (lf 3260747))) (node (node (node (lf 1630343) (lf 918836587893719098) (lf 1630343) (lf 1630343)) (node (lf 8633913991695749628042) (lf 9371981916323250487348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43985633050636) (lf 6272586614173472079880) (lf 43985633050636) (lf 43985633050636)) (node (lf 69826438324327) (lf 101165808025632) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805715085) (lf 1008926172627337306) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 9371972915721065496640) (lf 3557187619) (lf 3557187619)) (node (lf 8855378520966094717072) (lf 6051198665889813790732) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800663) (lf 118758396379174) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043618172539877081226) (lf 918844280247222296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732696719070832476190) (lf 9150593979034708475980) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690034775) (lf 7453178241490100633620) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 122058139566174) (lf 3195163) (lf 3195163))) (node (node (lf 55528894275619) (lf 8634058105779951190060) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 9150639022727563657306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57181383442468) (lf 7453250300183650320406) (lf 57181383442468) (lf 57181383442468)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 123154362794008) (lf 1106053) (lf 1106053)) (node (lf 1324083581831888902) (lf 9150449850652492824628) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 57729259970569) (lf 9150621013826612281444) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846534) (lf 909809595080851478) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155085) (lf 1116998268757737479) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 9150503897146556252218) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 6494019600652427411464) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 8191291205416773091360) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013723795) (lf 1035953267949748324) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918100) (lf 8486457146985404858440) (lf 101167217918100) (lf 101167217918100)) (node (lf 14564368581) (lf 7453178237092054122508) (lf 14564368581) (lf 14564368581)) (node (lf 69826438225983) (lf 999900283755282474) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829787) (lf 119852807929880) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 9150611997831264501844) (lf 15235326147) (lf 15235326147)) (node (lf 1144037465621479582) (lf 7453250299084138692628) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260715) (lf 999917877686157380) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 864785695783780396) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 8855392017465150701620) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 7453277323980437848090) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81605370723245044590002182) (lf 1008918476045942860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1071953480082866342) (lf 7527172407557188288576) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192783) (lf 1071957875511640072) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129789796400) (lf 999900283352629284) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 116558232961156) (lf 1117021359777448042) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711622837) (lf 8855419050058031251528) (lf 16711622837) (lf 16711622837)) (node (lf 123159866671304) (lf 972870987395973132) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293443) (lf 891809487940730928) (lf 3293443) (lf 3293443))) (node (node (lf 35736342700049) (lf 1035953265466703896) (lf 35736342700049) (lf 35736342700049)) (node (lf 97926090784102505085681668) (lf 1035951066443415638) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 882786897804951572) (lf 15101272273) (lf 15101272273)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 8412724202890844700724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 7674512142180183867400) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857655943338) (lf 7453223284083444187168) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187857) (lf 125353654517846) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 1026926274868330560) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353743) (lf 972888579313844232) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023651) (lf 7453277330577507614758) (lf 2023651) (lf 2023651))) (node (node (lf 18143619751945) (lf 1144013269854748696) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550815898) (lf 9150620998433449492552) (lf 12550815898) (lf 12550815898)) (node (lf 122610245066907) (lf 7674755338759085572108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 936857586492899398) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 8265042159511796252716) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1144046255204073558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772459235) (lf 999880488116797460) (lf 15772459235) (lf 15772459235)) (lf 3244369))) (node (node (node (lf 79791760533807327459983364) (lf 1008908580441292858) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 9150666023434607001652) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 6125039683181291503624) (lf 13758980293) (lf 13758980293)) (node (lf 110620845065368920025317422) (lf 999887084515213344) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 1053962168901124186) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 9150639008433912496192) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 972886382303821862) (lf 2040055) (lf 2040055))) (node (node (lf 2214764557) (lf 1008916274136809496) (lf 2214764557) (lf 2214764557)) (node (lf 4362584096) (lf 9371981929517390020684) (lf 4362584096) (lf 4362584096)) (node (lf 53332690001951) (lf 7305631310497920057364) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 909835981346619454) (lf 3178785) (lf 3178785))) (node (node (lf 55528894275589) (lf 8634085127377715462188) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007083520195) (lf 9372063002007264231514) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369781412) (lf 936849887629803542) (lf 15369781412) (lf 15369781412)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 98965375057944) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 9150638997438796218412) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177416278150) (lf 9371972933313251541088) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029942616135) (lf 7305793441184017317910) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13490069641) (lf 1116994970222804999) (lf 13490069641) (lf 13490069641)) (node (lf 26391299260428) (lf 9150449853951027707962) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027432077) (lf 972865489569316872) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735787) (lf 7453376406470775062560) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252833928) (lf 1026943869403299936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466515) (lf 918844280918343752) (lf 1466515) (lf 1466515)) (node (lf 14295916739) (lf 7674512144379207122956) (lf 14295916739) (lf 14295916739)) (node (lf 8121139304) (lf 909818391173873702) (lf 8121139304) (lf 8121139304))) (node (node (lf 1302559) (lf 1144024264971190296) (lf 1302559) (lf 1302559)) (node (lf 12953518240) (lf 1035944469373567060) (lf 12953518240) (lf 12953518240)) (node (lf 69825364451407) (lf 720657311219318804) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 118760812396606) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 126450682494987) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 8265042163909842763828) (lf 1368227) (lf 1368227)) (node (lf 119311039013063) (lf 9150666049822886068324) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076870067985174806694) (lf 828750302701420570) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774698310208405636) (lf 981894679258415176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 1116994970223034426) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 7674611221371986198536) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017710) (lf 7453232293481722200100) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 1144039659006836836) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 981894675970048072) (lf 12416508055) (lf 12416508055)) (node (lf 47834326425623) (lf 7453205258689818394636) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271902) (lf 7453376411968333201450) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966579351) (lf 136347495612440) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 9371981933915436531796) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 891813891221798932) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 8191291226307494019142) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483134469) (lf 1035922481624170540) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 1026919677798563892) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 7305541231908302716936) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 84669375168538) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 1026937272601968724) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 8412616123096857378880) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 7674728314962298044424) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175186096) (lf 7674737337554715590692) (lf 16175186096) (lf 16175186096))) (node (node (lf 1237015) (lf 1144050653854679160) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8634085142770878251080) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 936849886958714892) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 891809490222497840) (lf 3211529) (lf 3211529))) (node (node (lf 105563922088080) (lf 1117019159478976536) (lf 105563922088080) (lf 105563922088080)) (node (lf 125907840311491) (lf 1053967664244621398) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 891794097059708948) (lf 1859683) (lf 1859683)) (lf 3227975))) (node (node (node (lf 73735) (lf 1080962875944468532) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 8634103146174271488052) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 7231799291609604079624) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 972868789714862112) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731785) (lf 136347495612423) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 8634058116775067467840) (lf 12953460881) (lf 12953460881)) (node (lf 132505178579089) (lf 118756383457288) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 900825483422728216) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356244511) (lf 9150666034429723279432) (lf 35738356244511) (lf 35738356244511)) (node (lf 1794261) (lf 7453160227091591118868) (lf 1794261) (lf 1794261)) (node (lf 3162391) (lf 118760813297738) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 8486421102795223040044) (lf 15235063971) (lf 15235063971)) (node (lf 43435608825923) (lf 8486529214475047567450) (lf 43435608825923) (lf 43435608825923)) (node (lf 15504007331) (lf 7305631311597431685142) (lf 15504007331) (lf 15504007331)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 112159246352408) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 7379535397975390371892) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 8855491120846208843872) (lf 57729259987013) (lf 57729259987013)) (node (lf 4353927054535982596166) (lf 7453376400973216923670) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 221195) (lf 105562176667712) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 8043681238323460374586) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 6493992579054663139336) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058063) (lf 891800694129475616) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 1035951068926492768) (lf 3422724115) (lf 3422724115)) (node (lf 3557179428) (lf 8633995070778330677320) (lf 3557179428) (lf 3557179428)) (node (lf 981901281160872082) (lf 8781316788803793485836) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775325369) (lf 828759099868315690) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375612447) (lf 981901273039798296) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9150566961834990714964) (lf 1597507) (lf 1597507)) (node (lf 140202833862875) (lf 7453223277486374420500) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 14496366654) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 131950724382744) (lf 1335435) (lf 1335435)) (node (lf 1892519) (lf 8855337974269622157364) (lf 1892519) (lf 1892519)) (node (lf 114912455598217) (lf 9150666050922397696102) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642343) (lf 8191075029336124031002) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891447050372) (lf 1035937874786959432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600047) (lf 8634103149472806371386) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 882806691161735176) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 7453250307880231714852) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704458261) (lf 1117019159478976519) (lf 5704458261) (lf 5704458261)) (node (lf 135252279705766) (lf 1080973869248593992) (lf 135252279705766) (lf 135252279705766)) (node (lf 531476438915366934) (lf 7453223273088327909388) (lf 531476438915366934) (lf 531476438915366934)) (node (lf 140204243271902) (lf 7674755355251759988778) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6509830175) (lf 1080983764853276696) (lf 6509830175) (lf 6509830175)) (node (lf 55530505150531) (lf 9150666041026793046100) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510215200) (lf 999900282278887444) (lf 6510215200) (lf 6510215200)) (node (lf 3162431) (lf 999907975907491910) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630814725) (lf 1116987274648551468) (lf 4630814725) (lf 4630814725)) (node (lf 101166211170440) (lf 1116991671688151092) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291233317385788735498) (lf 6051198663690790535176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830449360938) (lf 7674737332057157451802) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1302663) (lf 1053958870366240852) (lf 1302663) (lf 1302663)) (node (lf 11216124835161333678096) (lf 9371846814931498893376) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 8781532959386884407304) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974947) (lf 909817291662245924) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 98961818288152) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576050203) (lf 8486529204579442917448) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154018330) (lf 7305793435686459179020) (lf 51683154018330) (lf 51683154018330)) (node (lf 3326217) (lf 111063023042622) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880453079184) (lf 810742496698466348) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 1080990361923141718) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806307) (lf 909808495569223700) (lf 6778806307) (lf 6778806307)) (lf 3162443))) (node (node (node (lf 1122439) (lf 1116991672963498036) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 8634112153373526245428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 43985633099844) (lf 972859992011096072) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856897071) (lf 972874287273082912) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088337) (lf 139646433148935) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 9150593972437638709312) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 5534689831825006821388) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 101166210678822) (lf 8121147495) (lf 8121147495))) (node (node (lf 981871590588432522) (lf 1035933474257109016) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732417495893935505438) (lf 1080976068271849548) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1745101) (lf 6272586620770541846548) (lf 1745101) (lf 1745101)) (node (lf 3293463) (lf 122060287705182) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 1053936877918928940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834057990211) (lf 9371972930014716657754) (lf 47834057990211) (lf 47834057990211)) (node (lf 1876069) (lf 828753600967917590) (lf 1876069) (lf 1876069)) (lf 3162479)))) (node (node (node (node (lf 548883) (lf 9060401176) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 7379562419573154644020) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 9372026976508780085344) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941383) (lf 7674755344256643710998) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269899) (lf 1035933476740448320) (lf 1269899) (lf 1269899)) (node (lf 95119165653132) (lf 8633977048683239768122) (lf 95119165653132) (lf 95119165653132)) (node (lf 5302214727) (lf 7453232278088559411208) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485287) (lf 909815092638990368) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013707411) (lf 1117015860944044043) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 8043735289215570313288) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734747664404) (lf 6272586616372495335436) (lf 46734747664404) (lf 46734747664404)) (node (lf 136905708208312) (lf 891813892698193962) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 4228112407) (lf 1080980466318344216) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 9371954912317672259668) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 7453232284685629177876) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162411) (lf 891820485338775620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 139647037456408) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 8043735278220454035508) (lf 12416508069) (lf 12416508069)) (node (lf 972888033719779464) (lf 9372026982006338224234) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129454227529) (lf 7453232287984164061210) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647185) (lf 1117002668079775816) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 9150639005135377612858) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 118759604944904) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 909828290805055524) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 1144040758518464614) (lf 117110136283283) (lf 117110136283283)) (node (lf 135251876954262) (lf 8412697192288196706376) (lf 135251876954262) (lf 135251876954262)) (node (lf 136903762026697) (lf 972868788372684812) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 118758665158698) (lf 3227907) (lf 3227907))) (node (node (lf 4362346513) (lf 1035951066443415576) (lf 4362346513) (lf 4362346513)) (node (lf 55531042086981) (lf 1026940568519524438) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 7305793440084505690132) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309887) (lf 8781650092559614853200) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 954862086377865268) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 8855419039062914973748) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 7231790284410349322248) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 8191264180520473935898) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 1117009265149542484) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 8634031095177303195712) (lf 12953460911) (lf 12953460911)) (node (lf 132505178595533) (lf 8191246156226359771144) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 7453250308979743342630) (lf 811059) (lf 811059))) (node (node (lf 18143619768341) (lf 1053941275965161496) (lf 18143619768341) (lf 18143619768341)) (node (lf 32438948806682) (lf 9371972920119112007752) (lf 32438948806682) (lf 32438948806682)) (node (lf 14698569931) (lf 972886380558991372) (lf 14698569931) (lf 14698569931)) (node (lf 3293453) (lf 936856486981271620) (lf 3293453) (lf 3293453))) (node (node (lf 2885984291) (lf 9150449846254446313516) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1117021358502264918) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181459523) (lf 8781587009179482718228) (lf 7181459523) (lf 7181459523)) (lf 3342667))) (node (node (node (lf 1122313) (lf 954865384912748602) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 8855491096656953032756) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 7231817306008113594376) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076833839) (lf 891800691847708704) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456909) (lf 1026940571136852058) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 9150620994035402981440) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966672) (lf 6124985642184786214924) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798679) (lf 7453367402570055188518) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813717) (lf 954873077803057176) (lf 2214813717) (lf 2214813717)) (node (lf 1581121) (lf 8634103159368411021388) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 972862191839690772) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 1071978769453793374) (lf 3244315) (lf 3244315))) (node (node (lf 29140078338053) (lf 9150566939844758159404) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 9371999951612480929882) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 55531914428452) (lf 972874286601994262) (lf 55531914428452) (lf 55531914428452)) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 123154631229464) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 7527172400960118521908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 9371981942711529554020) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846502) (lf 8781559988681230073878) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5167489029) (lf 1116998269764829248) (lf 5167489029) (lf 5167489029)) (node (lf 3288719399) (lf 9150539925943575281722) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 828755799051681800) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 999917875270238240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 1053967666459263076) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 8634031099575349706824) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368533) (lf 972862191302819852) (lf 14564368533) (lf 14564368533)) (node (lf 69826908110942) (lf 909820588183765034) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 10805829783) (lf 123151745466392) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 9371972926716181774420) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161129118) (lf 8781415872393642328084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309867) (lf 118760409989188) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 918828891043889196) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 9150539922645040398388) (lf 12416508041) (lf 12416508041)) (node (lf 50033081294923) (lf 5682227753418909384712) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282160193960349040712) (lf 792718203792261146) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1187979) (lf 1053954472319729740) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 7822320312737077985344) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 891787497708175368) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129789599792) (lf 101166076461092) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 116560313360530) (lf 1117024657037197319) (lf 116560313360530) (lf 116560313360530)) (node (lf 1581241) (lf 9150566955237920948296) (lf 1581241) (lf 1581241)) (node (lf 136354476007636) (lf 8781415867995595816972) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 909823886718648368) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293657) (lf 1080989262411497496) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 1080987063388209238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 7453376399873705295892) (lf 15101272225) (lf 15101272225)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 1035926879670681652) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 8634085131775761973300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 972858892499451912) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207784521898) (lf 828753601639006240) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1140957193) (lf 126452897726550) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 1035933474257289280) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 8191264170624869285896) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 8781442903887011250214) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 102260353220632) (lf 1269787) (lf 1269787)) (node (lf 12550750362) (lf 9371981927318366765128) (lf 12550750362) (lf 12550750362)) (node (lf 122610245001371) (lf 972888579582279692) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 118760544862278) (lf 3244303) (lf 3244303))) (node (node (lf 3422904355) (lf 9150485875051465343020) (lf 3422904355) (lf 3422904355)) (node (lf 8412670170696942895236) (lf 1144050653250650198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 8781650059574266019860) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 9740205138888510980100) (lf 1026922978950807610) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 9372026952319524274228) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 828750301493461000) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567638062) (lf 7305793446681575456800) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14026940553) (lf 1080983766665396314) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 9371999937318829768768) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 666609714825691148) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 891803992664358950) (lf 17114783975) (lf 17114783975))) (node (node (lf 2147696660) (lf 1026930672914726936) (lf 2147696660) (lf 2147696660)) (node (lf 35738289045536) (lf 9150639015030982262860) (lf 35738289045536) (lf 35738289045536)) (node (lf 69825498701903) (lf 7453205263087864905748) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244321) (lf 936857579513495614) (lf 3244321) (lf 3244321))) (node (node (lf 10773132750418740527108) (lf 9150593961442522431532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486189767) (lf 8486529217773582450784) (lf 127007486189767) (lf 127007486189767)) (node (lf 125909249589412) (lf 118759605059606) (lf 125909249589412) (lf 125909249589412)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 102263909990424) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 9371999926323713490988) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 8634112177562782056544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616103) (lf 7453367393773962166294) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900799099506311300) (lf 1116994971229945914) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 7527172404258653405242) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758931085) (lf 8191075019440519381000) (lf 13758931085) (lf 13758931085)) (node (lf 132507192090831) (lf 7674737335355692335136) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 1026943869671735392) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8043699260418551283784) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 972858892767887372) (lf 14295916691) (lf 14295916691)) (node (lf 8121139304) (lf 8781559997477323096102) (lf 8121139304) (lf 8121139304))) (node (node (lf 2214846491) (lf 1026932871938015256) (lf 2214846491) (lf 2214846491)) (node (lf 12953452704) (lf 1117009263874195540) (lf 12953452704) (lf 12953452704)) (node (lf 69825364451359) (lf 8781370836397368541204) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309861) (lf 999910174259494974) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 126453166161944) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 8412616116499787612212) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 9372026978707803340900) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243941) (lf 7305631313796454940698) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918813498284261508) (lf 1026930672914726923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468971) (lf 9150566947541339553850) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 8781415865796572561416) (lf 16040730831) (lf 16040730831)) (node (lf 8855513644349823500462) (lf 828755800930730020) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3556941843) (lf 1053968765970890854) (lf 3556941843) (lf 3556941843)) (node (lf 16577405095) (lf 1008916274136924232) (lf 16577405095) (lf 16577405095)) (node (lf 52232641372183) (lf 972865489837752332) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114775790) (lf 7674737340853250474026) (lf 17114775790) (lf 17114775790))) (node (node (lf 999887088878043286) (lf 139646433148952) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8338874188302428700867) (lf 8855491114249139077204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510329936) (lf 909828289731313684) (lf 6510329936) (lf 6510329936)) (node (lf 3309873) (lf 936857581124190278) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 1053936880133685292) (lf 4630618117) (lf 4630618117)) (node (lf 828759099600830600) (lf 1035926877187522612) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 7453115184498247565320) (lf 58829979607107) (lf 58829979607107)) (node (lf 60480320979018) (lf 7453367395972985421850) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1302667) (lf 1035944471588290644) (lf 1302667) (lf 1302667)) (node (lf 62126769446929) (lf 8486403099391829803072) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192721) (lf 972885280778911752) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124760752) (lf 891802893152731172) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 47830836387863) (lf 1144050654123114616) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711688377) (lf 8855446071655795523656) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 118759604977676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 8781541988576371720240) (lf 3227913) (lf 3227913))) (node (node (lf 123156108132496) (lf 1117021358502264856) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377182403) (lf 1080989262411497558) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 7674755343157132083220) (lf 6913040483) (lf 6913040483)) (lf 3260743))) (node (node (node (lf 188423) (lf 1116991671687872519) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 8855464075059188760628) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 7305586267904576503816) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929871) (lf 8191102054232423186464) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473609) (lf 136348502523990) (lf 3288473609) (lf 3288473609)) (node (lf 16174817457) (lf 8855419045659984740416) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353737) (lf 1071975467697684488) (lf 132506252353737) (lf 132506252353737)) (node (lf 135255098540210) (lf 936849888703545382) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120407194820755) (lf 918839882200645656) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956091) (lf 9372026963314640552008) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794253) (lf 972859992816402452) (lf 1794253) (lf 1794253)) (node (lf 3211543) (lf 111063023288394) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 8633995055385167888428) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 8634103167064992415834) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772442819) (lf 7453205264187376533526) (lf 15772442819) (lf 15772442819)) (lf 3228009)))) (node (node (node (node (lf 286731) (lf 112159514787864) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 837768492509249588) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 9150639026026098540640) (lf 40136939708425) (lf 40136939708425)) (node (lf 4353927054535982596134) (lf 7674737329858134196246) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 352267) (lf 981890281211904064) (lf 352267) (lf 352267)) (node (lf 96768634470564) (lf 8265042167208377647162) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436465223) (lf 6272640657369000624136) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 7674755349754201849888) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 1053965467436007520) (lf 1812127763) (lf 1812127763)) (node (lf 3557179412) (lf 8855355999663247949896) (lf 3557179412) (lf 3557179412)) (node (lf 1744981) (lf 7453160222693544607756) (lf 1744981) (lf 1744981)) (node (lf 16712122584) (lf 7453277332776530870314) (lf 16712122584) (lf 16712122584))) (node (node (lf 2080595991) (lf 1026937269984591896) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 9371927890719907987540) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 972867689397911572) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 7674737355146901635140) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 136348502523928) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 9150485879449511854132) (lf 15503515811) (lf 15503515811)) (node (lf 119310502109321) (lf 9372026979807314968678) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243913) (lf 720660609754202138) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 139275) (lf 1117002666804314119) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 9150611983537613340730) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 891813890416492552) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 972870989006585892) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 1117019160485757030) (lf 46732801155093) (lf 46732801155093)) (node (lf 135252279705750) (lf 1117002666804428872) (lf 135252279705750) (lf 135252279705750)) (node (lf 4353854987594686316566) (lf 972867688861040652) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3162371) (lf 972888581595545642) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293663) (lf 1117012562409111576) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412161093) (lf 9372026969911710318676) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 101165002719252) (lf 15101321433) (lf 15101321433)) (node (lf 3211583) (lf 1071965570348154950) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275464) (lf 1144013269855027252) (lf 101166882275464) (lf 101166882275464)) (node (lf 129206375243971) (lf 6124985639985762959368) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 891797395594592282) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 1117009263874179079) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 9150503900445091135552) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298454544) (lf 7453376393276635529224) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 828755801064947750) (lf 974931) (lf 974931))) (node (node (lf 10256777031044682629126) (lf 981883680853491736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 32439015923739) (lf 8634103157169387765832) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033282596890) (lf 882782499758440460) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178765) (lf 14497022014) (lf 3178765) (lf 3178765))) (node (node (lf 123158188531856) (lf 9150395803058917769260) (lf 123158188531856) (lf 123158188531856)) (node (lf 125907571875973) (lf 1117019159478976598) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 8781559987581718446100) (lf 7181492323) (lf 7181492323)) (lf 3195211))) (node (node (node (lf 1237127) (lf 864793392365174842) (lf 1237127) (lf 1237127)) (node (lf 8633913991695816810634) (lf 8855473082258443518004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 43985633099788) (lf 8191029983444245594120) (lf 43985633099788) (lf 43985633099788)) (node (lf 69826572574799) (lf 909828290536620064) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219409) (lf 139647037456470) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8855464081656258527296) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 5682263784414951669772) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121147479) (lf 1071957877524906022) (lf 8121147479) (lf 8121147479))) (node (node (lf 981886983952621706) (lf 1053947873035026456) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96114251527134608856825886) (lf 1117004865827684428) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123159933780172) (lf 828747003763834900) (lf 123159933780172) (lf 123159933780172)) (node (lf 3326231) (lf 14497022056) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 1116987273641639980) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 9150621008329054142554) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139018789) (lf 7453232285785140805654) (lf 57731139018789) (lf 57731139018789)) (lf 3244399)))) (node (node (node (node (lf 548899) (lf 9328836632) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 8043645206227906461748) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 9372063005305799114848) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941351) (lf 972888580253368342) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 1053947875249963072) (lf 1400971) (lf 1400971)) (node (lf 96768634421388) (lf 8855337977568157040698) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989323) (lf 7674593206973476683784) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 8781559994178788212768) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 1117015862219309152) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 8265096218100487585864) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704810516) (lf 828747003226963980) (lf 5704810516) (lf 5704810516)) (node (lf 16711876792) (lf 909828291207708714) (lf 16711876792) (lf 16711876792))) (node (node (lf 6375596055) (lf 1117009263874179096) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8634103163766457532500) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479630) (lf 747678908983590932) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195179) (lf 972891881875308612) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 810742500255236140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 8412670159695316156468) (lf 11208532105) (lf 11208532105)) (node (lf 972891882211819656) (lf 9372063010803357253738) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500738633) (lf 7453250302382673575962) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647199) (lf 1144024265575612488) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 9150666026733141884986) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412365) (lf 999900281473581064) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 936849888569327652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 1080992562758418538) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 8486484168583169130568) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930377) (lf 828755799320117260) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 118759605272624) (lf 3252619) (lf 3252619))) (node (node (lf 6509830161) (lf 1117015860944044056) (lf 6509830161) (lf 6509830161)) (node (lf 46734412128261) (lf 1080983764853276758) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025179297) (lf 972885281584218132) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 122060287049822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 98965106901044) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 9150566944242804670516) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314768067) (lf 7305577260705321746440) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139978) (lf 909811794104107034) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695919) (lf 123154362794070) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 9150539929242110165056) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 891787499989942280) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 8781415882289246978086) (lf 679987) (lf 679987))) (node (node (lf 13745439023113) (lf 1080962874132037656) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 8634112164368642523208) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698504347) (lf 8191246158425383026700) (lf 14698504347) (lf 14698504347)) (node (lf 3326221) (lf 107764488405060) (lf 3326221) (lf 3326221))) (node (node (lf 3422855203) (lf 7527172396562072010796) (lf 3422855203) (lf 3422855203)) (node (lf 8412670172896167502018) (lf 1144042956669141078) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181459491) (lf 999917874464931860) (lf 7181459491) (lf 7181459491)) (lf 3178833))) (node (node (node (lf 13745036271621) (lf 102263641784378) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055131685) (lf 9150639001836842729524) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432139) (lf 7305604282303086018568) (lf 14027432139) (lf 14027432139)) (node (lf 69826438324303) (lf 909815090625626144) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026940557) (lf 1035947767908483083) (lf 14026940557) (lf 14026940557)) (node (lf 11289668610479358230546) (lf 9371981922920320254016) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855446076609906933904) (lf 6272559594774731063308) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114800375) (lf 7453376409769309945894) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214813709) (lf 109956934729752) (lf 2214813709) (lf 2214813709)) (node (lf 35738356162593) (lf 9150611993433217990732) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034719) (lf 6272613642368306118676) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277083) (lf 130854232637544) (lf 3277083) (lf 3277083))) (node (node (lf 55528894341157) (lf 8412724198492798189612) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 9150666044325327929434) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57181383196708) (lf 882806692101259286) (lf 57181383196708) (lf 57181383196708)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 125353386082328) (lf 1204357) (lf 1204357)) (node (lf 1324114368157466630) (lf 7822320306140008218676) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912455614661) (lf 8855491123045232099428) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071983720075411622) (lf 936831192845123606) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5167751181) (lf 1116998268757737483) (lf 5167751181) (lf 5167751181)) (node (lf 4228259887) (lf 981886979388653626) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 765686707604766728) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 118757994070048) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013756563) (lf 1080989264223535204) (lf 12013756563) (lf 12013756563)) (node (lf 101167217803412) (lf 8855392028460266979400) (lf 101167217803412) (lf 101167217803412)) (node (lf 119311307415701) (lf 6272613637970259607564) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826908110910) (lf 1071950177185021994) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 14966595743) (lf 125351037157400) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 8634112170965712289876) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621381278) (lf 828759098391920660) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178801) (lf 999906876395864132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 918828891312324652) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 9371900851529957670964) (lf 12416589989) (lf 12416589989)) (node (lf 50032947060803) (lf 6051162634893771505672) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282196226605860044872) (lf 909828290133966874) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1187975) (lf 1117004865827602439) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 900825484362317888) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 909801896486092808) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129386946608) (lf 909817289648881700) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 954862087049461892) (lf 1117024658043895920) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711688377) (lf 9371927884122838220872) (lf 16711688377) (lf 16711688377)) (node (lf 136354006204616) (lf 972874285930905612) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326211) (lf 118759067467824) (lf 3326211) (lf 3326211))) (node (node (lf 87046201075363972919787536) (lf 1117018059967332376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115941660810297348) (lf 1117015860944044118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 7674737328758622568468) (lf 15101206689) (lf 15101206689)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 1053941278180196404) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 8855446060660679245876) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058123378647646346) (lf 8191020976244990836744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071985919098699946) (lf 7305658338692754096160) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 126453166162006) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1116998268757917760) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579145) (lf 972891877848776712) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023603) (lf 101166210334758) (lf 2023603) (lf 2023603))) (node (node (lf 6107160603) (lf 1026922976333217816) (lf 6107160603) (lf 6107160603)) (node (lf 102816283967642) (lf 8855491107652069310536) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410684874907) (lf 909804097522712588) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 108864000032838) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 9371846803936382615596) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 8634085152666482901082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1071938082557460500) (lf 15369789603) (lf 15369789603)) (lf 3162463))) (node (node (node (lf 9740205143286557491204) (lf 1035930178205564986) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26391299309604) (lf 9372062981116543303732) (lf 26391299309604) (lf 26391299309604)) (node (lf 13758980237) (lf 7231844327605877866504) (lf 13758980237) (lf 13758980237)) (node (lf 110621361578709332299202606) (lf 7453367399271520305184) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 1117012562409111559) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 9150666030031676768320) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (node (lf 2089207) (lf 7674755353052736733222) (lf 2089207) (lf 2089207))) (node (node (lf 2147696652) (lf 1035937872303685656) (lf 2147696652) (lf 2147696652)) (node (lf 4362469408) (lf 9150666036628746534988) (lf 4362469408) (lf 4362469408)) (node (lf 69825498701855) (lf 7674566191972782178324) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277089) (lf 118760543928382) (lf 3277089) (lf 3277089))) (node (node (lf 10773348923200854310916) (lf 8634103141776224976940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 927851487757353094) (lf 8634103170363527299168) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 125909249589412) (lf 999900282413105174) (lf 125909249589412) (lf 125909249589412)) (lf 9059893259))))))
set_option maxRecDepth 524288 in
private def p35180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c8a6515f8c12419a8aec19d01b1430e86182609f9f025c7e74fd580aa3f528adc2b70d5916262c486f30e3d456620484cea2af03c4027806d014e1374043515580d208728a9c0ef092202ea3afc75f01751cde0348736a2a3040c25180d8a29f14047e8514d8206452e25280d8a15342a4050514985aa03628a3c2d701b1451635a84caa2871f043a151418726445a89fc00700f144f615190648f9f1ff43e7513b812e0abc06c445d8132117289cc0f501b144de03280bb0eb21fec3a1807d000e419a171c2e301b144d607f81c68f8b0e040e2475d81761d643ae87fb0ff21d0c3e2807b00120fca230c09908c144ce03882b101b144c63a187fb0f124192897c419099144a60c8808d225144b625285a0a257074c10d5129821e422a893c03b0141449685e8798a247039c24a9112a2431234032839308260fd288fc0e709361824889511d8fae132a88dc49120f51d8e3b180baa23302ec3ac87fb0e8601f288bc6450899441e06080c7220d3f7e2d28fdea22b42f43ed5113882a429603290a48f6702ec3af87f30f660dca1a7c34f0db14446293908aa21f1d6405d49d1869a2742886c34d06e5419e833821ca0030174800510380ca440a885c2a920e544261a6836ca20f120c053510581ca02060328080a20700fc03c510182b2039414e9072a1ff019483f50fd80ca010420d807aa1f70ddc16650f98b4a133a839c065212e1f943c8821b0026001c839509780ca1d2c3b69096a1ef1c6c1b850f58fe61eca3bdc0bb0ef606fa83ac019017641d439950f38fca1e72878c11121d943be15986aca1db01bc0d281528f7b1fe43de47cb8f6e1f2a3bcc7e50ef142a685480baa1d71d6c05d4fdf8176133c7ef8758a1d30acc36150e7a17a1d4a872c10f0291438e28085730a95096e047825aa1c31fcc3cd47578fba1edc3ab50df812603d414690ae92ab264c4aa812d1471264e0958133132543763758706a1b71d8405d50d985e20c3a80bc795202e0b2286bc33d07054356119832ca1a708e419a50d18de615e439050cf846a0cd2866c0f32109416e82d89f4a197129c06c50c981e21d0282ec0c1018e4172863c2f10619431612e90c3817641d43cb50c18ff61e52111c1db0c16088a85fc7f90f1942f63fc8746a16701a4859508b80ce02ec845814ea177040485cc5c1039942de3cb9093059542d6028900ea16700f403c47518ffa1d42830d061059542c607b90af80b2029239bc0bb0eba1cdc3c68220a13b023c03481db213a09743c590ad8ffa1e5a855c069213942a63ac87fb0e9d421e070827d05951d06049804f01491cf63e580bb0e821d8a398c7890f221cc439e87430f92421a853c75d0175429605d87590eba1cc439b87430f8a421e843807ca1471fe43e250a1871e42741fa909f8f221f943e4509d83b6087284dc3930a4e0fe284cc0d90056054a84bc079000a052284ac75121271ff43d050918132423e25080d8a113422405d508d8ff21da2845c7690ff21d72844c75f201605223d3c73d0f4d421e00483f4a10b024c82e50838ff61d92840c067007e03940ac907f80f2417e05d905f0e8541f63f98776a0334064164507b81761d7439b878d20c941b6034906d017541be8378788a0f3063c0a450778ff61e223b9c7fd0ee51f063fd87c0a0eb1ff43ad506da0da1d823bdd05f0ef505be04a816e8ed71dac3f9878ea0e7052403c90718eca41be3fd8742a0070264801506d843641ae39e8790a0d3172432350678f2202ec39e8760a0cb076c10d50638592418605d879f20bf1fec3ac505d80ae029282dc58313dd4166378871e82e702540b950578d161c9a82ac6390e09414e37b9042a0a314d4387504f836616a2826c6ed0c621c12825c16102f941263758720a08f13f428950458df6410e19f8710a0830be418d50358df640d281fc1e5006d40f60de837aa07714042a5503983720dea81bc4b50d8540d61a38712a0671bdc393503186b60d74183826ca05f40ac373502d85d60b6406c502b806200cc2f5502983d60adc13641bb858e06ec1bf44f9856a09b2277c4ef018a13e2813c4fd0a21409600f803307b1408e2578ff2a04315a41c181c8a03f0c5408a81389fb70e747ed501d813212a41ce8460a037337c2088cd2a0331e2480bc7fb0f3d405606080c50b31404e0d285988f5b1fec3d65011818a03540e343ff80e60ffa807c06d01f2021a806c7c720171fcc3b5500985f60c62803c0cb01a200da0f2c1e303ca1b9a802c07309520ffa801c4ab08c1400618b81389fff01cc38786f9080d3ff603681010862021a7fdc0f91ff306740e24ff78d861b2c15984b301b1143608b850c9feb12947f9c19f0b311c5637c87149fe315d42d54fef81f206740e34fed81f201b421780869fd70c5c0a147df8ff61f7a0e7c111027507260e780c103913fa629b87169fcf1bdc3894fe58b723f8e25284f69fc313243e08fdf8ff61f5a7eec2b30d553f6e04c84a908b13f6610886008b37128c039841f072a10022cbc59b01aa165a7ebc06d0946109c2004fd580da03f421680869fa7128c21383fe9fa3110c2a44fcf856e09ba7e6c1e704d53f2e221864a89d3110c2a744d789ae13a406c4fc98dde1c227e3c12102d93f162828507006d3f0e38486d106193f062b98fbf8a0215227dec2c504fd3eee25f84c516e5) (ReplayFast.packedGroup 6 0xa9476dc34d03b61e8613083338f3242fc10d432b86561b7c199475b8eb61d0478e476584421d8684f83f48eb71d5414e81db21621e2c856826104ba09dc3ad834d22f11d6e02780f1010e023c3b047559c6a3bc476a8edb069a0a940c887651a6609e4070825f0f321e6c85690f3217a423483e90f50f421d541b990b306ea0ddc730875b192a00ec3fa81c9215e37bc0ce81c502023bfc16584bf00f942be087814f02c6160c78085b71e051d6e7fd875a8ecb38d477881911daa0a941a68edb0126438464a87651bde01bc88b8e6106ee0db40ba87af1b2a42b402b811104c2097c0e881d504ea00dc75280ad215e0c5c77251179c6a0d340c887651bde067407982a5038a1da41ba879b21ea0db2870cef121c23b6a2c2c1990b09406603490188f2b0a6c3ca50af804642ba887c09322ad42a604590a8a0cf01a483351078122448a880c29d223d1cc60358730a103062484050fb81d244ba87cc49121f1427614f90faa137024488b4feb812245023fec2a92251088e03582228ff7125c84d47f980e645423fbc18922011fd604591268fe70a8c84e47ed80ba3faa03ec06500f901e6032807880ff019403f407b80ca01ea10dc0690435028604580a084bb023c12e4163811a058a1fac06b07e9112e048844a87e701ac1f943f980d60fe21fbc06b07ed087e034821e844301a4110414f80ce053a0a5c06702950536033814c8293019c0a4444981221122130c08f04c11136048844c84bf023c12f47358ff21cd23f3c7f90fcd1e163fc87848fd71fec887472f8ff61cba3f4c7fb0fd91f363fd87cc8f6f1edc3fb47e58f6e1faa3eec7b70fb91efe3db87be8fc71f943fa47bb8fca1fa23c3c7e50f0d0bde3f982f68f571fcc3f1477f8fe61dfa399c7fd0e651e0e3fe87ba8e7f1ff43c142f78f560bda00cc73f00311cee39d80188e731ce400c47358e6a0062399c73300311cbe3978018a1670d340c882a506d942c6034913ca0f3043c0339078a143016c8835029812e40a227cc09709f1408e2db9022a03f017480f4fd380e63f4a7f2c1011fc9116604c8458815b024c05640a9812602a222dc09908b5117e04c845e84e7025c139426b812e09aa136c09704d909be04b826e9f9b025c7e64271812e09c2200c0730801021e0368086814f024c05340a581260292055c0930155054e03781529f8f02547e3416d812a05b20b5c09502d505c604a8170880701cc201440580e6101280bc6f90e1d40161ce90049fdb01547f64795a02e09723c8c0eb053a01a40ad913121651df63c88f4c8ec31d84204829d00d202d40778f831faa109c7bc8f891ef6182485047618ec23d323acc5e7006d1d1e02b813920ba0c5c14740bb86ee062c07381db00d2023c14f809302b642cc3a187470ff61fe43ac87950efa1e8c05d825d037e43ec13a8277097638c48588e50a27f03cc04980a70ad6071a895c49109363cb42138f24a12704443cbc79702ee05d468147979a4a05e46be478d853e1e3210ece3f03b6023c14f82431c6209dc10e825c8f1b03ac1bb82c8843b1e5c3fe87a10f321fe43c6804f01e201a414f806f010e087484980ef01d63a3c74a84270c123a12849c29f05920b2c1bb8e950c121adc74284271d1d419684987968f131e4402780f1053a01b484e80871f0a10a43c48f888f2309dc1218ebe8f1318247bd4761809e03e40ed829d00da090c75f80871f1209dc84e860904ba3dec3cb84270ffa3e0c3d086b7059512e675682431e2d0fb6070806900da074c13e804504361e443c487e50ff61d8439d87550eda1e7c05d80190142053c165838d07da12e47928fd31e591d6e14f8ed51c6a37bc699808f03220d3403380e104f2097c3cb87fd0eb61e8405d817702f239846ca80f9216a0b241ba81c5033e3c0c8a9849b1dfe109c77b4741853e01b4078804f21c201a48328e37011a064404387411cd603ac78b8f2f048610c42148f331d5a3cb479281d3091e457a3a0c04f1e2e1d040778f2d1ffa3cba3a0d12b1e661e243fd879f009e01b4078808701261d04053827505920b2c1ba86b703921374796512b80d2090c8958eaca0cb0a7c89f81db011e01a4832878d0ff21e6412e827722f338c41218e3ea27f076c047829f069a09843cc87f90f1a01a414f9064a1cb064403490e4a1c3013c71a90e101de03ac77f8e611ffa3c027fac5b91fe9438676a834d009e01b4078808701260a7c3a080a70ed209d43cb87fd0f420b24165837506ee39840e48f0509ba1adc77f50af806615b40a0479d811a43823bbc7190b2d1da6047809304c2097c0ea8275215e3a923b2c10f0322039c032834d011e0a7c3b481630b0a3c0c3b281591cc203cc3bb47658322039c032834d053e43943b287fb0e86019404790970fca1e7489f82608eef45d478045858eee422c0a785850eda1ed41b947778b0616043d9476980ca023c3ba87770ff21fcc3b4879b21ca097c0ac815704ea39848668d94a2ef170427b5175833e16dc0e351738b6e0722203c073080d45c621284f6a1c3058c8708260a2df18bc799516d8b6e067c2cf516ba022167a8b4c6850e5543868708776a2cf425c3dac7e50f6944261548069032244248b390648ef31de43c851678f1a1fe43d85165832a41ca3eac7b70fa91dc63fd8770a033419412a9018a2c700cc1ef5161812a)) (q (ReplayFast.packedGroup 6 0x423487590e5091631a46b0c06f22b9356e12f82a303b6023c03480bb00da356c6a5834d032209843cc90ad211a43ac872848b1a1e067406c835d100d356e15181db219209d412e8799211a0b6c7fd82451e9a43946fc4d518322063c700496184be02ec1598f071aa232fc1a6835d0cb625826a8d1bd05660a8c0ed808f00d2356c8db8d4b1ac21e5c1a6805104c242b4875849d1aa2109c0434d5b85660a8c0ed8069236e3c146ad51bd8322061c73b4f0781763c1c8ddc0d3038946de16790c89e0f0b441c08d43219232c2782c08f1a9635841a681910926430a71dc5c70be91dc615390a68ed316fc278425f9c6a3b548d38c950ed234cc06e803b017601e40bb8e6101fe3bc40c8834d054a0374032808d0e861d343b890c10f5a1fac3ee826104be004c13a809f02c6151471d91b505da1abc78291b71dfe1b04783849f1e06067c8dcc5b9039546de20e849109a23c0c2d1819f039546d61ba90b29c77122c1598f070926127c77f8f030b723fca3b4c0bb234e325471a8ed50ed2398407280f502ea437c6ca8ea500ae029413a8e3b054a3bc277ac23f1d491da605d8e351daa469c7788c9521be3a9401f80f5054a0d343b48799217a01e403f80e91dfe3b9407a83811e0a106c77a90a1038946ce180835ea34f469c77243ed83aa09741f681fea36304ec0a18115063146be35586a9235b178432e51ab871e0fca8d4c68701b1469e12280baa34b054c01983fea34712bc20351a1895e10128cfc5db0cb9427e84f83f6a33b1784310519b872a12bc1ff512983b6023c7b2842908623d9c7ac91291ec546661788350a30b128c8c2519782ee343a8cac177188d464e3f58743231601f28c8c4a307fd463e83b90b0a31b128c278518b883a3cca8c4c0f7230f12140535185872a0ffa8c1c39507b146068ab8742a2ff18243f9517d8a4e053a88ec7eb223945ee0188218a2f3158c2cf516f872a101a8afc0790076350a8abc1db225d454e1c78e84a2a3180c20341e583ca08628a0d06f216144fe85e807ca27b12c41ca8400a2631d0c897d07704353d9e7b386091eb144ae0ed808f1ec63d9c6fc818f1eca10a47ac86092253123c83351278c12448e1c783f4a23f16fc0e651178946101a888c4e70d95443e25880d8a1c3137c36550b7853642dc12e505d8fae1322800c27521913cf6018811b06360862791d0b10ed641e2787d0bd010138ee0ea803f04ba449403c4795811e09dc0ea87948fdb15a40e447afa0e201e23d0c56b03951d561cd83990dcd14660c987ea897301e4838907887db1e143cc40bb8eaa02ec71d4333869a1e8205dc0bb07da0ccc69c8e6b02ee38da1f6c755066638dc05d8d3907da12e465185191e2d1df608084f08a331df428c803b01c241ac3a5807d20ee1e7c3c5873f0ea20a740e9827d03fe1fd416583b1097e11b23bec29d0436074c28cc5191d591d1e08881528a3305e41f28d9a897312e4070829d03a609f410d90770f3e0b241ba8ffa87db3c741958df3011a064408783ed194600ec070829d20e6055c6cd8f2f0a32088439b906b0f121d2c03e84090a76147c791841b1e651466070829d0322023408783ed194641cc0ab8d9b007613340e98ead1e5e180c19e85188e8310242024519a00207243f680330f1214c42db840321163cc42938f24899b01a410d878f20d6402c3a590db029e122c03e873b08120fa41c6877c87db0a7412183ed1d590f96088900086671d540ed829d01760ccc68d8279067f09743cc90bf21610cce0ed829d0666098412e834d04f2352a05dc755017638ea10ec15920f102ee10e8755017638dc78e8ca3011a064419f8e6b02ea366c3fb8df30222015c78e80e7053a024c0348f2f1e2e43b479883e50436074c75685191e4a440479943e5a0d641dc86d879f09221e34796827501ee029219fc29d01ce1d040ce80f31e3a064404680690e8e366c085803d07ca074c7568f171e5e1334110873720d61e243a581cd00fa0cfc3c8c4090a81133602c819d01e6039c3c890a721b61d8c85e87a70fba01f48b79061059a09d41ba80a9039a118c2df85a3099a3cb23c8c19d0f120cf40e647898b6e170479884911e590f960ce87471b3600f4073829d00d2086c3c5906b0e96436c245807d0e6610241c683e50efb0ffc792474780ae44fa3a0c0f31e3a0644046832b1be6043c83981571b363cbc02b9175227e3cc406a874700660c1419a8701080e3c9424d911081771d5414e821d00d2023c0ed8741017632fc7218e7701ce1fdc0c38791216238046d9878b20d642b486d825d04ee3afc088805701263e148768f8709363dec7a68519822201bc1948323062e04fc28c86e703ca0e8401b475b84c242b43d740bb83b60a74858878b215a098412e834d04ea31e471480bb0fee35cc6f0811120ba054a3a0c1db053a03cc3ad90b10f1642b412e827504ee1d0475f475b81e6076c14e90b10f1642b4130825d069a09d413b8e310e830164052421d8eaa38ec3ad87550e8208747358f1d1e2e03c402780871c6e0234075818706ee0a7403482431d5a3ccc0e9821b0f1e41ac83b90f521b61e7c1b8848b2256427438c8f310d6e0694796910f0b3d08763be821d1c851df60ed829d21621e2c856826104ba0d343be47418eaa1d0419587891e391d6e3aa875b1c773cf471d8f0f215f) (q (ReplayFast.packedGroup 6 0x352c0ce8de09a970a8c034808f032a41ea3adc0bb07ca1d6c6a590af1b963e126a5c0bb015e0f941f68e570eb63bfc15181db00d2023c7808185033e42bc7c18f870922436c879825d04ea43346a5823f04f63afa780c0ff03891d6e15181db07021d6c7a64d33870203fc8668057051a34ca778cdc902ae385a6e5c5c1039136f66d98dcb1b7a064424d90c29bf33bc46fc4e579cae3bfe8578f4c9def076c151875a9de3055c6d34e858922372a72bc0ff215e36cc0ab87c51c011fce70a84911c310fb61f280af07da1fcc6418c79197e391e0ed82a3069a09843cd90f5036242ca6adcd251cb63a54742827b22fd258615181db1ece3d34855834d12c21e2a3f9c0bb048a38fc05d83e50fe609148db80fb00a209141208d33814e15b48d847f39ab603ec12287970546013c0438e6f030e44a21f6c3e50546076c05d80ff07da34cc6f78c790fe6071415181db00d2023c0c2819d033e32fc6348cdd069a38c608785850f3937be1f280bb1faa0904151825f1cc2346c7188e471cae011413d91ca9a6734cc65883810392170466d4d339ab603fc1228d330392471402780a709ba021a699cf0523890fb605d80ff07ca0a8c0ed80691bde0fb463c8cd91a6607143f9ccbf0eb70d343ad91b487db0f9415180bb048242d47788e311cae097c68d804504f60fb43f985ef0c12391c2118e4a9de302ec1f28e61a16a090412f90af0546352c75f8f89008a09ec1f687f30bde18247bc84231ef537be05d83e51bde32c405d83e51bde38fc05d83e51bde471407f82a3009e3c140438ffb225537be6f78e35848a31e26f7c381192a03fc0ed8069048a34cc0e24d95892241b2699c185033e32fc88f8cdc992b33641228f6287cb02bc05d8e35234e32540328d331cc203940ad81591dca36547808def022243b47788f0307ca122c248849b1dfe3bdc21283ff1deb0c8c1948ea587420e7e1cf86e687cb39840c390c303aa3a9486f83e49a67469c64a80af01763bd407480dd1dfe34cc8e690a11b29473607f81571dca37bc78083812283067485c4ef59dca02ec77a8eff070207242e08f009deb469c64a80bb1c6a01941c080ff1de23bd40c881d5218612440e2819f1e05447e24890c3811e0a941a690c292c342b4130425f81f6014486682db22ae0722057c0bb04be258406d80b3015e447c65180e51cd638dc8a08ead047e3c5a8e1d06f22a945060e98f1d21ca37cc3e28f16a1cb43943b5821aa23f02ec68780af92c202c406d825f0176450407280e901ba02bc7148e511a36447c8508d72a23f470c6f08e3f033a0e0488f51c3821242c43b58148815f25848a080dd0166097c0578edb1a95428602b9188815f02bc02b8961228203a4072825f01660cfc8c48e8e867f076c19f90cc9eb3024c20d84151cfe3a1485087f89e47036c0e243e78eaa0f62057c961228203a4072825f03b602bc05980691e4639dc6be8e8f069a042c01e82610f3242f485f8735071a01fc855840907ce180c8e78e849e4725848a080e9015e02cc06d825f017647347918da7021600f47a681db00d20d341308799217a42fc39a807f21560e3420483e70c06473c7ac4f2381b602cc07491cd07023c8c0ce911e9e47036c05980e9239a02bc791810b007a47448e181db015e02cc0348f8923a6008c02d8f79083601fc3a190770e5e42ac1c78603222e3dea8e9c0b301b60294053827509060fb42f78f78a3a3076c034834d04c21e6485e908d217e1cd403f90e521560e3420483e70c0638348e7c4a308013c8e7918d64a39b076c7c1834d04c21e6484690e51c2a1f147b15141817645048ae51cb8bde0fb28e4c4250809471e06f8d42a303350c06f8e6ea2bf39bc0768f62a2af15ac053514184be258405980bb2282076c7835141848a3d340ed80b30665427e87a90b29d9b31640ba8c829d931a443924d8d89fe15224b0c9611e2e258412f8d8d01763b2478e4ecb82ee39ac07f87c49d930aa411f8ead03a644c48814ec3a13e087a760c2f906313ad621480869b1b258405d8ca31a1f091478b496184be02ec68789609a5b12443f54d0f9a1e34b415191570e86457a696c23f054646048818079007634b2687d141220601e40408039008200f468790df1d69343e204823f1a1e3b046c68ecd072a10747658ec90a3e120c1ec4d0f847e3b0c20a8ecc87cb1e5c1f28d0f02ee379a1f2d1c707ca46de8db8d42a38f34b40bb8e5aa38b47146a147c5833a1f128e2c1791b4d470e11f8ebea3831a6c3924e59893e124472c86c11ca146fe2ed85f8a36f05dc73751958d0a196a836c2a303b6023c83649618176258407d80f501fe31e48ca8c8292c302ec4b0915d9ab631e27fcc3811c7d356e1228e3e92c3097c05d89611ab6026c15181db02ee1e5c6418e7700a20d341308799211a1e148728de72126090409c8e5b0616011413d81fc9e0f0ccc65f4d5b8546076c6ad8cbf069a09843cc879b211a43d487291b51ff231a26add0af22b9258605d825f0546076c047806912c2356c8de8f07197e311c641834d012605d41308c590f3242b402b908d21d6029c872848b18d201bc06c81a519ba12442428cd89e0f3c1c1228d42a2bb09147a64f0783b60a8c864833f84ea0cfa782c2db2191356e4b0825f0546076c04780691ab632fc623834d0322024c1308799215a) (ReplayFast.packedGroup 6 0x24c07980d8988f0e5421083fe92c3016c05347fb820246e23e2c393082a1e761fa8789a28601f23c2c19f0202452a3adc0670a4e1fec806814e8eb30a7c1bb836c8e830104073841b00f919ee2f086568b0b0a7c1bb90db0f6a0db2266c041081e0fd4213d14300f50fb6692846b1cfd0f9602780a6873f0acc36084a70d4d0dbe0d0811902d50cfe2ad8fc686671784354425f8d62181433d41a7823e0bec0b54187832a052205dc0e3008e11ac05040af84ee075485b4077817602bc03b8ed51a1e328c0d38e6b02b6056478b8d9b1e5e37cc08890ed1e623c7415480e51c6e061c046806904be34e401d83331e5a0dbc792849b0fd61d0c19f807c866704448768f310922464a12fc11121da3cc478e82a901ca38dc0c3808d00d2097c796836f1e4a126c3f58743067e01f401f8332867f1054799425f80ae03d408890ed1e62039424885a50ec61fac3ee8743231601f4264803f08c63ab414680a8834f3c5c6878ca30702069c07483ed1e59069e0d38d0f194638dc12f8d39067e3b2c6f9433f9a1e328c71b81a704be34e401d808d031e043c19f8f1d0552133219fc1d3066708fc756425f81fe0234866828d0f8a3c747568df31aa20aa40e9803f021e13320d3cd0f1946366c0ab8df31e5e38dc07f8381033a07342db8f310326170479680e90f12366c01e808d00d23c74154919280ef02bc05d83e5034e036c12f80e501d201dc06e83331d1e349473782a303b601a48508e291a9635f47488e770216023c1a6826102561e6486f87850e6a396c0fe8275014a016c1b791531cfd0cce199833f1c7e0cfc1cf8d431a660fb62df81c8873f0cfc6fc819d1e9a3d9477b90b8867f0e041cf8d1b067e35cc0ab8de12282394a1cfc381073e0cfc6e58d5c867f0a8c19f439f873e06740e685c105463b6c7c2439f9b963bc2199cf6307023ec42de81c884bf02ec8ae825f034e02ec199839f07da32c40d380db07ca02ec1208051010e109c2c291c71ab51616028918887db091464180df2142311a1cfcecd048a0e7c2188f64873f036c043804f23010cce12f81a70176457c199824501da336212fc1a701760e7c1f68c7904be37bc68d80e31ca10fb605d83e5073e0fb43a0439f87da38fc1f6839f1eca32c47fe804f23890e7e0d383ed0eb202ec1f68cb1073e3c147fd43ed87ca0a8c0ed80bb1c6a0914783439f834e02ec1cf80ed19290e7e05d875b073e16140d383e501761d0405880db048a31a408791750f390e7e2c280bb0eb6069c1f280bb073e32c406d8759009e021c2148960873f02c41cf83ed0216336c0cf82450f3b0a8c0ed8cbf19ba0d34130879d0f321e6c84690f5029e160c1b94cdb87023c8a2c2c58501751d6e1998e6e8eb33d8c0718d428e83398465845859eca091466d43ed848a31a21cfc24518b10cce1228c82834f0f941518069011e02bc1f6875b034e38a40ad81591c7e35cc7298de1022243b47218e5503160ccc728836f1c96126c83d436f884a3bd48c8433382b635cc0ac8de11c86062c08890ed1b2a3952191c51d0a75069e05d80af07ca0fb43ad85851aca0a8c034808f237a0dbc3a080d5034e0ccc7c28f4d1f0e41ec24f849b1f163dec212840523220ca41918611073d0cce72382a303b60ccc73b47418e8e46f40ed80691b7a430c3a081591c32127c24d8e1d1c1a0acc3fc8093232d1d061a682a303b601a40478de71c623a4a1b7c75b237a02ec05783e507da16146b2836f034a36f43ac87408fe71aac8ce86a88eb305640d28e1703b60a8c1a682610f3242fc2528e1b2156180c30491c91c1917a62f4875886df1d1c8de82a303b636f41a682610f3643d43a081591c2e1fcc38c81b106dd373e2a285988fe716d43bbc4a50b3d1d060ed82a3069a09843cd90f51bce043c3ce8e9106e615142da87768b0b35941518069011e46f42c28741034a42bc7c1911b1f0d1d066b2858501aa46f415181db00d236f40d3834d218615c41308799217a42fc3f981591c2a123c70690ab0e82180c0208407072a381a3a0c2a3215601f430187409b67184430a86e68fe7076c151834d04c21e6c87a8799211a3a3c6f3848f021e1e740a783730de6140429545858e8e46f415181db00d2023c6de834d218636cc3f9810f02b21e742c28e929b67076c6de91bd00d2430c6d981b103b60a8c1a682610f3643d42458de7021e1e741b985450e3216826dece7702b238026d9c2a303b60d34130909f0f3535966d98d4b0546076c0348d65069a09843cc90bd1b9e034c0d28dbd02b600f40bc8e951a4a3d6403e4dbd83b60a8c6b2834d04c21e6485f91bd00d2430c2458dbd1b9242ac21286030809373e8de8d652186122c1a681031a9601bc72b815b02f23a446928dcf01263a4c06c849f05663a5a72bd1bd1aca430c245834d1a9637246e78dbd084a46926e7c5b521da166408385450f3936ce03481db1a9646f46b290c31b9e06946d9815b1d1e12447494dcf8916352c0378dcf02b605e47478d250926024c07a8e97056603626e7c48b1a9601bc6e38db30926373c87682b3005644e48494db39d0a371a6b2cdb302b639da6a5cd4b1bce056c6b24d4b82ae05646be475b87ca02ec3ad8e571ca23fe478080ff01aa06740cf8e431bc239546a58e531cb2126c2e084f7084a392a72bce431ff23c040cf8e550922)))) (q (q (ReplayFast.packedGroup 6 0x102406880bf00e64904921841b06463e4491f8fa2a487102403992091f5614742a15241881248242078415248215047ce5241882a188c3c884092412034405f9227247e3eca311c7910812034405f8623081e10546e98dbb247f1204278523b81a2033491e46238f22102490480d1019a02fc0398dbf1b86371427b84f1083637046da923b0c4648f6903859ea4771024315863112420f442a14623925e18dc48c83d11b7a231a30fc6230db6187a919c0cd017e07327abcf5d082a3dba713ce270836103c7af4e279ea210547ab4d199a32389c0bc8d229a3305ec0ba8d188f2348cc20e87910812482403985411f5548e6039806f1bca055c6bd52378dd61c7291ac4510cad48ce039879100da48c6669922f881248b69048540a457074c8fa52298812482429c4791a4121e42913c51f0a851e46036841108261e4467252078dfa481a912c4090a71488e1c98448a44301cc0368caf082232e290fc07300da31842088c568f3b005c003879ca43b0d04388521b80e601bc0368c710822319a90cc07300da32242088c80a42f010403d83bd0f061d1290ac5c70be131560398c55082610646da4c5580e601b462b840b18a9378e037806d1bc5484e0978516a42301cc03784131c22056474444cd871e13326f8c07100de01b464c8df102b23992907c06d19c50cce31083330c45378e6b18de318a601bc036920d82aa318a6f1c06f1ac601b463e4d639bc605640ad8d629bc735e40ab8de29bf745543b5814e990f055c6fd4c6f80de01b46378c8702aa317a905c345027d48261a08142a40f01cc038868b0c4548168fe83dca40747f440f520180e201bc18083349013208c40483eb102947fe038806f05f20cc28fec07300e247ee2ec8620a3f301c4037832aa3ef04bc823475983161d628fac29d20cd1cc63989154a3e709cc8f8c30106b547be0d08152a3db074c8f5c2ab22a947a6264913fa27e1f6a8f3c04f01e2021a8f2c023005200bc01a8fc50a45478e3de87d0a3c312c420051df8bc2197a8eec47d23b70e5c22c51d98dfe1c9a2adc55b02e5475e2a38162a3ab063c087814ea3a7019c0cb90da97a712b432783a508b52db63778b6d0ac62eda5b6c6ef0d9e1ba43768bcd0e521c9c2b8869517a63f442b58b6c931f070c19e838492a325440958133131d25464a8812d146d42660379098a3a3027c0c151cd8dee1c3a8e5c68b23931bf439251c78dda1c1288bc435222e10e28e2c3b3238717242f851bd8bb217e2718c5fb0bf2018471851b9813e11ca8dbc5750a9146c633185cf0c8d46b61e183cf006d458e00f9162a34f016c05651a58132025c8d6519d99223b842078ee2a32f17242f942158126025c10a8294a327470c03e518b825a411a82bc6fd20ad34de13e8d36a313171c36c51818dee1c428bfc6f90e21207640c85731039457e26085a6a2bb0ed42f8515383ee431a8a5c2e70d954506330871ea2731a0c362512b842217ea894cd791ade05dc67d48db9f92236a892c20d052135de049809705c20a4a21fc43d087e41d26b6c25510ab025c6b6885502ee05e46bb48559ada024c04b8cf702ea347a409c4430c8d201642a88050266204a42ac12d0256215288fc5c904aa446e221864ca19b13fc85cc12f0a2535b60498097012a3454711817b1ad942de01d87c5892a1f12850c09701264282857c099012e4652850c2db0525424e1048294a0f711a428a5065812602547128d1702f635ba7fcc5750a953ec601d807b21ce1fd27c5c4ff0a253e2634286c69f0f05e46934f85a1fa3e0e83881489ef7016c0544f798ce641627b3c1e903d61b9a7acc08f0536436a7a6c06903a61cba799c091092e1faa798c2a90332429a797c0f5051202a2796c0ff1e47067c06c4f1789621012783c2af050e3c160f0826a9e07014c0434f018c6e18cc5ac4eff8c5a18c43148b509def19ac5b24ef589fe152a778c5c90be93b6e233846519fd3b361628378884f109c1f94ecb820203cc6824789891e104c3c483f69d7f09dc12d4ead8c8a02ba74bc05d027d3a5688a84ca8cfb191433e4e9381ce01e2747c109021e33ba742c11f02e539fe892825a9cef018401b4e6f83aa09ec12d4e6b8bc6398638086e69cb70a6c164906504b5396614d81d504ee097272bc49d0c0a0fd272ac6b505990f8625483e08e270cec3894e538c92394612983589c9703d40544e4786020d62721c5c70be538fe104831882871bec388413d8286007c09e48c98cca1c7a412c8c9011a022c412817e9c6b1bec3874825836620921f0c39d08010f5e1eb802307c138c61cb83d89c3b1c3c70dc6db0bf538662ba85a89c2f0bec1af4e1585ce1b121ccc6e10bf617e4030839907b1383617c831c9c0f0f442ff4e018cca192a6fcc5db0cad37ce1e685f89bdf177c01b4de78aea15326f0c6eb0e11372e173838a9b7b144c367870885c7177c2ee803685a70b4c1714d9b8d2603626cac6ff0e51242e1628280919323244854d7d826606026b2c2110631232604680910ac615a44644d5d84ce19626adc5db0bf523de13383589193232465888f69aa30b84363435585e20d526a5c1e104d934ce048808f197d343e374870899bb0b6c1c14cdb837205fa66cc4a509da036265fc5c90c9932c627f854e992b01a43e490a320d6429c00791549907024424c87ea98d3) (ReplayFast.packedGroup 6 0x2034191815b01ca033405f807300e201bc013801b02f605d44498ef91c1e354c7268189014a05ac13a834911ba437c1448ec51e4e440c0e982a31cfd237603780731c1e01c44848ef891272034039806f083a384c406841d00e601c477e8323101a107446e817b00e63564066802702da203419180bf0036029c0528c4b21be0a2420e841900e63184632847d18aa3b1c79480911125319620e8419195931860398491091a315423e855d1f2531560398fa0989706240ad80e5121341cc039829d05523cea46ec17500e6393a449c2a32101121640683230812034405f8073112613c4242848111ba106c0bd8d5891bb01cc0bd8d4c890b034405f8409090a13c2449c0cd004e01cc19188931a32158c0b64893817e006c8ab480d80da01cc4068cd2902300a400d856924492036036807311260c8c0378c67101a05542de8c80901b224c2b4856b10221024039806d0052006c40683d9075e330a449c06d00e648c2191c07300da0c8c6dd88dd189631546b488931b7e315a449c40901a202fc27b807300e201bc036849b18c2324c6328ccb2476065c293860918fe376c65486c10c3e333444989089bb7182414e80eb192a0fe4008801723e93186036840d1b7e3182311c07300da188a6b4c8dd189601cc0368dd11ad2330a6e8cc5b1996102c6704d6999a2105c66b46238c4632ba62acc4b11ba36ec013801b0b7615a409d8c5499d701bc0368c65081631aa62dc41119d531560368c5518b531c6632840d18e1312e6b4841b189636ec0398dc51b7f14749214db584fa02826b4cc4b11ba01cc6b48d85a4063e3a6b4c07311ba312c7a8806f1c0a35a46c28159247639f26c2c0731f2a36141a0882e9ad301cc46e8c4b1ea236ec6da806f1c0a009c00d85c11cfa05646b48d85105e14cc9054d858c6218dc41191bd103d35a646e8c4b195b01cc7ca4c4b882a104c20788dd1f3236ec6b485c1195a105420788dd189605647414d69995a105420788dd00de35a40ac8e0a9ad348ec7414cad8646237420784151896313e2938814989701bc70548dd9b760c8c20480d1017e01bc014801b1b7e32b41ec851f11ba104c20a8d691ba6149c27885c1102a05646c248dd80da1024014801b07b2147c1ed807100de312c6278c610a4e182446e870123f932b66dd8cad1ba236fc6ed84150902374a6edc06d0902316a6e8cdbf00da104c2088c609b7f01cc0368dd11f4636fc6ed8c569f4732b46dd4dd19b7616ec2048dc181a202fc91f4dbb881200a4013801b1b7615ac2b483d9027637026ddcdbb0812034405f84f1090237446e0c07300da31746e0840f1b6d374620492451b770c8c0398dd1245e48ec9078dbb1f463a2490885a5103548ee06680bf038d48be013801b245315a409d4dd180e648a46e084131ba148a60368c5ca41f01cc036924d245d3e6e20784151f3936ee039806d19a5241691d924d24790c8e2048dbb0646241490792490826103c9148f9b0b623e5a928c1db20cd493e7858e210fee3d22926c41508263eca924c905241e01cc6e18323120a16c492450ab854642aa925c93f058a2272924c0731f5148f60398dc2a41f2414907923b80e601b4917d01b19c948a6014801b0a4248962b583d8a41f0c8c48285b1241d480613e90609f4b334c662ccc7081a3392482c3231b7601cc0368905198a16d466a8ce9081a32b46644cc5920a36ec0368fa5198a33a42d78322998b01b4208840d195a33127d2c9051b7601cc0368cd11f4a105c6568cc29f5b1bfc9004fa5920a01b40398cd6920b0c8c6dd807300de241420c841b081e490c2998fad1f4a383c2db8e8702b220bc40a921f8dde1c127d6c0730b6a3eb2482cdbb064616bc4825203883a3e52656c51f248524160398027003632b44828f92995b1054921851f1f3d241628f813a864748bc19146239972103465643238c460c8c9018413082a241491d8908a4070c8c904891300da480c484863119c9480e20480d1019a02fc039806d241e167c672920709ee406a482c3eb11ad188e039806d0c4624149148cd31f573e4420d8faa920b48bc039806d19a6188c20480d1017e01cc7c884191f4615b42784623864648244898dbb00e6487c3118905096a4824039806d244a480a311c3232412102491e85390812482448980731f56188c3188908a47b0c8c6dd92091226487c03989058a3e0f4448286371f55489e368830ea43f102406880bf09e200a400d83d90a3e01cc036920399a6370e7d1841d1f5536ee039806d1b76315c6e18dbf1bb710746e24dc39b760c8c0398dc30812034406680bf1b8a37042da9209122613dc318923d121136ee20480d1017e480c209840f082a37646e98dbb1bb616d491f520380da317c20492032412150462e520380da31742da921f18b50c8e20480d1017e01b42d18791064648249018c5b18ba13c42b68538a407168c9048323081201cc03692270a82334a449c66100e601c4302861f104606f470a889299d710346624ccd99d61034666504d905e1c24826870b0dd2208c31b9202a44f0c8c91352478bb217ea913c409244e491606880bf09e215b4921c027003604ea913c79100da337c0368791081248249138cc5081a3382920c7cf0f1548ee20480d1017e3ecc7db923b09ed188e06880cd017e01cc7d48fa3247a13da191c6230f22)) (q (ReplayFast.packedGroup 6 0x3e7e09985129f3729ac3328a669f2b0f4c7c9c2170bfd3e3e6d08db10e3636b27c3c6d5061d3dfe0998bac9efb19ac82c4f57833603627a8ccbf180238046024f4d8c6643727a2c13306253d0e70091b114e52e66106860095e732fc5ce8e0117312bbe65f8af31c022bba7a0c20d0bf53cf610682969e7706cc4b54f31898a16b2780c1b902f93bf615b86c49df7079c15a82729df31cac39486fd190d3b1e09981b91b013b1637b87289d27044c0a04e8d83722bfa743c2dd0d953a0e52d8cbf14b928de51b8cbf147139fe36b830e9cfb0a7c07790609ceb0adc3544e5f837216b272ac0e923d1393e0c890c29c9b044479e4e2b8c52471a713c0ef1ca9387e0348f308f1303a43c4475b832e1d6a709c2a52219097e24e825e9c230aa48724e0f8dc60d6a635c4b518d536d60228db498b7105462d4e0b9f363eaa704c19323ad38163148f009bef03b487c4de581d642726f1c4992135376e24a8fea84470a9c11146a5891a1a92311c1a30c4537460d188929b9f06740a94dc3823247ba6e0c6271c851fee0cf87fa9b7f03cc8c347f581ba1fd26ddc2fb06b1156e0d1855a9b3f068c19f4d858ca240a26b4c2b51f99356630587309a9f1b4c2a74d4d89660adc06c4d238b9e193268ec4af188d33ae36f835899d307dc1414ce786020cb2669c6f30e39333637c90428ebb1be490e44278eba000c00884268f3b1e7410f4cc98dc61882662c159221532b6073873099531b941984c99a0e201ea64bc2fb06b5324e07b80aa991309dc3c64c87895a0adc32986a68e631e743984c81876a3bc21f4c3e91f0e38aa63fc6f50dde1bcc6184c7b820603fc2e14c718c6a18bc31c8c1a98d7104c3d04c6792122d743318b62921319ac3328b56918f207c80d482b99ca207e9268dc290372e8c1da8b789023189c31a863316b520265a98eff1699156e090855a8f5f10c48f3479183a60aa410d43e581e20f923b4c0e3092642a2386c5e5006d1a961c88465089113e60f384f88d47013420b85ef0779188e255855d0b3914a601e8e928a371a8c06b86a48647099c14742a39b3e314c1208d888513182c8f5406380de0a2403182a306461054710432380de01b463642a38646018c14482a3081e104c20a851b00de14a42408e0a8a5301bc70f451b88121054209806f01a202fc2788e1e85470c8c03182890812034405f80290036146c2788c810545146e031806f00da0c8c144879118d6120463843238b7601bc03680630646486c63543238512018c0378413082a387a151c06f19d6103c2098e0880c70a2428d840f082610541518f9900c624240318409245a0c8c28d815705121054207803d0546018c08484090b6a3a0c3d7882a8a370a8c03183230512146c0aa806d1ba212d44848809081a31fa28dc063081248b41518063051201b46e888150b6a149c664840d19d10f7627f851085470a8c20480630c460a2419185290ed2055c28d802900360f7440891fd0e1a14fa408c07100da20244088609192e242463d4811825a231a404c06d19c22424644452980c6102429485a3245914a6191815500c6188c14484090052006c40d85290e1a14cc90288088a530c8c0aa840900c620bc29f8811051220541e88529103e18dc38248118512102403980710052006c1ed88151012149c294861f23fa198437e871d10690a8e204832318ce055415188111035320628d83d898cf018c144851b08261024014801b07b2033405f856b038e4862632c3931e99313e2da8dce920b1a0c30f48938aba05b2415c17b1a9d1ebe0728c650f5e12147cf43e982f605d468e406387d2018c19181570fff482441743e98512018c20a870a80c70a24449806307d22052031c89300da0c8c6278c850c460a243ff818900da042420480631056422407680df19be319c624482b80e201b464c829d055632ac67389050d82339441583410c7220ba627c289241e224c1448c4f2475319e6328cc4989f01b42dc8c4f19c5224e0368289064605546428893198e102c66f85bf2475318e36e86e50669224e1448409241e20446e04623864601b43b486231126055c65a48938c4601bc6fe4623864604943b48de300da0a24204806f0c46318c20784131bee224c643462386461da40ab862300da1da41918157024a378c2048c671127034405f889298cf48846594c6581a202fc241881109e120363c381fe8ed348248264485832e149c0a5428980e620342428e270ed2203403984850512102406880bf1ebe10747ad88938b8248fa3b4c80d00e63d5c242c289101a01cc3b484851e861214191880d18ca055c4494c6580e601bc7084485864620341448909090931860cb8148890b1da42428157090a01cc0388c611dfa3e9c7a28f81053a03a48b24c6180e601c420e8ef91e823df462ac29d01ce4592242c07300de1212625c2c506fd242606680bf0b82071a449c0e700e601c40378e111df63dfc14e91648f43361420c841b1f4d1da6039840901a202fc3d088930ed2370a46ec23f0bf5224e1c088928f430e0406680bf0f41224e2de9232851320341918073051223744498e8d00e6102406880bf083a3a2474385bb09e1224e03988931d1923760398d2301ba01bc6f280711cbe049491c8e75032a442a449c41d08363a1c2418e7c890b383c20e8e128547168c3c84289890a) (q (ReplayFast.packedGroup 6 0x19cc84e901d0876481477e8461074a40a44fc915713e12f9680e843b17da3bf423083a50aae2f943308d8b9f0e191a5f2d02917ca455c5fe4bed9806455c5f549dfa4b6496402384770aaa277c2b58bec93bf04cc80e843b20d2198492e8461006a00cc01183a3028208644ef86c309be47d40fb8ef10622362c1d982ef0c0a39ac5ae51f58266482a4efd197238a07dc8fa89dea4bb10ec834866109aa1b0a5f6c43b17da30147e08bcaa4b73f3423b52598aaa495a926c12d12b511de2aa9257249a10ec834866108ee1b0a92bcefd08b9495636f86e30c3549362aa843b249a494e52a8efd08c149365288a6b09fe15242c18a44a493139c36449e78266279a922c7bb0f91490e09983b51cf548fe2bc871ca47b08fc36551eba3d641a22aac5670aa948ee2e786730c1948e61bf9239050937be30085fb07a637ba91cc17b062548c61738382a1d343a436550ef8d8643bc365522f837a16b2912c701066148860f785faa43b17647d1c7011f45157e2af86e6a4370b9c870521983ee3d12908c4f919cd483e0ae8360a4174824902d1f513ba0ecc28b5203a41229da8a3c2e9228d47d626f86c2a3df1bdc39251eb8cc21b0a8f4c6f723af14dc38751b780b202b25e2c66113d92dd633089ff896a27b615e86c893cf279c4ff83b50a2a13f44f6447196ea027c23883b517892dd684e8b74a21b491c30f82330d9143e60f79246a13b07dc18945578b9e19cc32345558aaa155c8d9509b876a40da840c4e70d8541563808ce68aab155477e845b006a28e651c826c8507027c1415037813e11c27a8c059014d3d0e7a883108aab159c2aa8f429f4708b43104f9b8046029a7a8c6d70a293d360ae8d7c9e870b7414782930d96082c07b80a69e63198481b4efd89423be625686c29d4307bc1864e9b94aa116a741c4a121353a0636f835a9cff026c14b45559b2a155273dce7f0a292f167f58bc49ceb0ed481345558ace155416e86cb0942116c362915b060239aa700c5790b51377e1ce84a908b5011e023847f1ba937760b691b299d733ac3944dd585ba0a4a6e9c09b19b536e6046808b1af9361e0dc81b1136535fe2c185489a9f06e45774c578c6618dc5164c358de6160c3904c11836616b25f8c6330c6a2d825efc33d06552f5e2bc83671cf52e7e03188b097233f045e74b8b8b062922270c4e101b12bce15e837e94eb05841aa4a658266436252fcd4f0c99189637e862494ab0e9453a4a39855e3bf2023d09d0ace011c5328ef904a610ec51c8a5514be2bcc70090810c9a2e9c366905516452bce5d58b8b15e615ac5c84af38dd615d482a8b1d174e2fa45cf4a5f975238045d84a55975e37845d64a39947242742b3804714ca3be4129843b14aa2bcc32685c514bd2bce6f090f893270bbc4c94a5d8c5a471a52ac25308762bcc7cf8bf29473427477c82530876295451c8a3f1c0228ea52ac43b04a642742b38a651df229742b58a54974f0f2c8de4a5594aa3d0c32685d914bf1b4c28883a90bf1295653e8a5f22ae295252ec43b1df215ac52e4ba1865e2e5e0d0811902d92bf636b851295e704cc32685c50da61b54188851503de0ea42ff4aef8ae616a253ac3970bf12996023909d0ace094c21d8ef91f4629d45328aef15e62e5c0998afc972f18cc86e90f895fb3e2c5f34a6594f229dc7a68a6494eb29d45d38bf1186a3e2a579cc3717e613fc2a4858317a92bbe5d58b9717512b96319870a95ab489c3824a3787962e624c9c15d06b5232e0dc8182898f171c31385f0808f264c25684a10916035406285671d8a427480e843b08c615ac23f847b17422e64129804715e63d447cd8cbf15de2bf46138bf516a9011e0e5827517ae28dc5d38b9117162b54465857503723a6c7508e811a52131c33886b5008e42a41b5837c946f094c51b8bd703963e6c5728b4517fe2f7c1d98c0782662be627f851495cb2be48ab8ae516722fd60dc8f3095f32be460f8b5f221a2fc25ebcbf518223f045eb4a379d0628dc6038a789743264c06a80c51741303616d8f3c94bb297453c8a39180f455c5294be98de219ac38e4ba18ad60b6c1a381c707152bf67008cbf22ae2fa2515cd7f174d264e2b384610066008c0a08397074a3b1484e8e75203a094c21d856b08fe11dc5d085f91f3640a46ea8a2b13262d146038bff1722304460686350cd604cc6ef4993932614ec38b49939bba07244c98afd1b0e36e44848c57098a374a814c6f90c353e6e21981431bbb090c12282969bab3e6c8148f51197e2bcc7008be9183215d433981331bb936e660f8b5f174e2fc461a8db89aff19ac5cf4c3582662e9a57ecc3515fa06e46bf4ba185b62e826c3cdd51b0d3ed6332867316b1315e62d87a118ad37566ee85a51ba92e861a3838294db19943398ba0945729d453c8a6d14a62974515866b0aea13147da51658a1a1b9a463c2dd0d9120ae463882aa2af13fc8db510d8aea06e41d98e80a1f32fd47cfc4ff1f3d43960dc85a8a18703bc88e509d85ba42726dcc575076636e284ec4770d95426e25686c6a1033804325904d8cc62e92306c3eb0c1940a665f8c27183a198c3254f9b997e3e6c325501b86ce4342484c90916bd30d661a84c516c53fae09990469f9b04cc6de4fab89c61b2a5cbcf4d172d3e8e7d18fc9197e30a47008c249f4732fc5e38e011795) (ReplayFast.packedGroup 6 0xf6285bc0dd216d4d061ea9280a67f0cac119933d8bf64c9e37186db065d493e375924e8c2f185c3735183a48e1764116920d0426460a906c7010c413c46341868f04e531fe02f813e97a331fc5e84f0d897a496a759c3290dcd358e12a827e98fb358c63e920d18a53abe34186589d4f025404b835e9a6f3c3469b8ea69a7702649934d2f9a5e3c4469f827b1d6534be697827704fa34ea697cd2f04f23aba99dc2af0566196299cc2af04d54ad606092b4a66f4c7c99086c4a66b01842fc533385f60c6a97ccbb925f22f52993c397006d359e1cb8e8308b131b622f85dd072e17fa62ecc6d1b0231740ac8d66829704240a54de985c20a5a636d32718da056c6f4532782aa055c6424a7794ee273a1d1c3a308b14c164638bb90af22f8a977c0c125dd493e63f93049e7f3a7c9278ce49de74c9c5054e79834a048a701c36706f533067798f3f198239e43fb8e0294a72e2c5298b8ca6630d9c54d531f8d964c7c362532f8e024c74373532d86624cae08e86e6a6533cdc75c82771e3129de509825514ed4c9e61b825515714c96208841d195d4c8e32e868904d50bfe17e82ff006d4c76181931c93a339044ce8f1913a23d3a990c0c3018a1ab298fc4a709e14c761828036a637129427853198dca0cb24cecf4f1e6e0ddc738435186ce0d424cdc99b1352160c4ce5317936215cc4d3442780d6109a98ac1a50655045e08a81170dcd4c4e182832ca623176c7a0530f83b6393a7bec3671ef94c3625f86be97a31bb45e8530b841a0a52984c4af086d1c4e37b8712a60f18a43198a6ea60b1bc45e75303872a100a980ca7b0c6a28ba97fc24f1e06092297ec62b18594bee2738436a5f3110c5b74dcb8686372a97bd2df06314bd637586ef17b54bb61da92ec8c1b198c30652f3941207dc53d52f18df6475a37cc6f923ad4bbe06285a085ef0bdc39c52ed87662c42974c3b525d14bae2c7872aa5d30ecc5834b8b89fe2e2a933d26706b130166f08c04a5cf173c32452e59f922f2a971d02d07151c362f1870ca5c30cf491852958ae24a5296fc203041e00da96ec701045a178c1fd8620a5b73f0c1ee85ef0e154b6607786b50542418296bc2e909d61b22388c6fb06761c4296ac6cf0a954b4e26085aca5a304bc57ecafd061d4b3e0978312976f15d42bc8bb6a59b1994964499b8aea15e44cd52cb83ee465a961d2c30b514b262e4864889c312ac2cc44d389a61382887c073221d4b1e0fb830ca58b18ac72152c38ae23b12960c3b507b94afe1a29180a57b1b2c1208432a5773a9420352b9876a470a91ec5f90bf610ac91e52b7824a144a95ac0d509e14ace2598598a5631bf43934ce78e0208b419c8ce6a55f0ce418d52ad8956117264bc15d192d4aae16286bca55306f42d452a7897a16b24fdc6f30af227ea952c53b23994a8e8d685f89d430bbc75052a19d4a188294fc2c50d7517f61e785fca53b19ac35d529b825e0c3a94cd2211f794a5e255845a9483295c7e48a40a52b198439252938d221364361526d83c249b2948c5711b294a3e23386bca51b06f41bf528b8ae21522944c5710e514a1e0978982a50b13fc2744a5f8886297a941c44308d939862ec8e609ff313fc7fc52818426180293fc095004a49ca93ed26906b149ee0a9832aa4f3173c3318648a4ef110c6bf5275870a08fc1c34a298c7228a2939c35b06ba025c9345271812a025c1ae526f89663fca934c307061200da925c35d06b6025c36f92689d033a04394484da4962132936c2af04d949ae10985fca4d340c41ae9267856e1c9a932c59924c712cc393526181ae166292fc3591b0a1b9a92ec39708b5496e2bc85a69ca7173c3398e5299a715e466952598af248da92bc701045a176430e52538886155a91fc58319a5138e271830ca44f188430e921189620ffa905c5830e3935fe2808d7ea40b05748f851f584a6391a8f5c2c52051455e0f785fca0ab130404f846ea05306e41bf4f31a422391a77ec579209d3a6e13e83129cd70e5c22f4c1f8de219ac91f4b5f96be18cc31c8b4e96bf307c31b8b5e9bbb128474d4c2387a217e25f6c2d7048d2f9638085e50dcd231e2c18575177d011e5f2804708ba12b425088c717d9011e2b6804697db117c01a845d01ae09b401980d51bb92f9e371835897cb15940234b9d8bbe08142fd4b95a44e1c22586c5df040e17ea2aac09f19b511c6380822d0669011e2aa8b0d008e11c45d48de11b2a2eaa238c4710aaa2c3677e8b0d08c12e3e1a382e704912c361d183a506021bec37344719b2a15549298b8f0aaa11c4586843b23d52e3e0238555161a10ec5c78b8d17263f045c34b8f971e10ec2e4864d04a62e746f08b94973b2e746f3815d06b92e767e08b88971f37845c74b0d808e2c325c5c501170d2c365ce8de1173529e627f8a5389fa2ee2023cd95008d281e1da83b3161927ee38e8f310b4d27e61da851088e3128423849f38dda1c224f8c22d20a9279e0fb8fc289c70bbc1ac4477825e36f2023c55524a6011a238c4e308b9011e23b8555008e27e4099843b08e2281c4f3856b213a27cc8ab89fa93cf15ac4f84471826610ec23889e6940f308c84e8a0693f310ec5298a7909fe2e2c2a440478aaa011c92b49f197ce455c5ff49df876a145223bc55524a6496c92c804708ee15544ef856b026610ec5f290690cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x330c219846909be2302a07c3a9281e0f2446a856707ba240aa07c02f003a23041ef940d8886159448143db805e0074273856b086e0f6c2194cd5928e032c06389170b3e33542bc88ea995f24c41a08cae9e2308b416e824b23ce0a4436586c501fa3c440108086a81700dc0b49272a813176c0198267061235748cf835f095a05a422c5407812e02648cf4f9387aa3e4aa02c2670646500e14a80f5014d50061ab86e685eb0bd4093830ea7ff26dc260898aa7fb4ff451e530781f23c0a531d30714c618b453353fd876a28ca9fdc55d1fe50536084814ca7f3074c10f53f78daa0c328a1d14323354fd616e90e0a7e70a748aa53f1a28601fa9f7c48312c14fb60ca814a9d3703a474d53eb805e101a9f4c4671ca94f9e5909287145d4f960998b92a7c718b44de53e192b207dc4df46938d261b129efc1ef218d4c5e9a986c2937313ac365499b93364c5c4dc53dd8e020cd289ac19b22694f6e1a192309d03067c0cd8e80a7b30d5c6cf925ea72f198c9cb91b0a7af178434a8658a7ab198496453d39b860cd29bcc2bd26f14f4634a85e10dfa18729e7c6610e4d27860fb89e08c371a5430d53cd80ae02b29e5c69523b14d4e2599352a7931a548f7460d8c5e18321edc3df0a620f6a9e1c2f3061d478e1c8844b23c60ef29a3c04f268d3abe33286488abf157c1af4dd184ce0d741ac86e3023e374432e4e258bc23aba68bd3c31c4a345a2e5c27d002e00243c587510e7e36d40ff85cb075a17c2760c3391d814f1e341867aa78b025c15b935ca78705ec68b53c18552088298cc6dd26314efe30489e48ecb182415487649ab312746ac53bd81ba01f29ddc51b0d4e12cc39453b9856e09ca9dbc4a308094ed619e93b3845a092296ac57525aa1c726bdc3b10be135d631991c29a4334846804d719a0e35d40bb8d809a4335ec0bb8d709a2f34840ba8d169c4b05e47124df59246213c0fb886c8eff1dfc3d24cab995605646fa53b19ece09aa9d7c4ab0aba476a9d6c4ab23b51dee14f877aa757107c8c253a9872612541fa53a7807601ea9d2c0c101aa13ca9d1c53320694976250925ca743027c4a44e5b83aa09dc72d479599f233cc3ca8cf6a73f014409f539d89520e74203539b8c0e47b43c987e50c79279664a83f513c7004400b90668d030e5c94b466f893e1a022bec66f0afa1c724f0c7050d9a17ca4ebc9e91f92278241fc48d099520f641e871113d120f617c8339107a4e6c4f2483d86720be441e883f0e0208b41988d6513c618dc4eb92dd0632083c72692dea73718a46b289e2a73312ac22c539788ca1ae29cac22d0e024e4e2f0861c9d073a0c3438656a7231a1c32c538f84224e12216c2e7248e1b2c36285fb0c02129c2ed86ad26420ae41258055085a021a9c6c33720814e1619b8ec0a0c703bc2489062a6f317249bc85f2a7070b841c3508f80c234ea656c29d195904060cd80950202423a8a2c0ef22891ce61c8804d0e7144660329118a70303bc16584cb0fba1ea2954c097056a03628cdc49507260fca137c41f233507ae137826b03d6195a8bec19722f948ce07b84a108f2029c01184589f33176c32c4c6f8d0a1b1243bc4c10b55215e34286588fff31bc42b87ff1f5a21dc9ad88149d1708641254deb81ce01f2637cdeb18de15c490488d71cce4aa444ecfc91139399e19e91f89bff159429e4deba4123f244174c6f9b2a1ffe3ff8fc918dd32de2f08d5c98df1ffc477cde111dd1ffe9c28e8b0ffe0344066859f1a1e235c0379209270231bc6f58cb7067a37fa65bc06d02ae0cf465b4deb80e201bc733833498df235c06680bf00de073444e8c6f037a360c0ab8dea9d17009c00d81389ccf0c0486c88869a1f1bfc73393831a1e4e3c06880cd0b3e48249c688d700e63e6474581bd105d3e669c192329ccf4e0c687938f01a203342cf9209271a235c05f80711f3220bc0e681bd1ccd3e66687938f24123e644a2538f9a1e235c37d86ff27014e36904889c8ec312740e98760a717194c22d538983ee37029c3c16121c54e0e687938286a70bc41a95385a41221a27ccc6e90e3a182c380892e881f103c7cc5383a4120cf446b80d1019e03349c1893f0dfe167c4a293810e0224bc355866b1ee94e0e038806d05ce093a9c0c9450af2239a489c133061d235e48988d6a3ff1c0419c91fea6ff3b8c2938eeaa6fb1b8c36d8330a6f70bc436c4913a4123f244895379a59207bc9bbc253051d4dd617086c4a6e7029c14b53718dc60cd29b7c07300e2187a9b6cd5d04ce2f9a9b5c3cd2379389e1508e269c2706447094db581c236d2844c1111b9d10fe048843ea033019c84445858316161212bc25720311d86305876105113a6e20c804100f50b7e74d837e85a30b7c16880d8a6d3017c812813a8bc7178c1ff5367841a491a9b2c051010d4d8e37e86a10e4d4d862fc8b9d23594d7e02f83d8a6bb040486552678e4e0adc933835d023e05b21bec2c506f94d6e178935982560c3a6cdc6911b354d5e27f9355825a144a9a9c2b31e59070e0e18386a2571764895526b860a0c0c38091fd0bb24b748d6926b26394d466d58cb502ae37f27d2c0d301aa1aa2705ce0b1f494d3e7db8fa9082a338a867d0cf065d4d3636e86df02450f4e1e99280a69717649a4c701045a489a9a3c0f101514d162ee83c70bf14d0e30085fb0bba) (ReplayFast.packedGroup 6 0x1c0404b80952366222431085630e52240c2b881611dea15a446a4621927625044a3836711921bcc4754089804a032c9f5402581121c4401280890672188449888a1271e248c313923112810f6e19c82f91ac90096044833905f238fc3108711109e24c449b88890196032404b8bd718ee251c1b38025280e24ec35682551a6d00963108931004a01d449186270c5625041ed88b498ef022419c82f90196032406380bd0dfe31da5ebc08906ea1c4448b893711120be419c80cb018e02f40158833039a06f44758153065e1bfc4a3859f17ad31de84c832e8c430224310834522fd1886044802500ea188247dc099012e477a310c93711120ce417c822d1c7e4834127824d109e178415e81ef1ac624ea044d2090112228419e88fb0e02188247dd2090112228419e9231241224c447d884f012e391c44489410c4e248ca03893b18e7173c3318c4584aa192247dc02524120224450833d00ea024c16d8d771e7a093c4a08923045a189c4984089a41221b40498097188a022493882dd11f62222044d20910da00bc00e80890e0208b48fd8df5218e34aa044c0252412213c62286af012e24c463c85ed280e31cc63b893b057a49c4444825501120a043608c75082a10747934c79a412311404c801d012e00b404a89231bea086463c893b215e251c32d8661197a328a63cd209109e025c938888904aa3aac30292c898ef482442785ed280e24ec63982bd047231dc12a9271111131de62286af004a025c1408c75082a3c5263ac03b0c824ef43f2874c98e7482449894071276173c62292711112095436286610c9131161ba8025241201d406580c9017a025c04a8941188a213c17682c518e624c43138923280e24ec3538663199e3c4a639c01d005a1c0411691fb1d153116904894106ea31cc4918627188a24c2639ccc918f1310e4368093012e0de486382bd188307bc14848fba7be0a423d0c4150f4120061a08d78804b4824012475d90f2095447d439f84aa21e4221887281130e7c30386051da50096012808918f23234a038097127624c4427875d24e2222412a8c4310021b2c64782431faa18023aec025011231e44279407127649c4444825518821d7411a8c769883024c04b823d18e920066468931004a501c49d80cb0192025c35389410cc60e7e1cf8f2a8113323401294070196032404b8095011241148f882e705b624ec49888890d4e250442782550cc6329c795823b073f182476b4089991a0094a038097012a4824400893b1262228466486af05ba213c66a85fb0dc60d7c44482551936022411d8245191d02260498089012e31046508605092a329c1cf8ca518e61044071846706ca0d8c88e4cd5804a48246468cc905ba213c49894071276025c04a82330482310c667c255194746cc4444c9b8132025c651823b1935332606480bd0126025c98582ec991f3b3c3048f14991b48740124c43994218246474c3f9a3234823aec093012e1d746468c3f04ee310a646c27904f6323263cc093012e449261ecedd0c123d1a199c6df199101de67985ef19fd00969048025187a248c03b89410c4e24c4380833280ef009461e8923128e026404b8c790c86389432d865d12621984371862b116a333c66a80771ba934ae93f888880ef02640498097012a15ac88884e71182090411d82dd048a01dc6fa8d2b08ce3ada6eac8a11066025c04a8917037a380c1af888899ab024c00e8097005a0b9c6bb884f04321b2c2188d2e999f031c05e8ccf11420b9c6e59111038d333e49b8889197a251a63cc025187a251c06580c9012e025449d8c79236622241b38ccf06720be471f884f04aa335411689310d5a34de3398f1e99ab031c015927a999f025404b91b31112024c00e802d199e08641208292999f024c04b8ccf05ba0a42667c097109e37d412a8ea898f324ec0128c3d128e032c064801d012e00b404a88a123e20b9c6bb8889109e095463c8df504324ed449886ad0ce63ac263cc095114247c44448d77109e095401289231b964e149c68237216a486c4608c7912624f5430f4c75846e34da61ed2712412222437f80cb0192031c05e8c3d126208b490686e318ea327e84c833098eb024c04b824504860ce4148886d1bea431a61ed2710126025c49188890c4e2504857893b187a31d44918627128218ac45a8c791182327626f93d50d8531e664d940d18f1326e04c80971e4a182476a4c7988c6248c017801d012e23541ef83b51e4218247684c3d8126025c11e823b046e0a4442782551a6d009604b8095236632746228025193618149048923111218ac31388b5128242bc49d8c3d199e31cc049809718eb09546ea884e98e7025c64f4c3d8132024c04b809518e630f463c8255281e213c63a93f508d22302667c34d259132766228c9b24e200943028c9d0c4e48244a092e1128e22244508cbd86ce416264ed2091245326e90489309917026404b865c866708b406580c9066531de04b8c9c988b032c06480c7017a1c046224621845a1884371832c988b08b431086e321320cd249bc097012a385a424c849126e0954441475d9882322c13e8c9a8c371bf42f0861a804b31143ae809518ee025c6508025005e007465e9273069a2222657c5631206110c2b588c0988b32bc9048093188a026466789230c56189c45a894107b63354857893b281e)) (q (ReplayFast.packedGroup 6 0x20a4092883911320d0c17c8701045a327a41cc1b102f920a61cf881d1936206449b894702c20f2419c90649043236c012481d87921e5c0124819873e137401288650c66216a40bc84910a9202e012880b123e18b448d480b925600921cfc3c9004a1e5c1cf4807867241023cbc9410aca1c0c049809507d2158c29e475d879224dc4a0856510ea201c09681b1067235e22cec897111e222c405886e873f0f242ce839f0f2e205c3ae881d126e20646e58897111e222c448911f10dd20666e5883a8ebb0f242ce839f0f2e205c49b8099012a20743ae883d108e2104401884310711d7640c875d1041206604b8095117221cc407885302c206c4711475d8126025404f875d10f620a444081b102c2344a3aec093012e20643ae81b11a3d21ee04f80990126447c221880703623492410c099012a23d443e8821123a210e0b081b1088638a2405c2551015207604980972125205e49b80250132025c8ca8e250cb6205c33086eb1b961c7c012881d0c5221f41b38890903b21fc1b388948f2f0e7c2ce84dd07920094015801d012e04e442d86f90c52389442e439f8b3a13741e4802b003a501c1cf81390df10e7e1cf94070b3a0f2410a8797126e0f2404c8095103a20f442388031072110c0b08e290366209e2b48842903b24dc1e480990126209c429809f103a201c44084431a4a06cc2b4887a903b0f24049809502c209546898829036615a440e485390e6095445e4827926e025c04a880b10e6203c0b08e23036615a445d480b8132024c04b8095013e34e468a844302c222023cbc9370126025c40c88b91082027c3ae8d1f036615a4479439fa80e167426e83c90056007409d86f9126e08541cf88410eba21521cfc3c909ba167400e802b02761be449b83c90126025442a879710160e7c46688bd1102211c096809f02c233ba1cfc937073e110c41e46f990b2214c42f84430f2d1676049801d005615b409d856b0792009438180950a7a0fa61f48d7089bb167418583c90056007437c856502721e5c26e856d1015137609584dc903b009404b890f280e389448386291219202e01280971032203c2218829280e20723cbc099012602543cb880b1c5205ec68d481d904238943148826902f009449a862912491be637c80249017026404980950f2e35ca2cec0250b3a1be6185880517291676012859d0c7218b437c8565280e22945ca812b1052202c4138ba70ad2205c407881d229d229631088188df300942ce8633104218860958b948b3b328426ecb9500490f2662183c9004a3f2447143c98c42310c64688510b3a06a40128099012618cc31c862d0df2208445488a5118a0f2424484b509ba16b448348a588ee009237cc6f9115a22942ec85f907520f441ee88a28df3031c05e86f909ba071a428c02510ca18cc31c862d10b621445d3885c991b310c310859d004a0264049802b003a3234647886510b2214c319862d10b62174a0385d910be3d042218837027215a404f88051a05323e06380bd191e071264dc02511fa18cc47a4c8f991a323c64d86210ad22012650c12b1059326e00e802b0c4204e42ce94070132025c04a833d1ade36646d3835d1b420d3443c887308862202647c01d0056188409c8c430b3a0254647882d11fa04ac19e8d6f02c249c44a34c8f8b3a06a40128633104223d4095830f20960bbc753887c991b031c05e81c69887031c05e8c43038d31e600e802d11f5310e06380bd038a0b9c00e8621188600b46bb8219017a4444043833d04a1310e6218c7905ce501c06580c9005e4444362934b0d5931e62d98d949887031c05e81c48c43031c05e862103892f5e27f89de928f009443e8633110524ae3148633125518869c680c7017a00ac00e9229038d167606380bd0ac6071a012c0c7017a009490489170b3a240c6ff81c71066159446a8941036618824a0c5650056007409d4621825a36022cec545241220cc01289170196031c05e80930056007404a81b3038e2f5c49d8621128e16742ba8d291c5a05e40b089411b052f5e9048833004a245c0d980c7017a071c0498097012a2f5c7118c43126e222412a9093109d310e419802b003a02544368139025635aa5ebc833122e06cc06380bd038e2f5c2a280cb005600742a38161111224dc4368139025616646c14bd78132024c015801d012a38a40b087971283222449b813891f70b7410c45a78ae6169a37cc09901260f2c2444621a412501c85789231282189c498869511f502260de8e00804b0094065802f01120ffc37c840681130094044862117ae213c63c8c8d24e215ac46080971c4a24ec44482550ac6240c2218c431112228404c8097128e0d9c78e4c8d805e0b9c36484e7232131e631080890d1615ac46080971c4a24ec4a388eb0ac649dc4814bd78c4215ac46080970112389449d80251aee310c63c8563128e2284017801d1206110c695836717ad31e631082dd0d89310e065802f0d161b0c27383fe8c43310c42790a10c41310e04b86211c8e222404480250196032406380bd188631e449d88fb0c3242645ef4c79928e250406580c9012600ac00e8097012a190c12a86650d5238e469e816102f2240c6ce8c778aca04ea621c0971c8e222404c809523b2158c34a89031276058412a8caf1c6d2f5e3308bd720d2248a5ebc2151885188604491a51142) (q (ReplayFast.packedGroup 6 0x231661d8cfd055a1e34678819b033e33bc684849f188600fc6798233118a039c67c4c43833e342424f82ad00ce061483f80e713a32e5467c478d9a16109e5ca8c431a1a30ec0728cfd030a03540698cf9053e0ddc4e890970e321ed43d387590f1a0b341a482750d5e35a435586a919ee1864321834d1a021e54677842703463422621cc3b01ca33f45ca8cf90d6637943d18855217a2e9e8818cf2972b08e467d49d181ca0ddc8b38370884f03940c284150a4e126c213829f046633e24ccc23919f20ddc4a3c6b3059923160468185118a43fa4a0c2ad19f924de6838935988e33fa495c0e92231249e30c89258962101a462c03f1189247e14f82ad19f2343408184a722651e7620a86090f39246e07f8d60911f12341c8844a8c7b33fc1c7863c8fcb08ec4378cf88c77004c029c23d19f5004e029801312363402009cd07111e34247f68cff00a633d4685802501f201b4304840d071e126c1fa87c9214641ac3ed90ab19ee0adc0098ced033a35849ae84ad1a0a340c43a8cf901de087e35b8826802733d468586091a0e3fb467f840d071e223c684849b07ea1f2483587c72016087c009917c80a7014c7f68d0680a7341c686892519fe342c67a860700a633cc03b891f23da102420b87931a0a1f942e0863b10f71c0c2a040539a1603e40298f031ffa10a4682887b1a01249668586b310f1247e679807727352476204841b08020e5467f491b9a0e10a480780232421243e1a68162921b0654033890d214e422c85f801322a92436006800f1bf5241e8aa876b23a923f635a90c291f3046c99548f5a0de01f2479cd03273a3402471c4911fbd236e68288cd884a341a462ccfb046a33ca45ec64304e522ee3088cf2917301b407d80d8915b0d240b548a983160a7c3f548a5811e0a948534899816a02dc247848d0922124c6808d031a12343404c939d26a6097c67c4897a0de088244ac39d1fa51d563aa8e76912333ec1928cec911f03e48ba488b8232054a441c4111a1522063048d0a90cb03e47658c3b10ca21fe01f887d81d201f243dcd071fda33fc1c78d0d00121ac467c82410c7921e667c8875848a33ea439c0ef0d6e133a437c0091a152196209840b1876341c7f68cfe859709dc165485f864a33ea31ec60519fe01dc2068e57248a18f242ec19b19e1216e8028d0090b301a43b190670faa005c2264821811e49423ddc47524b91ea60128d0a8d43181c23d88208c23090c67d457f83320644684855d19dd0fee6828603053a11ec89b848f092612446808d0d1a12097c6788cfd0fee33b40d283fb200911ee001800f2325097e301819f095e01cc30c8cf51a160a74012825f0f0a036468280f9187610742bd847b1a0515ee048848d226d11ee68580f91876186467a860319fa11ec67f93c120de1d021fdc3fb004a18443018073278241dc3a1807d0072054c08e932e84bf342c30c8cf5053a180c15b86a10d321a3c67b808f03b642ac83387930fba097c7f28d0509a312348028d0284bf067c25784090b3e168c2dc8d050d6e12342688d0308c6377a0d7c1951b8633b2004c7a91c4e181420882a10d6a03bc247806b00120fd43e490a30f761f8c3ed863d0c7e097c33f84cf1a6606bc85340098d6a0a8407786050822123c035801100120fdc3e490a30f761f8c3ed90a70c7e19fc26781af86d615fc824400980221ad415080ef0c0a1044247806b00121f6c3f790a7099e19fc2bd86f306d61c82004c0170012004435a82a101de1ea416582750c0a1044247806b217a42fc03e9155187633d411b8cf304ee33dc27c864304be1edc3f487630fae133c0d7857b0b511ea6302841105421ad4077848f0f461e7c3d490a30fd21f7472b83f704be19fc8a284cf071a0e4c2bc864308c6340c94b8d088f1333e415080ef0826356467a878910ab08d467d478999f2342c30284130d6a03bc679803f00fa1e243a587bb1f9218fa144c2891a01214e18c904100ba04ea428cd172251212656b81331435211e4078998908b21146e384691a09211623584651a05210e69789d0908303a489f8826907f0e3c72b481b9036306a41ec109203120ee2c78ec8906f01841ef482d81ba3ec2414c0570281209e232883e90430aac89b481d98f20a5233ed11500f50a9e153867c90331a0c9c94015802a0fca40bc1a30aa605ba407c1332499202e08f816a900703f49b2479781f61d7602a80868df3104c2058cca8b3b38c41eb447b88f615449d644dd826639ea1e4c5cf10250e7e116824e842b027c12a890a804b00941e484dd073e202ca03859d0df2085442c886510be2504316885d0bb221547a08255106d08562ce880b073e009410a8941100623f4316924711f1085640582150df20d24a03839f0792203c01246f98b3a1be449b887912824e343ae886e8df3167426e83c9004a1e5c42c459d805600742a2859d02721be22cec59d10160e7c0128937110618b4895887e8b3b15142ce88170df30f244059407073e137442886f8902f0f242ce83491016501c1cf8025042a203e40b862d2256249c6b6884490070844405459d824a0d24405802b003a058409c813b042a15b482581810b3a203c04f88028b3b15b42a29407107206cc40c938f0b39206610a882690170e7c01280cb0192031c05e880b103224dc4a3881d19362084319882d02c2) (ReplayFast.packedGroup 6 0x33d403488f321b61f8c6578d090f3632f63038d0a8f371c6c486866f0c861e6a657c8f30066468c680885f19ea182c08c8cef011a24340c8873691e7127424c88f2994f1c04653479b823233bc0c8885f19ea01a408d890d00621e6a653c6031a1a0464677819110be33d4034811d0236243401886e70bc21e6e6508cf703b60d343cd82610c8a340c4108033004e00ac009848b0926127422d8d051a02134c8c8479b811a2434083879b215a41f48758163093a12642a28d01203a340a650c35b04e5326e24e87e51876104c8528c998c0a342a45ec44d069222f2621c01322fa0524684859f1a0e16dc6218cf098f3341476580fd19e230ec0ac8415010124364868b9519f22e9e14f8cfc93cb00cc493414f829e40348cd4617860a04641ad46138c26185a4e8c7250db6195a49bc197032633b46778119123f004c0a948e3831a238a483c2ab0a4e182c48347b18926127424c8d051a02340c04c87f889731c64678818901b602f467c801300ea05640828cfb19fa247c1bb83710f6242f411a8ba6884f0c1408e8eb280ef0acc865401380ee30ec00984090972109c6804077802601dc68284b91a02035420c8936802701dc68288750026124468489d118f230ea4e8c0771a0a004c2468d0309723404683894788524012009cd07002630ec25c8d010852109e06a80c1084d1e36214842787fe061e01180868027004c67880771a0a21d4213808d0006003467781a119da33f40ac8c99030d109e03b8d0510ea1e342138cf5030a327c89b401380ee341443a878d084e33d40c28013033630ec6778cfd011a0aa489b487581d203b44a3478d8c0612e4680878d187621d449ac4291a0d21d625c8d0101aa10123c6c603097234040c280d5126a21d420083e1072a340c67f80910f1924d6213890d993e33d243ac6031a0e12e46808185084233fc0209119012227423c6c041223112e62138cf5097233b467e82a900ee34140ce8cf101da1e3461d8413091e1cc43058d0d00ee341425c8ced033a33c4076848f034233bc0468185084e33d40348cfd05521fac3eb81a51a1216943c68c3b0826132423188e30d5e1d7c3d580d501a6180c35587190b1615142a38d032232476c0208cfe8f1b109c67a806900ee341425c8ced033a33c4076848f034233bc046818519fa0aa485390bf10ea1e32453c40b235521d603b8d05091e12e467681a119de02340c2842719ea01a40ce8cf101da33f415490a72146229c68344b980ee3414247842719ea01a40c28d07097233c407688750a4e34240d18cfd19de3a3c154808d214e406485190bf02b230ec3c688a7881210bc685912719fd1e362138cf501823c0c3c6487599fa01dc68284b919e2123c076842719ea0aa4440890c897301dc682848f084e33d4009819b033e30ec6778d0919fa03a429387fc80ef01dc67c84b910ea30ea03bc4b9187601dc2188d0680ef0354060807709ee15ac9d24077897230ec31d8cf101d6109c67a829d1a1601a40c280c10d5e1844679893503a63f5404380770c02008c453897d13ca1e8c3cf90bf0fd6455464d86031fae34024f2ccf101d6109c67a829d03620b3249ac6af097230ec7ea842719ea33cc0e984b9187618ec678829d1a16030467f840d1a02021c0118fd70c0621768aa90bf0f461e466f28cfc8f1b1e4467944b99a16109c67a893501ca33c40ce819b19da33bc67e878d097238443b6900b000e41ac3a4885d0c064f023c6c42719ea328449a80e519e20674676819f1a1233f400b8d0101ce33e406a80c10f1a341c68684250b821d9636084f6802f182420a85270eca005c76149359942109c67a8185126a3404304841513ca327e1548cfc926b109c67a8ca1030a327c6818091119a24d43c68d0d19fa0aa439b86031e2d24d664f8d0318f2342465080d51a0e329c87e8934994f02442138cf5217a387c67e46a185561a82652cf6704e5328e2f086530c39328605a8c791a12126c68084971a06327e6468d0698f3109c67a8185034a067c6768c7919f9326e05c842719ea18241104c79998a33c24e8d39d1a05109e0c2842713a233c431d819b033e30ec6838cef1a1233f43c6808d1a1a33ec11c82351a1633e467980e7053e00fc63c8793883a1e4a4e8c9d1118931e66828c791a02105424d911898f3186421293b693a3109c0ac8890933303ac073894799e218ec61d49418542251a213c855084d217603c807f01d2106c20a8d0519fe166c680442799e6109c4e844b9833a066c676907919dd109e0298c3b007e039c67d83251a1633b425c842710ba33ba3dbc41d01d21e4e24891188f1b1e4c3c68d0a8f27323c683478d830a0354060878d19ea0aac303894119da341c0ac8cf10336067c6778e8f1a1233f4046871b04421cdc3c7879301d2402c3db8d0522fa19fc2e08d010d5e45c24a0c2ab030a067467880e518f21a823c6c065030a1e344a08ced19fa06840ce8cef19e2023407287eb19f61e7c4cc4c8f893a124c24c8d011a0a340c646c425200931e62048415083610746808cff230a34121fbc52707ed310e0ac88c580a630ea3c6c053187623140468cef033633c40ac878c918b30ec67e82ad030a23140ac8cfb19e208e411a819f19f2342c6798d0901ce1acc01f849f0e36474c88c87e3082a106c20e867f1a0233fc68286030b35)))) (q (q (ReplayFast.packedGroup 6 0xac48998077229a12846868d091a06342c302875a8ef305743bc826119da063c04682891a0224343d88d0d19f608f46858c3b0c0a444a3d8c08d04c233b40c7890d00ce05743bc875f2016436c3da934d051234040838013060a45f40918d090a16341c2598c430b321c642db8cfd065e33c41b8823906ee33e23bcc2891a02098467680270056004c245849d0936123c6868d091a0a0ae49ae914d01b20c1407e81231876142c25c92ee8ca30a24680826119da02340c78107121a422c68385271a12019c86d87b50b0a19441b64749851234041308ced011a063c083890d2116341c2938d0900ce436c3da834d21661614328c37522e633c2029c05319e90a261308ced00ce24340198289091612bc25484a3096234246818d051a1a065c04888750ec61f746838651080610242108cff1a161ac44134651851212bc684826119da122c0cb84a31a0a21d4083890d0952340c048908b00ce1d8c3ee90db0fc612c468680c5003e180c1fe80871876342c20e86b1099e15e433f428980660ffc42f900b0e9224d461d889519ea194467c8d0708420a2467f46518026194415887b10ef1225649a8c3b10be402c3a4876d20d61024486821b112a33e405a8650912b1024486800700f9086e6f58007800e086a42fccfd08120984676890d020e00cc01381950292101c30189351876341c0ac842519e2341444c887510b208b467a485988f61cda328c26119da019c486803310b20ac41578cf519fa33dc0ca808f0ca2429c43a8d05119a0ffa3b5c76b215521661308ced121a041c013802b002603643fc88b901b603fc6828c3b19e205640c481492032402c001874900f61fc620e8d0a8fa72e5467a477993ca34323bac0ff19e205648394651a17e454485542898e82342a137c775217e076c10d4261806609bc68682890fa619441378d0d057233d415b8cf703b62434130888122a90986328826f1a1a0ae467a8069023233bc67e82b719ee0d340ed82b319f2266442c80d7011a243408380330f1642fc8568773214e09840b184950c86217a144c65104de343415c8cf5056e33dc0ed82b319f2266467e80d7023233bc08e811b121a180c6d98d010fe21de48aa426f8ca209bc67c82af056233dc67a88950f160a2430190aa851322543c5865104de33e41588cf5055e33dc0ed82890ca2035c0198406912b0464677865104de33e467e82af19ee0d341588cf503b6216406b890d020e00cc856877304c2058c321864510bf15142308d0284df217c680826f19ea194406b80330456101a42fc85f1876019408c8cef0ca233f44cc8859018602344868013093a436c3d3889506ea0ddc0e28cf0912b26644a08d0a90bf0464677865104de33d467e82b519ee0d3467e863b19e20ddc4cc8e5b046e33ca137c99910b20464677808d04de342424f885f187632f44cc922b11751a863508d0a84df243446d8493093a12644798d051a02340c301826f112a33fc61d8d0b112e1d0246dc0691332216408c8cef011a243486d87a719fa217c61d863b19e237943598d0a90bf216408c8cef011a243432880d70066217c68088bd8c161cda42fc40707fe180c204913690b30464677819119f91eae681860327391e968588cf68ca3194467e466f8916041c01884b1096612b46808d091a06151c70483931179194642f8cf500d20464677808d023624340838031032219bc3cd87a520fa194424584b1096612b43b18d011a12340c3ea85471c120e4c1a68ca7089919463d2907d0cde1e6c08c8cef0322217c67a808d023a046c486803100261eac3018db31a021fc467b8ca10ca2190c3298d091a06126c2a388588fe3064448681070066076c1a688212156058c24a878b0a8a340c85684610c860982328cca10ca21a54373917919891eae0158027002603643d2907d0cde1e6c08c8cef0322217c67a811d0236041c01980310f5632bc3f88d0311b632848018cf70a8a243a3f8c0330cde32bc4928d010f360464677808d121a064442f8cf500d2046c08e802b004e004c06c87ab0ec61f543d290f500620e4c3f88ca10d5a33dc38c8e128fe301a40098643089a151466286e70ca21fc2662c7230b4132be337879b023233bc046890d0322217c67a80690066046c08e802b004e004c06c87ab0ec61f543d2907d020e00c46848caf1a06151c704834d19ee3284321844d07261f4a657ccef11b611842b3845a91b701a432186530fe34c3c67b47ab8f56342424d87d3924a34023d5c013124a34042478d050f56125468147ab8fe2139427692970d0a167a3d2c66f0f360464677819110be33d4034808d023a046c486875f0f4a123c2468d011a0636cc9ce47a58066046c08e866f023233bc0c8808d121a217c67a80690f361d7c01580270026122c06c87d31a121e943c780311a0a3b2c8a68cf119f20ddc16686af0f56340424a8d030fe2180c8558cf70ca632823f8c6a70d56193c39186e68fa7124424d8d010f5736cc46d91e08f37009c015801301b621d406c84a71a0919be08c8cef0322217c67a811b121a009c0158031002634343cd80db10ea036468284a3094a12846808d091a06182c38d85470f561fc43e9866f1bb6329e3218ca119ed1eae43a8d05094a34242508d030a8e02d43d5858b0b4606dc8088cf08f373434653811919de0234486819110be) (ReplayFast.packedGroup 6 0x18243028cf51a1a0ae4865426f80a60044009826f053a2664685863b19e2062420f8d01091e10449df441f8c7633c40c4829d00d2342c35b8999083e341c21484d121b61e9c3c8441f9a0e02444a38d0287f7123c2059122870333e435b8999096212a46868d030702077c0f38cf31d5a33da1c0c4a91a0612bc68484b11a1a26640088937118a107403280910542122c47e91191db600e41ca900686e3341c68e87f119fe4e740208d031a162e5467c86b710810abe1a4875884370a7485e90bf04350a9e25a829d1332180c2bd8d0307f6342a144c5db0bfd09be0a98cec84c3088461d42238022247a110c0e519e2266467c88751a0a004c67d83812176341a0b1c01300e24aa467b874b0f4e1d0c3f48065004a036489982b919f2343467e89990d661264641894106d60a9a0a3c18d1e6502d661d80b5083e33fc020840900fa1d0c83b8d0b004a004c24f84971a1a340c0a3885519ea0dc40098d0b004a01cc24f8d0d092e340c05a841f19fe0104204807d0e86134c6ef8653231e33da0a3c39d00e601dc493824a80ef040c03b40b999e230ec0ac80b5016e02e40a3807120e633d20a3c7a90026051c159914c828f33c461d8cf90242122c00980d90fee33d425c81470916004c2cf412185721fdc67a401180660a24680816319de047c09080110916127424d8495091e34346848d031a0a1574230864f0dce1c8c31181478b6a341a008c14719ea004468482891a02004c683822110ea26641378d0519f2035c2da82b3055e16646868cf70c1642ac9208650844309846768749051234040a38cf5044211346868223110224340a3873719e91136110814719ea0a24680890d0c161cdc1448d01028e33d43058661002234240b18cef0066009c0158013011e02444128cf71a0612ac2ae846101b24bbc32a86248443051c67a80111a12058c67782891a0200cc00980d70442023c0488cf71a060adc2ae84611a1a168432a860b0c4a2092110c14719ea09846768067121a429c85f82211a1a0dc615b87a484430a24680890d0c1608820a3c0111a12051c15a8cf705723434047890d056233e44cc826119da019c67e81950ec61f5432890db0f6a035c009844d19e20ddc0ca85a10e320dc2328c16319de0a2468085450aba376c681444d828e030c0088d0922ea341a0a3c0111a120984676890d020e09bc0a3844d1a1a088c3a4908a889b11343ad8c3b051234045ca8788828f11340088d0904de058c67782891a020984676890d1a0e19440a3876b1a1a1d6c61d815919e216dc3378d030122326a3b5c26119da19440a3844d096a0044684826f02c633bc08f82891a02019c4868107004e00ac009822309661fac3af80d90e86402c62186ff219e0cbc6798239047a21940824651889a0044684826f04c233b448681070ca230ec31d8cf103121d6c686822320311d6e14487e51a0119461308ced089a0044684826f121a041c32890190e93065467e466f89564fea328c2891a02104c0088d0902c633bc01980130122000c681807b0956157422c874d0b32118c3ee85a3099111360088d0904de058c67782891a0209846768067121a009c01580131a0a1e142528cf101b2062468385b50b32157468180910fd61d0c63c8d0a84df009c015801301b621d406c84a51a0900461378cf505123404013802b0026004406d88751332341467c80770562343464c875a802333f400882891a02041c1308ced22fa42341378cf5032e149c0b18cef023e019c486908b114a33dc15a82231a1a0cbc37f871b11e100461448d01020e0984676917d0ede1f2c1378cf5032e149c4868239089a33e41f989990022422a226c23d1a16105461d426f889a33e41448d010ca23434305826f051234041308ced020e0abc67b876b22f909be3ad826e8ca3113467c826119da065c1448d010a4e243408382b30f36422c111c16319de00cc018808f012233dc1118d0283b7182c0ed444d933209be1308ced032e0a246808527121a22040ed4223895a194c139816908c1076e64a89e307f1058e67e81db02c633e20edc1db1a1a0984676818f011a0a24680890d020e009c015801305661e6c11180d9117203fc0818c3b19e234140ac848f2031088e0ed8d0d04c233b40c7808d05123404033890d091612b425984a70ec6340c6848d050f960e4c293888307e5058e0b1899903b634343bc8cf504c233b40c7808d05123404033890d004e00ac0188013044643ac86d87fd0e9219443b987cf0f6a149c67b83491a12341c337827301b2190c3298d03072611342a292ef0b321c642db837106ee33c2111c2891a02098467680270056004c245848f01b2341407e8ecb18761fdc67841639332076c686877919ea0984676818f0512340448681070066004c06b82b719fa33dc1a6826f0e92058c24d84950a8a342468184610d3a16820edc1db19f226643f141db8f62035c1448d010ef233d41308ced031e041c00982af19ee33f40ed834d120e088c3f18d091a0e1e2c43a87731a0a313c0b147e38512340424e826119da063c486808d0ef222f467a47b18512340424e877919ea182c1308ced031e023448687370eb70a24680826119da041c013802b0026036c43a80d91a0a12942508d090eb6340a3bcc2891a0209846768107004e00ac009877901b621d44cc8d0519f2)) (q (ReplayFast.packedGroup 6 0x1064082800f0e961d343d387dd1a161adc43982cd0b460dd40e4400f80a6035c61d4009844633b40ca800501b6014c61d80650fd6429c3a1908d001e002406b8cfe801f088c676800501b6014c61d80650022004c6828ecb020633c467c821d0b0a22b46774009844633b40ca80531876001406d80bf017a004467d8321064e0024679803f0fe24462004c1df0ea9001e1118ced19fa065400280db00a630ec885822319da33f40ca800501b603140298c3b1a0e05646788ecb01fe33e40048cff188e340420980070006003c8988dea8013010406b841922321d0c007912e800b03240578d05007200246808221000a33d414e8053187626640908cff0082106488c847b01221eaa090c16319ee025c01c80091a0201cc110800519ea0a740298c3b1332019400983950242429c0488d030952036415b8d0d029e180c23d84092009053e0028cf5197a2092090c0091a02053c1ff814f001234042548d030122100c301812082c700e4110800519ea2664836414f80a630ec110800519ea102410d40d78082106443e40af8072002468080730442001467a829d00a630ec4cc80650026128c0578d0b004a036415b8cf7011e03248538821217a180c3a0859b19fd032667e8191035e33ba057c0091a02035c05780c91a06024409080091a02035c30193b6824300e4110800519ea0a744cc8736815f33f425180130332062c6848cf123423f942dc80ae81af343401c8221000a33d414e805318762664204821b0d42342c3d187ef0d66181c4a0867f06d633f2064c0091a024e74002801300123404039909104420af468682bb19fa00e467a80531876266406484090d421c042bf8ca320390326004885a8073341c1118ced0916002468080730442014c61d8013191e343401c8d090922125c6828d03084a42441f081210d1e45dc6784039991e34341118ced016e002468082211332014c68e8cff0072341421280b904be3c5a01cc053187602dc0048d010442001467a848d0832340c153939c801300440098039016e054c004403980a630ec1108999000a33d414e8881089a342a004c0091a0a08840028cf5053a014c61d899919da00e430180c91a1a342c22691070936340c68480b9001234142a88ff4819300e40298c3b0442001467a8ced0012341414e89990026356424e81db0812149c6838d090b6a12947f180afa0ae167a01cc221000a33d414e899900723434305849d104a1cda01ccced00123414110800519ea0a740298c3b057a004c68584a70c1210544128cad220e44046818d09017216e401c8cf7215641dc3a187411a0e33fc215847509e100e69e28c870ca600a445590e1252d0026110800519ea0a740298c3b1332104c24788810e61001e03290a7223242fc003400584420af40298c3b000a0ae468680af1a0a00243c48d00801300e400282b91a1a08840578d0519fa0ad467b82991332014c61d8d0b083a035c1158cf307c2002201cc0050572343411080af1a0a1ad424982b519ee023c67e8299019201c44cc80531876102406b8cf303be21bc6808d0b0072342411883708073014c61d8065002206643c987eb00721f5c12b40d7811e019401f827703aa01f43a1874b21821e9c72c825b05960b241b286670fd502be00282b519ee0ae468682211332014c61d8d0b0d66215467980af0596190c32287a31a0642f43dd874119fd00260ef822100a630ec00282b519ee0ae4686829901ae032403880111a0619140b1874119fe018401b83950736340432f84150c0a08ac5ab400580e2004c0028d052122340c0a780091a01053e0028d0500e2004c251814e8013001468280710026002468484a5029f1ea406c4009800a34140388d0b0442014c61d8013004a03642538d0d0c0a0a8449b9106800b01c411082bd00a630ec0098d0b004a107406c83811a02002468684b3095a342468189371122149c0a7919b000a1f2c3a6826e85970a6c16542ab808210644204221844233e2137c41310f9088668587d30442009400986070c12343468082618566443a110c26100a630ec0398d01082a01c467a822104de33cc11f8cfa84df4fe401f88f484c309bc68680531876004c200849f19ea187c155841f227633dc130808f215633f485f84b9044633b46838195191e216225cc0531876106c67f8d071a3a323c70f8d08893f08b4200c7d304de34340298c3b00260aac20f913b19ee098485590770e861004680849d089910060298c3b123a014c61d807d008233fc68383950842100220fc2ab004a014c61d801301ae122c20f844d1a021fe425784a91a0a3424681841d126e15ea226c4150e61107e029826084df00940298c3b002601dc1598d0501b221d424584b1095a340468191210f9241ac3e2803f19e608cc67a80530f3a30ea12bc037072a0e7467f8d03082e209a029c8790c22342c12b8d0d004a01b41378d0501fa004c20f84a301b233cc0298d0b0d660a6431d8cf10c0e074c42e42579a160094036826f1a0a03f4009841f094603644cc82bd0c7633c415c82b719ea33dc67e83770c2233cc3ca82571cb50abe157816a883f09bc68280fd1a16009431d8cf100da004c680841f089a343425380d905720adc67a8cf719fa42ac85f87a3191222ea226cd0104de341468586b30c223f5431e441f81fa342c012806d0026) (q (ReplayFast.packedGroup 6 0x2f6e23387f497a32ffc12a8aa8974f15ac1f24b5f96be30845f88c32812b02547ab4ba1813e00125cac5010ea92d5e2ac84ab0745051e2d281468eaf123423384c90eae028259fc3b508e51426373850b0a1200da598c7270b411ad624986b5099d29262b8915e946b3a5c63f85fe93d31bfc13189e5a7764762243c48712c1278e05c84ad1ab9266627686c6931b0fac61f4957959206e45a3494f80fa1ff401e8004928f35a41964941895a4e2a10fc0ef082e087a49bc0971a9914660468518828f1234076814720b924d606080d509ed249e2ba85731661247e2328646923b0874099895691fb124c47e490f986230e43138c28921b280c50486271401241e39393530e5123d601e80e502b601e2479c08f0536429a0fec5cb03f9134e6ca833709a51dfe3bf8b0d2359236e1338f98919b1b7c371861c918b031406a81c4917b12b48ed48bb88a219ea456c1a302dd229e04d8c40913332c483d8180912f36d484a9086912b04ac4b24891837a22423c0c72f0f0207fa448d2890b51220e0718882908f083416e86010d961fc414b477f8efe17e2407c80f108e04ac51f41418066008c0a0477f85c6085c30042c9801a3dba105c201041600da0dfc0eb05921dfc0df488fa04a31fa10dc21b131a04cc4a7488388ce12348544881910204b40958a3c9103265c099895883b7076c4e4487f98ae4c0243ec2f1253521e63718305254521d61d984dc90df0aa41528ece90cb3a34609485f82ea380a42ec1b91c05216e1b383528a5714042c1852a90b34c145fd4855a4e240c23d2c1990f490fde24d83f68df3104437c4841892a488a3e9c4250fa520fe232888e9043107443f4069820601a2408c48f114d202619e8cdc900703749d347fd80764ef23fcc719249d1bae38186ea8fe710c440147f181ee4fba3f7c30526591fa624992d88fcb007c72646eb8dd62f423f1c30317c91f4e25186508f932c9459f857916651f1607980a6829f15740a747b180ba40fa3d5c56502791ea607092008f4b0ab487b47a3881a20fa3cec6dd19511a3626c868d07fa44323cdc6db0dc60dc2160c2c10cda1aea3cac66124ad1e4e1e88b988f2319848ec478b867a188a3c4c66b0d711de617589b88eeb164c7644773837a4b0a3b5c43922de10da3b2c19f22d51d263a492028eb708a411686a68eb31bfc8f8830117411d560b0854a8e933f245244741845a2f7a39fc36718691cf631585c71af51cde8c191bc8e6704b48e84731826605f22e5c5cb185a19cc61945cb8cca19ac61541fd986230e43318c3680d3129c3b2404583a601a413e804501161e2c2e5873f0e660bd40fe46a1813e0a1234fc6950cf51a4e37f832c8d1f008c8c846898a7a139c29f467f879617e2064c66b019119be98b86ca8cab023c86246518b821df2327c33902790c46178831082b339746f68159192118f62e3915c8c7705d42d4462389a61ca230cc4c10d7d184624784ca8c1748244f745fda7ee17ca2cfc5c50d9a450432c42cb80d60b2a2cdc0530c39161631a863316d115fe38087f28af71b8c18283032545141637e858f0d3e1c92270c3cb0c01134e1c2838326a61c9a268cea507fd12e601080310275127e06191ba88c3159c2308488893b1a148ec447b89421162226c0bd018e072a20fd15b06b110061a28e3e87c3044c0b6439b8226066c0b6438180ae029a19dc33b20810dc67528402864f197414a84ad23b90c869828c16801b003463883210c6e18c460c432198e230942f68c7125f90b2e41f849d0e790aee82b85968573099c14a42b589821ae2157c6850e4d0a9e2829348853b0b5c3494277a6c22e7417191ad250109be17086ca84bf1a248d4425b8bb217f212bc2091d8108c617c9385066e43541c1422b8b221ca2111c6e727ba04740a942218066008c09c421d825a04ac51d421b825a04ac51a41e7941227f426089e883bf02642558f2283b704ac53d41af8ae62f6a0b1cbe1176e2fe20a7c1a309c1048617083828193189c35c40b984ce197205bc4510cb902d6982871c80a71b8c36d832c807304f463e401380a23ad2008c0ed1a59003e2b3901c801b2024702881116c9002602d8d3a800f146c35584ad0cb9001600387d3193e0012003ccf9174e001600380b7044633b400280db00a630ec0048cf50eea001c0048cf5001a12d400280bf00a62264082400d844633b4002805318763414765810319e21fdc67c40098012340405b822319da001406d8053187600346828ecb19e2056484b87a71a16003c686861901723c5c05a8d08801f00140068d05020633e47658cf10d661e42006c0091a02014c61d849109263424686861906e100261118ced000a014c247849d093634147658d0d01723422003c22319da33f40ca800501b602fc0298c3b0022001c67a8009011e02440068cf71a06079c0078cff211e33cc01c8ecb19e2056400940398122340c002808d19de0034001822319da031402984b5172a041468380390e86420c6238d0122fa3424057c5b70cdd00e60298c3b000a036c3f8807c802705248389102801f00240068003044633b40ca800501b6014c61d800f19f2040c07f8d0519e210640ac8f8300f5003e004808d19de00341118ced032a00140298c3b0022004c0078ecb19e205640a4876d0f6a0aba007c2bd000a036c0298c3b096a) (ReplayFast.packedGroup 6 0x1eea455d3790d7521a65a9884d9f922ca241ac70b16a5205636e8a9086770cec40a882f96762b9459e4815902a4f2c0064823959218cc565481586761b74411870b16b61a5440a48238dba390c0f78e2b16ca1eee56587bb102b1bfc27f87ff0e491eee330929f0d76277415e82970136095c0b08d7d145d1b7654b8ae515310cee59a833b169a1a7c21d84ff0f76152219dcb531dfe471a097d209025d033e8ca80cf10ad04be097833b16062c1c27f8a870dba472c3ffc5710ea91b763ff8b1086770cec59a882316290cee097833b2582156e5908e2b20ae2c6a274c66120d10d3e2219068868b1a1432b86db055d0cee19d812f16322d4c27f849d169e110c2748fd10ae2472c5a686ed0b9e0d3c691433b95222a349608a88825f156c0978b07160613fc8c08973068a42e450e412f8ab61b7419d8b1525d246041a2851712f204bc511433b8dba156c19d92c1088641a4330882f23dd0cee36e833b163a281c1ee46dd8676205436e8b18902b2a545488a89151a2a5c22183b50e1e4ae22adc55b16222c3c58486330e0e1bbc58244d380361bfc269455b8676156c58a8b1d1632110c40a8b1b0dfa41a43308725105f15c47df8b12902b46c458f455b8676156c36e88d10676156c36e83b5102a2cf46ba8b38902b0cec2ad86dd076a20545af84430e1f1c3c8344815876a470c4438b608e1f1ac423646dd969e2cd427f816109d1156e54a8a91152e2a6431992b886771b74387855b102a22ac38786f7105e0cec8218abc867720bc387833b102920be36e870f0ab620bc1da8869258220be41a870e902b1b74387855b105e2a1a2adc6f7279217842ad81a310291c3e9e5870e904739d459248159d0a1b9a3ddc57101911c3e0068815001a1c3c00687bb109a208a443d15d0d9a1c1a411c3b5242a2d6236ec8230dba1a7c458888711562a1a443c82311621b74370882f0cba025c461833b110e2af2461c8c3109a230c468d2c1167521361da92c11099230e41a88b0905f2a444178a88916322c430d88b79fb61a7a458c00d102a0034458870e8dbb1b741d18b57238122c641184fb13f21eea455cb03160e13fc5848b0b0b8e2c3c6e081ef1156287417886d90dea2c12455c345256e0c7a19dcb1512ea05840d8817d024a04ac19d8a1e90474824411482f876a20bc54b4835906a2cd2443c01b0dee0d1c311482390461bf42f086950d3e1b9c7ed92549047003440a800d0e1e00341eb87bb076a39244118869909a2cea411c161104521362638b36906b13fc95f8a27217225f2417c4c71525208e1da90271515205658891c716151ffe5848e2b16151eee5a98b5114ba2d32387cb21238e2c6a37cc3b5098d183605691a700b20a222f4cb2125da2d4a2bfc30905f604e2261c01b0bd1082634a8cb6839b006c97b40d1829e195a067c5e7273103368e58a9281931a548e440bf91f2054a039c5cf0c19006e733801a80e30e3c1dd406d898641d2031c1ef1ab500a624783f28037018c014801b00da235c29b8bf100c600a400d806d11ae14dc03888c311a101c60318029003601b446b8537025a01bc82388e680df04b46de406d803647e42d187ff068a14f2031c029003647e419c8be4805300a40318c41115500a60148c3f23f201bc3ff83450ffe235c03880730052187c33086f900da20bc47381bd19a60dfc4a282bd240e092c104884c80df00a400d85370a62239c46884fd23fe234441790b910d100a67e48029240e23ba014c0290dfa47f446c8ae511c1006e039806f00e2006c19993dc805301c4039861f01a2033c2bf40278422356a00dc0290192006c4999209110d006e37c88230362473405f8063115601b403984370b7e4734039806d00c622ac21a8929104601bc013801b1d3e31745ff8919079a04ea05fc06d00e6018c4558437086a24a441186f901a2033405f88d7039a13d40de83cb1d3e2ffc48c40298192018c37c807300da00a490388ab104610dc5fc84b5245e235a014c0c923f2018c039806d0e1e00a445b8933106a10d421b8bf926de241436087bb116100a60148bf9102900a601488159bc22e7a00bc49b002d00a646b80c901a201cc038806d005210dc26f8887120a187c22d86610d8222c44179259102922c606680bf039a235c06480630df206f4039806d1be232147448e911cda125465648879bc224ba387c063202e22ac5fc83450ffd0326064834123f1032638789f300c61be406780bf00de01b4458882f1242032461d81bd11ae2fe4176884d19550326036807300c622c421b84b50c0601c4621824b03de082443480c9127e2fe43ff40c98192431c4a28fad110d310e15e82dd127e2ffc35f4c3b9242171c03686f900e230ec579824a98772484036807300c622c421a83a903de17d2387c9f300e601b46208435079a1c3c47388d10752409a387cc410e1e01b40398437086a0f2c05f80d125e213d2387cc4113e62fe438780cd017e073446b86f900e601c441781bd18751c3e687870e988327cc61fd209173d30ee7328e890c123a7a482c07300e224125ffc6330c4e24ba058c0b100f52fe6039806d25f52fc64178fc91029230e7e488c297cb14c43ff489d8cc61ae2446c3cd237d18962f086950c491be6446920911390d5e37383572761103e37c8ce1081e3e9a37ccc6b0df2335a5efc6db1be5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ee0dd9045054e0cee19d8b64854f21a40dd806f054e12ec4c18a2f02560c4c40488e6897718cc38386cf0dd21bbc2b284bb07ba2a2c3948571240a152a25dca2311f225e2153c2a711a206ea153c1bb10d218cc38386cd0be607bc9c241bb854e473458a82a7239a1c4c25d8713161e06ec3d94713906a2a043898a15112a4362389c2a70e262c5441ac2a7239a01bc587883515322d24438c56511862cf241ac871161e1ece5a8883512ae2d02153c06f054e2b145648533157e259456181b30b5215cc2b28ac0854f01bc1538b130f6614cc43f858d12f606c462590331d8a276c3308dd1168a47d496447b396260a9c58781bb097726045b286210e1628b4673800c83771c641a48ae5116622bc4c18b490362397c827903903760dfc25d8199053e1eca589c86900de14cc5a0877312f9255e0dc8e5f0d6e0dfa153cb1323020a9a43fc95725862d1a2c6c1b925850a9e58a82a70b1a2d243f6c1b9252216a22c6c87110d10cee7e48b2c854f2c4c3f6886915921bfc03788690b1a003446b9363045a0a9c9e88ca516be21fc19d8b6490ff18cc4c181b11cd209544ee825726b621fa589c3411626150258acac515932b245728aca9627163446b83390dba21fc1788b1326b2260a589c63326b2260236ec97d26b6289a2c6c8350dba1bfc3858b2f0e5215c42c68b9516792c3e2b4806e8fdb1fb40374b0ba7720a4a584cb091616119c2328d4096173d4c2358d42961335147b184691ea92b1e14d8ece95771ca49378726952b15cc2d5493f8ae6457a238cdc308e1239e4738a2e926f093449b82488f2f09343cb8248926f03ec04348d791ae2a62153c6e1054d239e0fb89dc910f164444381c3151d221e175893f151e4baa066d2650e5101be066806f0f1749c4269455b85ca2a52037d20900dd04be07a80aa80df04bc037855b163101be904806f15962b1409788871576159c56084ff0f15221e443862920ae2b1a037c06f254a239a00dc01b126d025600d80948a13006c28447b180361ec2483c01b120d082e00d820a8eff006c3bf4879803621e2311c01b0c4519be00d866e960f006c8a3457b803615ea0efc01b03bd1c3600d870c84bf006c12f4b0580364242004c01b00112c0e00d908e80ef006c03b4abd80364cba54bc01b28150b8e00d82e2952b006c8a44a93803649f2168c01b05a1040600d8100951f006c6cd4a8d80364d4a13bc01b04ed0bfe00d82fe9513006c98e4a8780364b8a52ec01b25bd288600d9268943b006c9394a0d803637ba503c01b227527e600d8f2c85a7006c16949e1803631a24ecc01b19b11e1600d8784928b006c8b0493f803640b2497c01b1fed036600d80d889af006c26b4037803600da494c01b1f89246634282671231239e434812f125e24a42b3806f11ce04bc499c90510d124a6434812f125224be4828b2e925313f44fc8905162101be904806e92433f245104919819e1c92482cfc91c56415c595406f8ad601bc40ac98308033f244bb406f80de17a4096851509fe158c59e412f825e2c7c58c8abd019a20544ba8401143e04ac0d8830f132605f2200cb1f05f606c4625840113b123e60958ad4825f482409748ef826604b44a548e183620dfa451c2671c8d1c3e8f88dc3065d0cee5b68708825f0cec09785670e1e228c4708acb11cf2d246a78b3c91c33f24451470f958a2ca45a08d4f16690cee43488a30ad6033443484fd1f921c3c5b285e9098e2d6c28a833b27cd04be29c812f11c221c67e4887091c32d445628b41161223660dc92d2825f13bc1eb8b65162217a40978b488e1f3f242b18b3d16ca2c442f48b6108861c3c8e148a3965e21c65728b2c86770bec37e850509a2186a066d209019a159c19d8b211f922c4a19dc86910e214443678709067521c62f483b51f922c123c5d35512c9134e37f878a86772c4473a8b2e825f13047cb40cda41204bc0668b15151215ac58b93871625033619d80cd166a2cf47159057166d033606684d309fe0f72269c871151a3e7c2698a0c87bb4a443aa40cd825e0cec0668abd16422c642b58b17037216a42b88e2b23962c6a066c8d9019a0cec1ee812e8f774ee439343dd91460f7459e8ac1166606e42d485711c56472c59b43dd89fe23845658b4902c2397c1ee84b50752153c3dd8cda91c323840b08ef50ae2472c7158ac691c313fc1ee83a91c56238425a87551cbe15c48e58b4291c305843aa854f0ae210ec8e584891ba62d0a451cb35168205844518ef4819b0cec5488a991502033446cc56b025d033654781b90b5215c471580cc914715cc594433ba4120cea417c1f70bf90cee19d882f163e2c6459088a3143e18cc40489e113b1228e45184d2905f0cec4178025001a1bf43c5c01b0f15235e5488633152d20be19d8835105e2d944688a2f101227748ec81f7259637045b0869516b5234645a84d291874e1c597482f867620d44118ae5167628b4866898090471bfc118433b86762c7c58c8815964218cc38386ef16250cee19d882f16691eee04d843b09110cee40a833b09fe21a43dd8b5f001a208c2e488c316ca08b446889dd058a09546b1864903de17bc0fb86610a2a28bc466812506720c72468c4ff04ae21fc86385ef250e1452461c00d0dfa08b496d887f11630be419c832c8f770cec40a88690e162d945b0919703de) (ReplayFast.packedGroup 6 0x8f40dd80250af646f492383a903de084473084fb0a221392282c6d10dda0c3453944e59bc23f0c51f423d845e08f42828de111e213944f98b5c863b2e74012833905f208447ec85fb063a17740e6935e8c2f06c40dc89b48a0b009419e82e71c2a1b2c95a84a70efa2a1a272c63118162dec0dc92a6864b4a5c023424b9ea20a4a11ec22f037621ec2b683d325c2072430b83390c9e252c11e8c5d1b860c943cb824b041a1b2c27285048f2f0ba416e8505814a0fa211ec243010e08f412286011ab64c842824617845e06ec5ce83d312fa21ec2b692e1039225dc6e181110c2e08444a5897f23ce0fa230bc1bb173a0f4c4be81111b8615b43008d5b0f2e257c30b894b1df625fc8f3823b0522210a4bbc1bb045e15b497081c91302084409e894b18fa254e11b832a9297252c318899112a63fac4d0494b929625dc7f5897492fb00944be4981a67a06ea4bfccb51b56056c738495f92be0444706497d806e0b8c4b6c3c50bf125ae77c848892bf00944abc601078a2832482c4e509aa0362478caf70c622b32117c1bb004a1c048de92470bb201844789345244e08bc46b48f183761cdc0dd8637a37a17641e29348837b2e147e68a46837718dc47881bd120a06ec37f883b09ce08ac0128b070d922a3c042876b1f56230c4ab81050b6e1ca24add02b022d08ae37f822a92af469c9a380ab015a10cc96b8023124922ce8d39347087118de48281bd00de18dc31888b291e323c44f981bd116523c631481bd11e23f245dd48f1920a255c3f6862911e206f44b681b315ba16a42b9856515c5255e31488f1037a1c0c0e4895b0a7a255c4af8339037239c24afcfc9148d256e4b68ad323162b724abc6291f923f345c24947a5124392499c4a50d850c8e16e8322920b06f447cc6eb0e1123c697081ba91db422419541eb83d6196a46bc9291579234626c84eb01b1187e2d886c2839b04dc0e645e38c3e187425785e28a0b1b247ea824a837b14140dd905725c206f44bd85691bc2256c527918b147d230e16e91108a0b37840dd905725c206f42b48fc9134e11dc5c441bd9bc206f47e4897b149d06f66f085051bc206ec9728fc9134e2f0447888ed0d5e06f2458c4a309a1166e6f08fc9149d14167e48ae0837b06f428241bb837618a4319859b1f922f3244acd95096647623f2c4b3056603622cdc1bb1f9218cc4d1822d0e0218844588a4a8a0b279c2d485ad06fe0dec0cc84911cf9082e7e48a4a837706ec44a41cd826a00da0ddc8c3039a00942cd850526c606ec6ca8591131e03620ddc6390b3606ec0e693630e0208b49e585630fca3f2456d8bb51546267c0d8904b0256291419c820a8fcb0c046ca83350b22370c0a98361006247ca2cdc7010c7200942cd87e5165208b419e884d25ba2a8c47c897e8fcb166c3808639039a1c0c116833d109a1f9446b897d26b624cc51347e5909a0cf41168701004a4b7447c85630fca2344528870d14212346426833d045a1c0419682ef26b226ac386895e8fcb29ac4e0935b15611c3628085830ea9166e3808fc915b62f2c116899f0362380c1768aa28b0b1c04159859a85db0c049e9835a841708b41958701065a4c4c01292dd1512054c04180d301820e7c126820b05d907362c2870d180218b45fe81cd0fc9213619e89f08fcb296c31089b28e1b1c342c287e513e630623f2c7e514ce073619c81cc8fcb18844de470d8b0a18b43868339039a22ca386c5850c5a1c3419e89f111651c364ab8a190c4225aa0e6d009041e095c18080250e0208b419887e5039a1c34950458591a2225442687010b0a24145548aeb13b6296c17c833904ae27dc4a38bd1039226cc0d88e68920b24144bdc3391301241642689051f9225ec4ab8a18909b213434a8de1184d213631c884d067a08b43808585004a4b7434a88f913262aa452d89db85e24d644d9499393262ac4556866524b22a8a4c9c9931bc229aa4c9d0d9025637844e04981845a2596380893385f20cb247cc2f9271a24cc473c11106611a5601284d28b0b1c0c34a800d045a1c042f0861d0cc2239c47c86390b0a496459448f98e021784116861d0cc24f2c6139259178d239e5a0863918011a5634a8965112a230c47c87010bc2239c116861d0cc24b9492c8aa312ff29144bdc2f126b2267a473c02511cd259634a8c04926729749c248f991f224167e48aa291f33f245e5885d15b5239e9c2938d0e02178496e811714b91a568ec869511a32254461c62d11673f245e148959f922f1a443c113027521c622b86568d331f242ba8583164d16160378b550b0a2d9a34bc6970d320362066c2af0e5203347f981a32706492a037d20900dd20d618081a306b51b3e5cb8334854f06e48e8406f837601bc36782a70ad2034492587138dfe365441a91d881a31a1415791690dbe1b6c068835a8d9f1b3c3898b49153221c4037487fa7061a148b48ff51aa11c4e36788b50e2520d69ec8e46854f202415347b383ee17ca389c1bb054e365444391d88977110c28081610a9d0a9e153898303760a9c4be8e2b20ae25fa153cb0f039212ec3678acb16920a9c517812b1e02264c18746dd88863f02367c933037512ee58784bb16922b2c0d8806f165e2bbc2b28b3c897706ec367890509751b3e0dd8905161e072456282a783620ce415344bb8dba2a42153c5411ce1)) (q (ReplayFast.packedGroup 6 0x47c442fcdc30655197e802865e9087401478b8df8903f4e4422c44138826324234ccb6f1702160c5b841d384a215a40e9459ba0b6282a19bc9a5135e160c4e541d3a70a09440e9856d1b960b9c168d0110efa1b2a0e9c2510d32166c822821103a600341688ce5066e4c0c40f4699873e08cc4b2459ba08a150219bc06f0a363ee418fc59b10bd0b462b2895b00de1a642cb8fb6839b0bfc0e642518686094419b8319063e1b7c371805105a10cde128834304824c1c1c54251a7b625fc1a18251208a0cdc108834310860b224bbc59712ed208e29d8e0a866f208c2f0833692ff25fc9c2492b9256446406e8d448c0f260430386091ec1260677186051ddd25fe119821105ce0d0c82289650a7e0b224becd491d7609ec78d465f9e2e197a209cee308263b9a003c0070cb125de34c8f6c856f0adc135497592da3f7400385e7200d25b632c865b0132130a4afcf9d1f2e10746634823a7b6208a421d0450a7d0cde19b88429047208c381853f021a0d0c7b7495b9f3a33947058419276e3eca4a3c033004604ea3e4c0c301a6071a143c28724d91a6634c87c9124e2d2a322c03d007600122cdcc67128d103e2cd840e8a273ebc7d086451e510c6e7818087026e0c7a0d7c513035d074e2b684ee808b074c02293f2835f32e47b584131ebd058e0d78162839b073418d48238686208c822853f0462218a421d38d10861c0408b42318e0208c24a5c9cb0366305a4a3cfb516cd24864d281b3177d247612a89ea921312f45bf4163977a30542c18162835f2edc0d78162839f0c6418d805d039d23f67b08eef0c123dda478c1ef1b81218e0fe886291af0ecc2f886d30a2113162628c1090bf24245b145e38dfe08b48e5868b0bc5216e42d885f21b117fe1d484728a470f342ff86e10a4501b61d6806c903b025c049881d052522ce36f87ba9153400c023487b92b604ea10ec91d043a265243cc4c51139218e28d8f7090c30fac79445859b0e3cec575416580560592158c2b10b091ad607786b48a571bcc29548538bba25b2193c3270cb1210e17c885290770a8447e481781a6499a3dfc0eb115100460c680108f5349c454b473981221ce2167d271152501ce37a8072852f0a5c14a82cf04e51e8604587a88e1715047b7469582ae3882347c53d1edd18e6086870a844f083416d825083db089c0f646318cca334a1dfcc270c5230ba146c28d1c9507b613281ec84b7084c12d401980321efc1df450b8ae2453a11ec3cd1731080637086e30db608f40914021804208049b941658066007c5498a1d04c6059406c4309861205941b041678a1616540b3856088c3137c27083cb0cfe438486f85dd08c1187664988b28497092c147459b8f42316c661841719a1144e9928cb3082a3d6a282c0f71ea10bde2218255013e34e2117c12b12e906f609e800483771a3c043410d804a06ec08686ff037a08bc2ed91bf268a0f5454486e7173a24a2117c025037604340de822f0a0a081410985130ad20bdc37f859b0dc60b8c86781510aca279493087288b3706ec1178df30379144e2ec92dd11ad14160dd81bd045e13961e6860085ef0f3437f802520ae0a748ec857b0c024d1449292bd11a2433c11ec1a50e5108be0de8569037608bc1068504845f08bc0de81bb0a2607bc27282f70479144e0de85690a0b06ec923810d0d2a1bfc38486ef0dda2b744a38bba89cb06ec0de82f7021a009414e93410a0a47649a28b9d151200dc49486610d2209b428981ef1c8e1392289c29d173a09b437f86010aca148472387290b32205c73c41bd83760f6c0de41dd8d961e141c441bd83ba1c2437786ed0379141611586ff004a0f1614e883b078a0362213c92523461c9211ecfc30479077608681bb0dfe08b401285d90a0a08140ee847710f209dc1968427219d141692381ba85a3045c09d41c385a2070a272cfc30e921c2436686ef0c92283c12a89cc88ef17648fd8395244d100617489b8878b2c1c18ec4ed0d950bde2b6831c847b08f43168a28847b28b43188a6e821b043411e81bb05ee0f348df822311f10d2e0f7860085ef04340dd82f7078e4d2c47c42f7878a18e4316810d037646fc0ee8b2b16ba319c91b85830aca2cda0eed1bd037504360dd810d1ab60844200859a821b06ec1ed810d0c5a10040ee8de114e5077608684010c7206ec11e822312410436200823d037604341ed8a3a821b06ec1ed81bb047a100442192f514de292c3188a2d09fa29f453787490ce6043430e84e0821b1d242e7886110c628c428986d90c9214447bc804b0696077408683ab05ed10060dd830b0802356c0f784e503761414200c401078a18b423b823d0376210e38085d9045a088c8fd93490e6f0e542fc440188021cdc47c4797856e3c1239bc1bb0a0b356c10985db237e0094380822d23f60e542828a89157a047419a4401878a23e411e81bb0802088e116802524d6088a200c63908010f1611e83c488ef11dc6f08ba48d1b0c04729461d83de1392282c025248e13ee5ce8213006d088e2ec870104461872272c7091bc21412111c7011f4a088a1e2d2f50e1108f60dd823d078a444427380250af643a447c82e904ee1c04923868d045a08fc27280d8878b0f142b4823c89cb054419843c5837623e438091bd0bb208b439b83c5244d08f6272823d03764dac47c44e591f2) (q (ReplayFast.packedGroup 6 0x36904800d06720c6412b8639100e04949e685650ac60f6c76081ef0a2614341d48027016a10ec31c83db04ae0d0c2898ec103de289c39581b1098612d453c40278c720ce418c825707b600342b18565100e04941a185131d8207bc28683a9004e04dc10183a1039214f44ce872a816b02d44f385eb0aae2ea45be909b1409009e9048639004e14fc1ed83d70286201c092894708063e4428b8b8717460fac59040b59842306c23d8d22804f1594006d20906860ce418c8257075e3b041088639001a292c40381ef024a073c09a80271036171c2f98137279a251c4ba845f0ff2130c273868909b202d41908597080e18147d444c39612288a0e7c1cf12c90ebe31c800d0632095c40393cd024a0d0c7608211134615a4190859703921cac0d88d2909e629bc04f87f9075e1c820e7ca4b039e1fe426183b116f22df45b7862b2475130e3fc86730d250ebe9988ace839f2e045b4873d1861050e1d785e8826b0ea4013ca7314950036904800d068618e418c833904ae009c09a8807024a3b040f78137041e080c4b682f90742073c4a98a4e826f27cc286881b1b82114a006c3390286201c76081ef026a0ce418c8027068618e4006825704060be44a381cf065635a4993881f134d00360068a191036390c4f941358c720ce418c825705f2201c09b81350686299c26186f90df61ba49e681250ad20c842cb81c909e60a9c39581b11a5229bc3908367013e2a6a43dc72b03623a7237cc32d0dce08944da469396d22cbc9058b3c8bd72f3c5d18e7516f1144e5e490471735114e2298b7e8a1b17d436985c70a2a2e8a23dca0118410c66403831908f60be437f856506720f6c43d801f0a2511ee23d86ff06320be434984b9128e143437383db0bd51a4e23d833905f204d4289c6ff065e43b4394447b86720be452e86ff04ae0d0c23d81c9063218e470682110d2608dc8c089a318fa476439489e50d22404a23dc56907b60c6419c82f90dfe1a4c1128807128e217a1d3c3eb0a250c6617c833923020e9c18c802713e20d0c31c8a6b0dfe1be42b1889112950e9e2b28319867238fc9578125114212e44a3847b004e460419c8e3f068618e45168a6b12fe0e9c6e081ef063122869578125067218e41a18135026e296c8c088331112228448181b1209525fe4bf89c890b3272442c89c4950327ac04f8b6a94fb1ac43234a798b5a2dcc5df8e75172529ce2fa8ef10b8e30aa37cc9c9131627144cb86f9137d29be4f78a6d93ea2bbc4fe42a7854e25c242bc6db10ad29ae5358afe92ff06c44bf42a79292262c15389b6942b3f3c393472b942a27520b9c17303461caa535caf115ea2b3c37c8ad6942b2b3c52291d082df05bc0d187288fef349c69f8c491a6a1fdc68848198e0208b440c485f8bd6459221ac85f06b50e8612083a1086a285488b43a18a7a1a241d09080949f444429e8947222d28569ce8a1492db458c1ef8b03142921c64b68097098621c401b447b8d0a11ec15786c70db64ce442b49f1a15e293a23dc2af08f627c2533c0c71916054c9934a5d8dfe08a41964a5b8dfe130c373832d044a24a2528c685055e1b6c42b86570d0a31bc3619339006a11ea527d1690b2a164c5838c6e949730845bb8c1b1852494c5f54a47a6422662339cb610ce62d6a522c9c112e128fe93c8ba894772d845888443167928c604f828092eb272c5058b01036225d2516c9bf17364d5c5f54a2b938e272433289ca87434af49ce8925096200d41d089a721dd28a678182410639280655782551401289e4e3898b137e32044cb4a2396de411c5b5491d9752247454e4a11942229b451548ab8c4e22aa50ec0c3018a1aaa50cc5f713e528562f389a694232ebc8268baa941f19843624a0d975a19945d849db94f21452147d403051d0ebe4ed83af173527de341908093e72abc6128af118523df460d49f18db6269a4f3cbdd170239d45d842b78cba0adc32b43af875e0ecc5bb49db87620ecc5b549cd909e095444441d39f76074a487c24108710efe1df890e938306cc0d88aec937b189c4e449b58dc2322c49449b3936e06e44b849ab986230242bc8bce934f4c8c32b49a3938e26bc4b189bf1316447c4a449a18c4e280a4bfca0912fe27224cfcc0f0af22f524cac7f9016918b60fe8f74877f0efc31686331839264e135800693230b9c8884981971a204c5b54733940a2ea43998b7c92ff2dfc3998bac92eb2e043998bb092cb145c5c38bb1171a1c3454e434386864e324afc53d0d2b165c34a48ed865608cc1c14343a70a0d0c1c19275046623b2227c44f0cb91bae37587069297304c5c98b7318061be460448599b8226fa3cec42f049d1a561908f6c89e713cc505465f938a14865d1935717dd13ce4a591d11701114e1da8bac874f2fbc7c58ba286632eb45fb935713910c86982832110b215cc5ee431ba27a20aa168c44f233d09466ec869519c908c64af8231082e1064672423199be106c7d941d396ca2c442608b48839b0d0c12881cd06360b9407c838a839b09440e6856d1b960b9c2b482d0839b07341288521271907369c2838303a60cc41288203041e02640e68453237e401422782e509e6103c037823305aa08c4019895b1e0e25d2198c2330406083c0e98251271a25944ad8f07066242241c2433185f20cc43ce86db1916197c1d381cc92b7) (ReplayFast.packedGroup 6 0xb9c16d9045067a08cc316812505ca14f47b78eb9021a144c4a381f710f50b9686b82e5067a0e12172c62d21ae08cc16d8d6905ca0b6c8429045067a159431c8597064225f44a2462da08a0cf4316853d1ede36ac40dc10d11011d069f089488c5b435c19e862d070b47c489a83848c5b435c16d8d6905ce411431687410aca1f2619e859703d604347398cb91ee636bc0ad899a83d70cf4294856d03d51d0619e88d68c5b0b541739045067a404448d85651fba4c9c32c86390a53146c2cb83210c590b266fe8cb526a236ac29481091f05039e19e85e9067a0e14073833d03820b24380822d0e824c4c0a947ad84760e0a164c7ad067a41141644219848e054c018801f04311eb607390450f4b15a429f478f9dc6126c77542cd84f6166a164d2310591039e82280e7067a15048f38d470f1e0b2435782e71e6e0e240708fef059a019c6fe40e7a08a150419e8cb500ca1e3c16486af05ce3cdc07382cc8ecb22046f0880e859b3cdc1ba8f4f07120a7c3e490110eca0b342028f6d0f3e1e9c7ae81990f5a3ccc24d87a51eca3d647b88f190ca61ab23c7c33d045a3ba43808225109a180c1ba8f4f0e82206c9e08dc305b64ce43c78e41213e3c6204bc0cb005e101c0128097126223ac45a84c310c10e9e065802f080e009404c8097127624c447583a71169130e4e6893a88f72abc5f584c308f6058471b46e1a7fe2722284c6e11f2624a2052c22123c90166052801f00b2255a21ad315125d0f1637f822b07890c462b4822304b715ac8228311086a096c5ec89c914f647dc5d6425b910204f4284898f0156001412d894b0b9647dc04f89ee8b97172c4a4425b84b62e8a188d045237e356c1d481ef062247c46e188ec862322041888f43129521e61d487ef83de0a222e5c98b027a22040558ba08a1328cc5b5898b23ee2dba1e7ca61136e0f0c6078c17182619945df86f30e3a47dc190856517250f0e8df83cd04d1096e48e8a3e84471c04935822d065904de4bd853d04d204dc380825b24d6088c2ec82250a12228209bc43503fa24242e58cd3026e27ba134d1bf1ab6176c1e783c3040a09dc134897f0e0208b43f742698a7a09a42cb887892ff264c16a838292f70f348df843526d607f448485651329242661b8ef325ce30c2003c5db000d11de3808477237921e6440813d121111de11684768b9730b45048c33086a172c2e78c45156d077614e82e703ba365239bc5db18451c4644a8d950e6e237a258c71109611cde7f981a5267e0e22354c62f10f112c638085d924ae08b490684b10e6e0b543548477237d1cde11685d90e021fbc90693b30e6e13ea4bac5db246925b60998ba892cb094c966495f826627aa4a9c12b129125460b08a56928b25144fa494b92b2462c5264947934228224a2ca0b13a61c344f74311947a0c4454e4859845a003442c8e97273e093248cc99703662e4a484cd950642375a471c9fd036625220f5ccdd01aa034c35581eb08b200d42f3899291bf22542cc8d9491af0e0c1c290110ab522ce10c82489143165c1908fb6910f18ac8e24859860a044442c487b94f6189c538429393c20a4a0e9c1d3182624245b2485f933e30da42cc22d2449215e02e82188e1f1bfc180870e903f07041c4481b845a1c041c487412626373a181c0d301aa1ab2112c303044a0cb2040d1150101113e783824c8573439c3fe40a384ce0ae4051844f059d201e12993d68ff30bbc47b47b380ba45ec09c465d88760a5e129865c84e709cc14b47a98a8a3f6a1a8c25306a11d6604f8ce88eaf027c2218d5e8e23365437e87108e57171c3d9471383ee1a82388c33d045a1d0498990ec843b2544572821c8bcb07a445941ed8bca07b2279c30509e5113e2f3844e8df32f7c82843458de61c220f2c00d03c90b2e20682ca860f03b447141ed860e07b2175c71323e10b661a28c6f0d0a0b8416c82eb0d862c1439391690dbe25142ca835b14a11ba61338dd119d51b3e1339405004615945f380b913c6116234ed01500351a4e07187568ce71bbc37688de84e7015c139465f803e0a3a1eac3d5006d045e08b8a34886b0c0472384f90869188e0ce832a8be71bfc4f245eba62643b419542699c8e09a43d441c3a3b2225411581c3075d17a637f8622864f099c19341bf853e0ddc0df4381a80a016c15c4273851e0e0406182728aaf1b3c1ad44f38dfe13ca219c40f086601ba290ca9b08862a9a286d407075d13ce0a8833489b326bc221898a89872ddc5f58443184112e6133885712310f6e5678afb08862ba21d7c69d0d3603621d0c255279e1922146c05905190d0e2778f688673094c198c43b233d0c664f7809f16dd0a9e08184f084af2e4c1da8b72842318d446b400d92f61c4400642038ace1a5209dc9050d950036101813b0672003431c856b0ace257a0e7c3eb130504ee0068567039e1bfc403849d04060be409d89470972217a09dc339100e080c00683d30dfe0be409d8111065d083e1748998839f003431c8ec103de08441018567145a0cc40e788591c861482101c56d0019073e51686270cbd04de5e78aa518e62f5209ac2bd1cfd02d6984876a804f1814669400d8672003480480b50aca4824013800d0672402405ac2fb2666083c443835a804f18e419c800d05f638fc1a19333024a15a428e81c9054e1d642cb832110f5)))) (q (q (ReplayFast.packedGroup 6 0x10e457a837f0b8706c44e244e384a6138a230c00d14e20bc4230459f898214a639487270ae219842d583770d79137e86381ef06f2466415e9376879715a45d183cb179e47dc4e2447b825606cc0c14461861e0cd609589c48663094c198854e83c33bec14e85e5112a36543dd8a15066a06940f0938313c237a222ccf870c9110e6006893100610f2e0068a7080b3137c1e5846100b225aa21bc6f30cca482a18dc31b04610b5e006803e806b12b45e984590bf200d401188fa807f18e416b8437007d08be11788ef143d08be477822e886f1b2c11f8716807f00fc2b185690ad610dc2f68143087211ec5b88c0716d511ee2b4856b007e10dc2f6814305ae07bc440847b13be1b4c2fa447b96423bc439e8ba90d062e8a21cc4370ac615a42b58a57146628f421c8bd6886f0b5c2b585c3035210dc5348a330872474410689ce887315a444044378ad20b5c44081ef06250b5e01f85630ad215ac33084371c3a356c30093430bf6491c89e82d6886f38d42b5803f0ad20f5c0a1813d110236da16bc0550b8a20ac5888b3d10262d8201fc5c3007e444417384391ff608ec122832a807f170c01f8991118900fe2b4813d0c72444416b8437048a3fa401f42d78b86444417482e7038a067416b8095118615ac2b188bd075215a409e859f0c7206a4330839508463ffc44085cb26a208e4631852913ee491c3f1826d10aa1ccc23d85c913b626022cfc5690ad6170c8888c7b0b3e090421b8395106e264411f81c5033a4cfa2cfc90f2221161600687488ab715749cc45298ed602d446285c28a2721ec534408f811e1dc226bc3e309ae08ec12086071d7a3bb43b08f7689af32ec3028cb8896319d4225449b8d62132a15bc5450b2d054ea038380805b0cf466e833d001a10b4018802d005602640638153264e0ada227c95f139d10b61808ea707030034018433ba4120cea168c5db1f2a099c16882ce816f176c1338289064e02dc1c043fd9dee2d6a0eec33d03b90f3e9048639165d0f0e38290dd0dda2d721dfcd471ce205dc720439f821231821c5c64500f50e1636d86e321a64c9a1a8c06b01221254853434391c629b2199d1e1239e1b0a188c6d506a2167a182c66311550b960fb8e3a84d3488413f425b929209544b1422988d63f841fd40e181c223ca111c48d08ca43ea10ec40b0c2108460779061223a09d4231934684071f343524015a1061f04293849b002a1212020c04100f63a6c0728e6283d708c44588e0a839f405498d4187880a100c0628186826f087401881cf00de04dc2f192090a8207ac0e48e710ada16144328211123104de0e786ff0062080c7f38136840746042a041cfa45a080c38a86950f561c540e74203a45a00c41118203245a38d2113c22102722a2447342239c6a073a10ec7030a82087209bc223026e3d72111d1a11e2e1c92101c541026e08842018f5c839f1a542b2803e826f15040e48e71148a24840d881cf0c2d048625386aa80730c148174031806200e409b8121101218e419e822882430cf4090820324620cf4822868f021a14f41118863262209a2101c3cd17320c4209bc33d007204840188137021a080c11384b10dd5089e21682e71452093a101c137021a0cf4822870a826f0cf401c8121026e41142b4853f027a00fa09bd0450a824b84822833d040607aa090c6ff0bd63652073c609216d00e6018833d045a039c11d82371ab600e431c82270242264466e825a824308b4822833d0a7a04dc2f4812110c504de9708136844f0cf41724039846e356c11d9045067a479c60684f9007214fc7b79329021a08664e789ef129247dc4f540e78062039c10c813d067a089c2b48311a5c218e409bd045067a17a409b83ce8433039c01c813c83d7074c1a140e7845a00c419e80e7044e07ac31c833d043208a64c883108433411419e853d09a64b841e1886283d700c40738639079a46fc2b48565045a411419e92e10e2214a2073d045067a00e429f8dab01ce0cf410e40e7a08a220201cc569208a0cf42a0856509a60e12018c333027a086419e803912b60ccc0f585e901ce41141ba8cdd04520b9c3b2832b1b864c646d7838b267200c43f1815321da0efc06a8fdd1f1d08a6041833d19ba0cac40f8153006222ca10cc1eb066600e419e85e9208a0dd41958dc3043208a43b2838b9b2636846b791091b3108a619e895b089d086619e8cdd0656207c10c4039866607ac073813d0071070631c888080730cf43d68038807f22046d540398c720cf466e898f045a08a42f490451102314c86b82e7046636bc6c483bf0e8200fc06a81c11fba00e40d28f8e807f00fc2d1840909ae156c6d4848b01d2208472a874d08c61f7405584cf000a1ac42338db1095a369a199c56903d707ac09e8332870b087434a4333867a41140f5853d1b560cf4822853d10363dba10ec10d1edd07ae19e85e901ce0874041833d03d61c0496e822d15120cb20f5c21d208a07aa0fec8f903f907ae19e856505ca0b9c11d895b0c7207ac46b42e5a0420e2a10ec33d0bd2039c822833d05ca1c04116884d073e089416d82e705aa09341358857043a1594196856d066623341fe8fdb235d0b96822833d21ae0b9c172813d043b14f46d5821d11010b9619e82e512b6435c16d83850f6609321c2c2e7208a0cf4195856511ae06743e442e5a1ae) (ReplayFast.packedGroup 6 0x3b92070c3571d9d035e64880858e0a441203ec48d1dc900463418d9280030004774400f87c238ca000c1031dce035c771806b091e0414698800100223b842358edf01f2397407d8ed901161c140818ee701b60a7c0c5800f22390046000842f01f63b6438281031dce3bb435b86cb067500060828d3102063b9c06b8ee3091e000406280c3017a32440388e5d13f23b640088105192234c4382873308c600040828d3102063b9c2338ee508d63b8434080bd018a030c06b8ee300e239744fc8ed90e0a1f6c03e84c122da3e243ce833a80fb040c77380d71dc6123c382808480e334c464881031dce123c38280db035201f407087d10fb601c47708147099205dc23184671c664ebc772414782063b9c2d190150a8a051c2338ee50aba1c5a0a3c0c102f62104385407190061d143c187430f8200ec235881102f6411c038410580021c1407880f319223974070910501e6397407a8ed90e961e9c0828de51dbd041607a8ed90206003c77340e19cba191464840d781ae000e0018d3081af03140008eed1a3a3b8438281031dce036c23580d71db203fc07d8c9101c2051c7778105273a4aec7728723104e1abc7ee41478926126a082c6150659038672e87db217a1c5430440d78002347477081031dce11ac04d80c51dda1c1415e86b701ae10a46488105002216dc7f982ab09263b94777939d0ab236ca06bd1a109a20cec30a86c880231c140818ee701b63bb43fe86b71d29000600081031dce3bac2d28e5d01f203fc127400b8e0a0ae43fa40019dd6000477180031a62035c72e80f90022002c772401181f2324401d801102063b9c24887051caa03fc76c80f91922022c03581031dce124438280db018a0304231846b028e3b8476783970536116c32180e1215a43cc87591d3032637b44458e3281c309e414d806b04ba39640e88ea316061ccc0708193032e38cc08c8dec81af022c03581031dce124438280db031a035c18390a700fa324407d800f1db1035e06b8c9101f61a4c76c414788c611ac4a083971dc1035e0c680110cc2040c77384910e0a036c062807d0fb61f84264846308ce11ac7728ee1072e476c4a0854510de16242c5407d80ea06a438280c10739004603581031dce124438280db1dde01f476c80ff01f6397464880111dca0e4c23384c9028e1f6c3ec80d70f9e12c2008ceef00fa3b6407d8c9101fe3974035870502063b9c0608011045237dc3ed839da17a185a114c07d1db203fc72e818d01f632440818ee709221c1406d80c50cda19c41148ee101ae1f6c3f084c90b16118c2a291da81af1c1406090a3217a0fdc40186111bd9004672e808b02063b9c38280c100221d0c316407d811601ac0818ee709221c1406d82a10d6a1f5c3f58519032e1baa007c6b71dd9000e07a80f1049d00060818ee71dd6124400080031dca0e740078d3101e203d46488ed905420a6c03e8eef1d9e1f6c4a090bd08fa035a007ceeb0002000c772839d0e22324407d8ed905420a6c7778ecf1282194c007471182063b9c24887471db203fc72e87110c111d1e382807d0fb61cce85e87fc8e23040c77384910e0a036c06287150e9a1f74388471782ee38ca38ac0750e0a030438a88028007040c77384910e0a030400187db217a1a4c76c80f501fe03ec3168d308e2b1d1c0ac4693853e3b7a06bc0d71dc1000e38281031dce036c26484671a6203d40428ed88003040c7738eeb09221c140008d3101e203d40798ed9010a32440328e5d02063b9c248870501b61f5c001851902b2370c719400380ca1f6c3eb90bd0022000c03d407d8e0a040c0428ee68003040c7738eeb09221c1406d80c5011600046f68067032e1fac38a400182063b9c77584910e0a036c06280c3017a000472e80f91236324476c803b00fa1d343ee808590e63bb2005cc910076040c77384910e0a4fa2000c08b02063b9c77584910e0a030c38b87cd00220194000800b192203ec76c80851dca119c349844b04ea09f413c86431d46352c767408580ca324404290048e2f1c140818ee701b6031438ac7d70e2313242358ee1188e3ba2382c7051dd11c2e6c986831dc91c160818ee7018a1c147768417188e3b82382c1031dce3b8c2088eec8ddb19d487546eb9c661b4e6e18dec8d2b3244771868f882a3bb220dc41b1dd91a0e0bb8e330226224a081c0fd0206093a33ac18b1dbd19160ac815b21e2364a316cc911cba185e40181590c23056c3a38d928c1305ec6c946058bc23e8a286c85309f6255a091c8c5093e02546b0812289732a945c38a651499118600d8b3088731aac28686a6879710e457a846115660cd45d183cb181206e400684b914e104d60dc837f026a232a25cd2050e610cd62b684b9186210e419a827515ea1184559892d16f215a460481b90c0a306c81c836906d647c418088a302ba0d646158cdb04a6027465f92c911061c6c2d54605866a083421c8af50ad230240dc8b79097213945ad84bd135616aa2f1d33b049512e62b484b90bc630b225ccc090aca2fbc19a8461156615b45bc84b91856110c5c845e38bc615b45bc45e388722bd460481b90aca2fbc2608a95179d170e73d88791e890cd621c8af51406178c1628c2d057a003453883350b863eac30b85e48b87280c0068a7108722bd419a8b79013e170c0c145e98362179616f81828bc7)) (q (ReplayFast.packedGroup 6 0xf946984075828e3b8c25080091b26000c000807502aa1d0c0bd8d31014e48cc3f88c93004615748ce845b1dd6055e00a8ded11460dba0aac00911ea364a0a3c00900b905060bd8d308187047c0618e5c823f002430441038a4e1b4a062c6cb048217ea038c001018a01c402a810280e303141ca85a31dce00246c98003192200f4074807107fe03542458eed083a19f40128001099e21cc3588ed904c23bba089c0091b26067c0a040c59dce00246c98ee11dd2044c08f80c509223bac2db8141834604e60308e5c818b3bb40018ee719223a6c3a687dd0b46106487d887308c611ac76c80c51a61047e06a80010f19044e7748ee10b463b9c08985b71dd612440828c91085214fc8bf8186820b000c00084191d3603a4087874d1dca1f7404c939d21f6133c2318eed020a377a089cee10b463b9c00180011cba044c648810f1dca0264254939d01b20456158824e822700246c9817b174e34c2088d1e71a61043e74d91150445041635886971ddd01f6231847d00fa1322081c423010d03fe648800300fd0206076800301010216257814f03463b94042859881c332440018f0e8013038400440f9930e262c314898881e70e3c3e190a30f061f6c3518ea304823b6407786b7043903c607893e3137d03c631489bc81c3147477440dba286200a06bce5d00023ba42188f030b82071c0e48935171e1502062c28d0499030e2e08ee8817f479c05ec4311dd1000e0018e5d000202f40e385bd1dd102f600186231cb902ee086863e814321bc3db407188423ba202fc2b3095a3582028cfed1dd1006620b8eec8027373c6f6400f88523ba2005c49309223bbc5468eea8007000c648800f1bda05546c98051001a017c719800b001e37b40aa8d930006324402880011dd2004477087f31dce004c771838f0816003402f8e33021e0234247818900ce00640508071219102860078ded02aa364c0018c9100a2000477480111dc21fcc77380131dc60e3c006805f1c66043c0468eed00ce0904751804d0d461ee43e0872f10220fec0eb81d90dea149436c40199dda000423180a904ea01c41208f2f00323a8c76783b5076e07543c040719dda3b6412486b704220a2c563401984823cbc7518ecf009a17bc0ea801880bf044c09c400f9b8638cc007805680bb38cc02bc1751b2500462178055126e090497f400f8222000c6488051001a04e2001c0750352056c6c981590222000c719800d0272015c005c1771a610026006813c800701d40d48dc302b1000605e80010dbe002472e800b1a6203c4648800302b6364c17c8057044d000e0058d3101e2324407a8ed900063bac0048e5d031a040c77385a50e0a036c0088ecf001e09d40df8ede802301940c6849111e642f4882400f801634c40788c9100ca03d476c80031dd6002472e818d02063b9c2d2849100021b8c36f86e501b6030c1ab8e331dbe02341bb877a801700446c980091cba002c0608177001d0046004817b1cb9002606280c10186278407f8d311db200446c9800901c201060bc8e32801300243a980c1018603144f08d3101f2324401d800b02063b9c06d80bb17b602847708ee508c6476a004c0111b26030406180c513c234c407c8c9100021c1485e880302ae00246f640118016000c775839b1c66064c06080c3018a2784698808b01f2324401d80ff1db2040c77380031dd6124438286931255002e0058e33002234c40bb81791cba364c07c80ff0082017412340418002002c71980111a6205e46c9811518ed004600180010dca002c2b385650ac238cc05e80f31cba05d46c9811500ae4f34414831505f60bfc17e845704e5002e00080c1023e0c040b540098236373a001c00300123b843828103001601c402f8c9100821d0c3e68e5d00023b9c0608177002238cc772811f02da02162a286a480e3002c72e8001018203c4698817702f638cc6c9880b00a215fa004c00b1cba0024648805501e234c47748001018205dc0bd8e331b26069c28f8e9280130024774401182f60042030c1751c6500260058e5d00c237b40c4807500be019400081031dce036c68e8ee3091e01c407a8ed9010a42f44798ecf03d202fc048808d1dca38cc08f8008817f3b7c03a800b1cba3474771807101ea3b640818ee7091e017c03287bf0e86035a030c001023643b202fc00b00021b8c36f80c1017e0562005c0010dc61b7c06280c101f232440058ee100be02fc6f68ee902ae45b42db8d930a3e460429e405f80163b8405e80c5018627e476c80c113c234c407c8c9100021b7c372870502063b9c40187432182018423184671dca0e5c2ad92971c66190c0bc8d93022a017c01b87b103d23a8c72c8ece80c31c1440187450ea2000436f86e5018602f44168db504ea09e40708ea31d9e38cc0f1806103ca09ac0bc8a21078e0bec0a08d92801702f406280c313f23b6406089e11a6203e464880010dbe1b9438281031dce036c23581051c66002c416817904ea09f46c98ea3022a01743d881e5071a17b490b400b8182030c06289e11a6203e464880bd13f23b6400086e30dbe02fc6f681571b26002c13e901f1d45002e0818ee708d6002a082c0c1018603144f08d3102063b9c23580bd13f23b6407c8c9101c21fd43a78ee90f9a16dc80a814f0a8a0412070c0010dc61b7c37280c304ea09e407041058d4a) (q (ReplayFast.packedGroup 6 0x1c6278856d0a7501a600180091b26012c059807b0e860a640058ee5092e00041f184cd002a180c6f686931db204e403384a70d82048421c806e80cf181c77640618166017477080611922019c20d83ce80cf00246c9805d1dc2012c0058ee50022125c001840900f61d0c3e091ab1dc601962128ee880c300246c98ee90f5e050202ec0091b2605ec3f88d3080230044774405780fa2582027cde50f7e1e7a008c0571dd6013c771801101c63b82008ceeb0002015c0278ee300221a3c64840579dd6015c0048d930002017403084a50b6a13c4241814080c3000c0048d931dd60184648803d01ca01ec3a1908300ca37b4084818902910196775805d023e34c402d8ee7009e3b8c00180091b260184648803d01ca01ec3a1874d0fba42f40d286750126002c772849507261f041fa806b012200043f582990d26036476c84b31dde023c3368ecf00ce132a030c0010022017602b800b1dca013c7718393092a3b8403083f500ca01c402e80e501d63b6403484d680bb01c4252800b1dca013c77184950726015c770806500ba1d9c0048d9300d6024400180010cea43ac14c80751bda04240a44075834a4262038c00b1dca013c77184950726015c770806500ba1f6403083f500d6024477380ed08ca209c37686af0c0600246c9804b00163b9414c866d1dde12cc35386ab0c8601bc2f691e280cb3b8402b800b1dca00246c980030b4616d4773810f192205ec088406180ae002c772804f1dc60e4c24a87c321461f6c02e85a30b6a3b9c0768465099101763c187cf0012364c025800b1dca000402f8ee7094a13c4231805d0891017e3c187cf08ca1a9402ec3bd0a8a17b4037859680af017402b80091b260174770804b0812002c772804f1dc60e4c24a80030b4616d429b8ee701da119426487db21461ef477683fb077a180c2f6856b01f10176204800b1dca013c7718393092a01ac0048d9300060004215842f1dce324477680ed007a01ec07087430f82420c1fa86071dbe062c4528ecf0036068c0d28e331bda042c0a4405780163b940278ee3092a01ac04880091b26000c0008ee100ae12942188c911dda039487e80250e8619d43f5829901b2068c0304057809e3b840058ee51dce11940768ee31dda015c71981a300ba08743ed87d921461f3c1fd86a50c0e1514959405d804a000435b86b11db21f9477740578012015a027c00b1dca00246c980030002347477080131dce013c2148c91021e3a6c2d187430f9a0214030404f8002004c027856900e1013e8d0917f0a81004e25785b5084a13c427b856702b1002e0048d93001639740a0847f001639740a38ee10012364c001800100263b9c076804f01aa122c25484ab095a3b8c7758eef081606342d2817507ca029c7198c91003e3a6c266808102da1d0c6fb85450fbe19ac2c5404f809e002c72e80990012364c000811302ea38cc2ae855b0b4211740198023074a0ebc0b98d5d0151013e0058e5d00263b9c0a38ee10012364c00180011dd612442d2817507ca029c0558e331922008c20c8e9b08b61d0c02781571dc5013e77381471dc204140d0832a8083040c02e4013801639747748c8d00e9002e0048d93028e3b840258ee900020104698800b094211e42e087d30ca213d4771840908623bb400980d300be3bbc02787a280bf11e4250809904be3e6c22d404f9922000c9f840139dd2002c25080411a6211e432884090fa63b8c0a38ee1013200246c980030002077c0808d611dd61e3c7198ded0a4e042c0aa84848017051c770809900060004773804f192203a4009805f1dc612a49ce8eed010e37b400580d9030a3e12005c00100060264773804f00be3b8c254939d010e37b40a38ee119223a6c85e80d31dce3244074806500023b7c0ca824f0016281c4528ece810f04546b0405f8006051c770804f19223a6c3a687dd0e861f0485e80e900ca010469883fb00be37b46e78119033a007c719808d010e064476f4087891e051c77080990002429c14c80d9095a3bbc047866d05423b3c10e8ed900cf118c797405f891e3ba40098003028e3b840278c911d361d0c84190bd01d2019400084851dd616dc0a781df1c660a64046818f214d004e0048d93020e0424009404f808234c40a38ee11dd200040278087081210a47718eed071e123c03380f302b60fd430380951dbe420c02f8ed90d6e0a7c800938080bf0264001800100be2a346f684851dd502561c780091b26012c3dc87d70d460ef47518627048208740778ed880cf00040208d31009e118c05340418012364c02081471dc23ba40048d93000604646f68109015e3bac03380951dc61e3c24285270ede1f2c8d580e3881a3bb204acc8d1dd1019e77481191bda02bc77581970012364c08480670116051c770804b0006000477380e3030e124477184a9200a025420484290532417c07f41878816123c0bcc4850a4e05563b787cb2355051e77480091b26000c0c38d3102aa3b8c0a38ee701c605ec0bc8e5d1c663fb4648841307161d0c08c8ded002a02bc77541198232373a0a3cee902aa12842158146830f016c000847d014d04e60048d93033a068409c416b8fb61f9c320415b8012364c084810b0dd5056615d91a082ab1084802414788ea01d43288e5c818700048c6931b26fd01d6250800100ea324421884f10186) (ReplayFast.packedGroup 6 0x136c36086390bf60e9c24f891b070900a601486c280570b9c00bc017222207342df80290d8d005e362831d248e005c0e285911c361ca200bc001148e0c0c0e240018ad6000436584ed0bb617e46ad911122723a0c20285630ad216ec2df85b1090e359c015801707d20c5c44740179ab6090c11a85db0bf240940b880b9172e31bc2f686af24123cfc3fb8cc1021a005c01f402b800244442ed85f90ad2158c36585bb0d8a501c276825f030a356c0208b97065608dc006888f0055010600086cb09da176c88885f9090e16fc2b4936910a100fe671934f18e9005e2cd8699013e34446248d55002e34d201ed3a1131500ae1648f368003176c000802b210217e42b188bc805700042ed85f90ad21672000d4071bf21a1c58393c71bf21a1c2ed85f922de356c120828d046607bc3608685057a003446e802b1fd215a409e80010eca00146d782a31b4e039c6d2402b8d0e176c2fc916f035e0304a03802b086a00fa015cd5b03de176c2fc85ed0d5e1e943818533111e08bc0028daf18ea0a8a014c5bd0b6600fa011c9d314160d9c4ea401b960206e460b40198de615e427e8e01208e496c38e8721031603b424982ad107a14b200ac8810379004e10680b68023176c05c8207042e502422b8036801f48244ac400b94c6144a004d2091726043438386ef1705000e17088951b2a1bfc14e849d2706067c0f0829280033ba400084090012364c00a8c91007a00440078e5d00163b940488003084a10847738eed1dc203a474d810f08ca0e4490b87430e9a17bc3e687dd1d4620fc352821f0c86151476c828720463bac76f857701410006008800100523b9c00c801b1dd6004c774401980323b8400a841b1921006e0048d93002a324401e800300fe0f3c0058ee5092e006c00c8ee1072200246c98015192200f400187430e8a1f343c183bd089217b42c1806f1309006e008801b07fe008c00c8ee100163b94000846308d2029c698402980163b9400c8ee1072200246c98015192200f400180e908323a6c0878465242e1d0c3a285a30bda1f3402f806f0d4a249c775401b80323b8400a8c910022002c7728003094612bc7738eeb08323a6c08783cf0e8615cc101401980220e541ff84af1dd64eac77380151922002c77280030032370c98c8e330ac2151c776841d12f1006600893ab1dce00442578eeb1bda00246c9800300321d0c841839e8033005464880e90012364c01e800300f1005677480151dce00440078e5d0016000c2148fed23ce3b845848489003225ca00ac00f01ad00460078e5d002200240008dcf0056047408d838102450046771800f1cba00046f680110a4e3bac8ba8ee8802300540088ded00163b947718029233601043b387cf1082151400d8eeb0a8e38cc0078e5d033610240b6801f201d006e771800b1dca004402087670f9e21042a2876d0f6a003c72e8001033e014400d8ecf00963b7c8da8e3302da22b400f8033059d0146771800b1dca0e4c24a8ded0052019c1fc404b801e39740cf8001039616dc77440419bda00246c9800327da3b7a014c0091b26000c3e3900b029900566f68ee300163b940048d930006324401e80150d2a00a48cd4015809632440088ded1dc6149c7758ee90d1e003c72e85b7033e00246c9803d00163b947718393092a000c00a8ee701d201ec3a1874d0f821f343ee93a91082112c02084ca802b3b8c0078e5d00163b940018ff5002a151424188411a621f4485e8802809700246c98c91007a00446f6810900163b947718495001e39740018ee1233a05e47758ee90b6e012c7738ff50a8a21043e890bd00fd012e0078e5d033e002c772849500063a6c07487430e9a13343e687dd107e1a9441380418cc615149598eee802b003c72e85b7033e3b8c0058ee5000212947fa877709ea15147768841004a1f4454790a30c0e4ea2008c0091b2637b4084800b1dca3b8c24a800f1cba000c0008463002a3b9c0088ee108d234c404980bf233a05e477584a50b721e1427a850517d900a63e387cb20161d34058814a802337b400a8ee708c63b8c0148d31001e39740088ee900163b940078e5d000610ac2e080c30d1e036a014c0150fe23b9a00ac46300163b940078e5d08ce11946988ee100b61f12008c0511921003e08f8d31001e3b840008486801f003c00a811f1a62004477385a500163b9424b80091b26000c1c88465021e324400c800d009603b426487db0f7a0eec0998ba71449003e00880151dce16940058ee5000600a477180411dc2043c0078c90805310240148ee10083015c774402980163b941c98011002a3b9c2d280ed092e119426487db0082428c01440578812005408f8d3100223b9c2d280ed000210bc07087db00ad0056008818d00163b940048d9300060174770804b002a3ba40308409086210946488ee301ca01ec85e835080c300246c981411dd201740328ee300c21ebc8ce4061802a00440c6800b1dca01841a890a30082466a032c0012322008c8c340619dd2037c0728d310f5e324200ac0151922018405e8001008206ec7714041802200240204015816600246c9805d1dc2012c0058ee50022125c0018069081201ec3a180651dc6133400a8ded0d2604e47768ed9004a01dc303406980ba3b8420d805d1dd200246c98ee1002200040348ee3094601c42b4800d045d))))) (q (q (q (ReplayFast.packedGroup 6 0x436405f40ff88064c0c8f240f990564c0c11840f38dfe47c47238d9503461a7439340f1801a02ba074d0d900ed039e006808081cb026c2ff40e386f61c6c1bf89ff0b55038609589be81bb036c006812b0015036e07889c31376035e31983ca81a74fdc2fa40cb8af2457c06580d7068a1abc2bc86f30e321c8438e83670cca3bf45158ccd12dd032e069856d0195034e60f882501ae1abc2bc86f30e321c740698a1081af406c065856701ae4e1c2bc9045209e25a206bc0cb183e0d141e585790de6035c77e870d135d035e45d86610e3903561a9817521b1032e065904520363bf44b340d39dfa0062065c3451dfa262a063c5db0cb2001c50e85e281870a6c0ea8ebe817f482405ec9631f922572059d209102900d601a8324815f082c53d406d896e01b2054c27d1195014e7cc82531f7900fe1b38310802302640579209002200fc1d4805307a202a408690dd15aa04cc59140a989ba2c82029c3a90c72014c4ee8b11206e28ec26e80898aca2c82029c30126ce18e45b48b611ca60f2a01fc099007e17e400880890bb200043009337047e08cc029403f813200440578301007e176405485670c0202cc11f823326fa2e5c1ad40b38d961b1426a841e8153026401f80898c021764008851b063e1b6c90480af0602083404480a91eee3ce4086823307961e6c47e40a9847e08d47a5810d07960dc461e408986763cc419e80b315960b144ee403f8bf20262008d209015e00fc00086390ad62da4054833b237e00444ee8089079d0046a0385db041a004419340a98cc2495c1fe4089885a2b2c16286f30bb609a438e82530b06356c5ce919f23662cf40b48b02807f02bc904803f079e3f2439b8b110bb6356c2fc8f4103de0ea404389dc807f10b418080a906160f3c01f8637011202ce08683c281132d245b48acb0112260a01fc5430bb623746ad91bf007e38c41218235204a0f9c6fc813f06521984059810d1e92339478582511c4231547c640b39692334c5b440a98bb60f3c29c89770bf602cc109820510e219840548f6f021a334c5a440b38a7225dc2b39025237d02be90480ae81634f7c6ad40af8c722a6486c812b130502a65b48fcd1645029e0998f451cf607bc1d48600814339ec1d49157062502669048868803f007c25382e1270605946df8b0a812b23c4051408fa316003a043c2830cba40da042d0690d7211942f8408194863f249048a6080ff0c0492f833f23e101f60fb82c5050a0c4c0bd8c4a80f7367ca004011802202da03bc077021a487c5504077a4122aaa034cc3906ce2bfa032c53500d214c45f1805f036614d4032806917ee14c42b68be325a62dc2034c0690a6a003402f853100f616a42b98077149901ee29a8069001a017c298807714c101a629a800d00be14c403481b314c101a602f81b300d101e6006892300622bc2034c53500be14c4034812b21b20bac55540698a6a14c402f81a913820b6c1c340658a6a003402f853100d201e45f186ff00ca224457440798a6a14c402f806900f2003403d8a6115de293203dc5350a62017c034807700f306a49c189c080ef04ac825817d240a2a945778aaa80eb0b7c465407182561792034c2eb0a6a14c402f807520ae0cd4034849d17aa303c5f9857300e101a629a879100d101d61a189ee80e3413c60740698b9e192432382550ada1482033c0c711bd01966bb803080bf15b401d86390a6a017c4e38531134a26dc4fd89cb18de0b6415e902912e1017e29a86390a6226944db856d00ab159432189af00a23f0201dc6390a6a14c44db89c9134a15944d7857322be15b44c540358ace22a200bc5372069003e00b800e8053229c66d4017821a487c4a640018ac6482401d80290ad6000431c8017006a28ec02a91bd0bf2103c2ee833280ab00042b58639006a00342b488810752017c02a8a3309ba2daa02fc74909ba2ea202ac4430a2e2e3201ac0010ad6003400b86c30d9600d431c8569110204f433080290076017c517805516c100d66368e6b0069017e6e68dc7083a316202ac8811b15005e2b480010ad618e402a8051001a00ec0148017027a220429f8d8118ba06c45cb83db07d24e0c64940558ad600046ee8639001a00a42b48881027a14fc6e4405189b2271a020c00d145d00fe99a85fa807700a42b58a290bf618042ee80550ad20f62014c029002e139c01f8537222215a484084090ad600042f686af001a2e74461813d147204bc028800500be022c91e823f048a08e42ee85d917a618e4492804104ee0f14083806501ba00ec4a78c750e8637146e68d9118ca365a032cc5f189a0b346284051801a2014028405f9b5a36a46d78d791bee04340b54051801a220408690dd078a203a014c00100be420488884e7080212cc15980290d5a491c119823f00a2031c21a402980be420420085710b221c8c8eb802880bf15ac00092ad0b5e017c2c78591239a211c0328b07025e0182032c5b10d95018631c804080bf000402884770606187a028c0510196168202ec3010aad015e129920e80a34bbc896892e8097164414e89d8802f16f400b804b0b7219bc3658025047e3dba025c5bf007d0106012884f127623043ab8902807f0b5c361402b8a422ad200bd209002d00a60008a8f0ad618e449d88c11206453c4754017802e003401440178056005c923800109ce) (ReplayFast.packedGroup 6 0x2f6403e89ee803f13049558d5b0cc207bc029400f80aa00ec31c800f17ee0cec8f486f720862f8437b8ae7112226b2007c055093a015431c800f00de007c5f5805917e600342b68b7100be1b143308a57017a07bc0fb89f526ee4b2205ec0550d8a240c36584eb151e12d42b480bd154e00348638a56817b2f8c02a80bd1cbe2ba205ece81070d02ae5f1902915d1017e0068a57057a0b7438989f480b30034055401f8dee410c37b905123ae003400f8a1715b225a48fb8ad0803f00342c680810012017c4d4400f8002007c0078b3d15822ccc3b98978801f003c36d86f70bf237cc52983a90a222e32007d20915d2003c000889117c5007e05e805910fe007a02cc00100ce0162055ca5717722e348fb803080b31de490d800101561bfc393872915762a3c0d280590df22f8c4fa8b710062027c03281b31a4d016637f800d00b2415c05f85c52086033652b83cb17722a9c52986f526f502fe3bc80011576003490d85fb03de410c8a582e70d12044c1c44059a5261de400080d124e201642b78bdf019902f68298b3c803f1de46bb937504de2c3400f877e814f00046ca9293106a166201dc639241200ec043c087085a2a9a043d209010e0bc4084403ba412029c043803b11462a9c178830f017a2ba201dc0552412029c043803b15d20c4c05ec12b001d00ee9048bf3010e2cf401d8beb0b922ba447f81fb03e602f412992c924f219341e580bf16e2110406e8b8d0dfa2ba42b48be30b3e40e206ec08b0cd2199c95c83b50d621acc73d847306f20dfc094818b01be41d205fc6fd0ada2e345328aa7045a017205ed209010e2ba47238aa705e24d64007403b97e64d9c1e5927904a600ec7238aa680771abc17890c7061e07bc0928a6502562e3401d8522814f021c90480a70c722ba405e8bb90ad22e348fb800e817b27d4056d1eb17c5029e90480550c72240c2694087801a4824520405f8dee22448fb8bb280ab48245fd800d1362188452c403d87522be2018c00f12e200344198030801f00f44df800d001e015402f898b248602fa02fc56b00ab017c01e80550ada021a028c0510625021e1ba800d001e017c01e8139020a0dfc14f805508c626dc043899711023d14028c897119500f601e8087139200340078375000226dc028898b03921e4c4cb813d146e150c7634051829226bc04389c9000226dc02f89c708863f044d2403d810e272402f89c7029200341ba8949014e262c02880bd007a40dc23783a9096a03740008035136e04140e483ed119602b49a0888081bb252400689bf0e8241a45e286a0817f15a44cb40bd80be05240538051138e003400780bf04b602f48638d23137e07bc06dd2470795029e006800f01b626fc053815481b72524006800f2432055205ec949001a003c8a980be810f00340078087137e036c05e807d1291036e04389bf0d5e017c4e38149135e262c02890690cc228ac33183cb134a142c8e440bd817a00340ab40bd810e26fc006805f138e040418283cb01671c0411682ec810f003400780870166055c18981ef026a15ac4db40b3810e017c4e3814900a246c40a0408780be271c0a48949058a021c05f825b1ac602cc02892790c961e541e5408792920b14006800f010e262c05984e304fd02ce02f89c703de491c27083cb0166198c317929e810f252402f89c7029226bc22191b1079643e40068087001d017e006800f029a037405e805f1392045406d8d5b03de0c3417788f7129239447de40db8796262c00689c9137e036c6e0863d03de1d043678996822b05240a680dd017a017c4e48115137e18142f08fdb1ab6467c05c81ef04a63ef44a441158bc200340078149029a017c4e480dd017a17b43028fdb017225243a0808789c63ef202fc8190796037405e800d001e017c08a832280bf12740a6808712920034007898b02920dd44df873d05ca260c1da899700be15a430e83370b2e26dc04f81b9039234a2043c9491316176c6ad85f903de0ea404340dd801a003c0a590c70e82056406e89c9027e0b7463789ca82b30034007814b02920534863874109be0d9c11689cb116e189206ec6af001a003c0a4814d1316052c4df90d9135e0dd41e580dd0c7a265c2b489a5136e04143708a94829b053405f800d001e29940aa41578ada22020a6c14d02ab15b44cb414d801a003c0a689bf243225240a7c7f912250536006800f0266170a0a4c565132e158c4db8375001a003c29e814882970034058800e8293072409e8ec6828f19849ca4141a6ce0f2a09fc367001a137c007413992e204141bd412385024a3c3254055931626fc02a8123132d01564db89c700aa2692091ce7513490486519809f139d047e102820d04e20c5c8db812503de088422f863906261d245198a5714260bdc4e7411d96222cf45b086dd1691046e97c898d1475046605b811583de1fe4186403594aa00d2063c26705a2031a045c639011502460d8800e811b47c42a98d9481174824048889f011a022c0bf81b1106102468228115011a02442b18569120232c44694115822a0464822890101223f044744119a08a245208ad045022a003443541159b72159446941139102172c09e8d8f04863172074c0e9010100460088a2e82232b3c0dc8b72821f25445094109a6b226ba03fc07f0e4d04164e089b28207254c4e74101801e)) (q (ReplayFast.packedGroup 6 0x1cf45b840ad8c722fac0308aa7015a228c4fa40ad813218e447f800d14ae07dc24e805510320f2c19092c5029501860068a4127be026431c806117d6216c02a800f20ae0f2c39e8b710ada21d45c640618692003404c9247079602b402a849d17e6173c066884700c102b680d8bb881330264904863917ed026605680d70132021c00784c512d10266043809901ae02b454180cb15b1035e04c80ad01ae06e49048e03154e0d1454f40ad813226a40068081025603a2014c35906ba0bbc0ae80290619026604386390132050457440998c720c0404c812517c502660a18639013204340568055010e0c040dc814911ee40e41b5836906b60d640ae8253028223fc5f986650c9205f405586cd0baa175c0988127058e15f408a412586b62e5c37d8124829348244fa4143801a18e452b81418df60c041ad8b97024b0d0419740ad810e48240568ae8821b021c5738be1037202640b185a8813318e404c920917ed026631c809924122f8a04cc63901321c6406bcbf5001d0266043920915d1021e8228639010d001608b8004811718e45c340318c7200c2044c10d1219021631380d680df1f2c080405386ce137a020c5c90109004690486390082014c044833b153200444ee88a31c8e2d84129806f24f20f2a037c08906762a64045806f002227748f886ff1c8e228c5b0809904ca094c18088b51cc21424590813308b1026633086630e5a0f2c2ec807a81172a64045809916d200444ee830101120cec451835912ca2d82045c30b011500461858089024a2b2c19d827523d601f45a4801100ff365411586ff00fd04960e68a2f02822c8409990d90249050640489dd039a28bc2168a990292054c2168a9916c215b45888565167a12ec1e74125885a2a6206dd0c703de31cc06d4089a5c202242b48b210002003451784dd0ad6050a044cacb02820c040448b3d115e2d240dc814d108e01bc5b4857511ee2d848f890390b5605741b592d51bce0dfc2218124829b053401a806e829b27745658b4901122cf40068a2f115e2da42ba8011029706e40fb90390b560c4c186836b06d204c409386d50da20bcc1bf85f50e3a01b4092414182822774423808900de2da454c8b3d0e1a0f3a0a0c00d153209d40a08a2f0293454c04c41418bda0522044c041011217b41858141029300d400840898282277404c92190111050602088470132159c5889243011104ee006813b012e18e45d48009037204f44aa81c9100104ee00687490c7248246078afb12da06e400687490c7243643989205156904be07780be823f174c2e8880d01b9047636f88f681ff171c2e78c2081f715cc77a863b208d03e6095808081ef2abc0fb8a1281b3498c39440c58a8203e2054c0a90625008612580212771029e1d484dc812f18e49048ad680cf2a3c3934035a4120004030853d093a029c01a847700ce025c339870880cf00d437f800100ce03046ca81a5018a1b2c98f885307a62a2486784810c01031699f823926e22372033c6ff0236029c24e8061000200d414e8b0701b21b2c09d8ddd0efa03dc1cc80670ade202c07d856080cf018401a829d0dfe046c583813b0732036436580fd01ee00043be849d001a029c50a86e70bba019c81281eb018a1bfc030872901f7154c1df864f07d1029e0308001006a0a7437f849d001a49c46ca8301106a476454790150ace2e74174839904da1b2c373835b01ee17740b4806789f618e46978218806b00d40339293053a1bfc24e8a150c7203ec200827709e60362033c0350c7203fa01ac40125260a7424e800d006a49c403380a681ff01840008401093a13e4949829d0dfe03ec2bd827701b205446ca90cf0b2a13842b740fb804a130c79a406784ee059c06c40618ada127490480fb25264d1422d80610dfe019c07d856d093a1b142b28df31b0a26e49048a8f26d64d146f984e5079a00349a08277028205bc100851d023e445c11b822681f7159403386cb0ada000437f81cf0e51019e37f934500ce4dac1e684e5084e4af407ac6c10e4d019e2b280670ada000437f811b054e1b0c345849d241203142a0831b01f64d92062c3cf1f920472049c28d01ea3dec30040678aca15b400086ff0236482424e934508b60ffc03380ff0c72018408e856d268a1bfc08d8001054e04bc36190e910a206bc0b78241018a22e430085df1b0a0c241ea406181261594030406780021bfc033814881ff000437f806701fe0526226890681ff1274033856d241203fa08dc69112663b2207fd3450002150423b856501fe08fc174824508be180431c8f7b079600c462e8105172e046c748414185c60c24547411d823a0f3a033c00103ba1594033413f8a12081c0f6413985de0d8209ac8811b01022e2f68010809f022c027401981160062036c08b00d904a604582ca824b022c41d4115811641d2089c08b20c5042604587e88203022c3b140f381161d7a06fc08b0fd50376045873a81a3022c39a40bf8116418205ec58f08c1017e000808d01e501660b0833106a9014e86c803b825600c2019c9ef17b200ec5e480330bb60b1433f8d5b16de07bc35040338bb60b1462583cf00a600cc02c929f261a19845b78f991bf225d4129843b17723ef414081ef02ee381c6588b8680b30f3c2ed862f26920f2a029c2c50bb646fc6ad81ef040a2c0c14b827e8077) (q (ReplayFast.packedGroup 6 0xd3497340519c7a40ec717837701d500ae017803b20ae091c01a801d001e017c6ca8039034600ac8708011234218ac7c08e4507d605840f1402b806a1b14330849d009600bc01d9069003a017c001849d0056137c11740398dfe046c00e80ab0b3100d6017920905ba00d401c803b093a0144006805f20ae091c0ef81af0482221c73a8011193a00da01cc05f0076003401c816702c603dc7a24039a2a629940cf4037801a275c0b59153039d00d624e82dd0dfe00d407a8066806b017c37f9209006a415c01c800d003a02ac1228137044a0194041803707820292033d20920ae02ac033801d0dfe415c032876b016a3b22033c0c5002100762b2801c806b003401d818f02b6454c109401d803a00be4238034803b003401780cf003900be02f86ff055e415c00e9209048e056c02580ff0742063a00ec01d0dfe0a7482b80ab1b2a165448288d100ce03f400893b707ae208a00ec6ff0eea1b2c00e8d950b2a2c1a00ec6ff1d0e00d4365877520ae007401784070ace0f7c219823b1b2a1bfc12285ea819f211c40e405f8dfe0abc02f40aba4121274055800d0ad6073c2b481d114ca017c0b540bda1b204ac01840ab815615a437f92090ac6003c0258443044e02f49458724817b48242b1800f0096110c00084e9007502ae34284630ac61bfc05580cf041e02f2111ce25048d072e0e781f713ad06a625e8010834f0c340ab41a5a3660b740d241a1834200220d2c2670096094c423803b141e4b220d0d039012d00e628380388277012c423803b0ada17242b2813a832b06140b6c111037e38040e6413b8096003c111813b039a47d488d413b801e04ec025414d83c2453c0df413b8a023f440df920521c5012e0288569009501e60d880308097012c09d81a9034205b413a814d034a069c11f81b92072334c2d5807906fd05b6028856d0b0a06540e5816d034e027c23d803082db15a4028c00d009604ec0d4814d0e9208d442d816d00a200c203ac1b900e9095e9b3824684a3160c64b903a849f18e49f2403b8c7200ea05fc639017d033631c80cc81ff18e407f40f78c7203da06dc63901b5048631c8120820718e408140338c7200ca126c6391501044631c8110821f18e408740698c7201a2015c6390055092e31c831880cb18e403241058c72041200ac6390029008e31c8022849318e4227401b8c72006a123c6390795090e31c84b8848318e453b423f8c72217a11cc63925e508de31c895e846b18e44b642338c723dfa118c63927f908be31c83da845718e412b41d38c72074a114c63908a5089e31c8a52844718e419042218c72283210fc63910c9076e31c81da843b18e430541e78c72079a10dc6391091086631c8b8a842f18e446342138c7221b2108c63910cd082e31c884a840f18e448842058c72245a101c63911c9080631c88d483db18e449e41eb8c72226a0f4c6391285079631c8bd883c718e455241e18c722efa0efc6391499077631c8a8483b318e457641d78c722bfa0e8c63916d5073e31c8a32839b18e45b741cb8c722df20e3c639159d071631c8b7e837f18e45b941bd8c7222fa0ddc639143506ce31c8a12835f18e451e41a98c722bea0d3c639181d069631c8938834318e45ea419f8c7227aa0cec6391411066e31c89fc832f18e44ea41958c7228120c9c6391415063e31c884e831b18e460941898c722c020c3c6391871061631c8b8082f718e455c41798c722f720b9c639182d05c631c8bb082db18e455a416b8c722a6a0b3c63913a5059631c8ab682c718e454e415b8c7222220acc6391109055e31c8a7e82ab18e44f741518c72273a0a6c639186d052e31c88ce827718e409d404b8c72012c57d813b92760e02046c62b0021012e09d830106b611c4025808d02760c044f48358809718e40468c330096303c8f58a04811b04ec02fc6ff1b2a20d482b830106b6017c6cf808d007205b2025c6390dfe24ec1158d9501b2052c025814d05a61b2a0a6c07f0275052e09d805da3b208ac2b183010dfe0d6c40b805d1f8e184c4f2413b8c7204ec60786390ac6003c5ea85010c72158c00783dd156904ee1ba85a3027618e45ea8ab51b2a15c42b28b95001d02a631c8a7f015202ba0a4c503001d050e18086e682831e1c06e40b98dce278c05c83a30172099c2af410981a21e6203cc36b021100ee01d807880e306c403840e19e1a004201dc03b036226fa01dc1410286038401d4143955e0034534935b137d05060068a68827f159400741358c722eb2092d271060204fc730410d9ff2025a05ec5630b2202f2075d2090c722b7a06bc563001d0336006864f026902fe0408a13270e2932056c567001d02ae3428724815319943a440a78c5e004204cc1f701a5021e25f801080c3029c5cc405587660042028d205107100ee902817c801f003c2b49209001a2904006821b241218e457e8b8c805303ac05f400fa412021c007863915d1003e007863917c5003e04c800f0c72003452b8087108e27d401480aa801f18e40068a57010e02643578beb015640e414f800f171a04cc9218050801f003431c8087015a2fac5f9903901560a7c15e8061154e295c04c800f13ea00a601d80a8801f003481c8a570b9206e447f82750052094c3248cbf001e01541b5871b23e216ac0ae8f0119b604c4441400f8e32415c007856d0796) (ReplayFast.packedGroup 6 0x2ba019c03301d503f600681ba81ef356c01d4093832e075c9c481ba806700cc0ef408983b23f04075402d8bc206340f281690876195c34f866119a6061a00bcdf900950056221804a800f0cf41c1833d000e068c2b488591b5e00941c04007800e0b54173802d0be5001e16d800d002e00c404485690ad6024c00a8007085a03da00ac2db002e00340908014800f005c01880890ad203f4003887d085a05aa07ec2db0126005c006824d0029001e21682db0112024c00b82e7173a00342b482d5057a068c99c8007009607f486c816502460c4c13d801481ef067c0a8887d02cd03d621681648113005c16d82e7057a00342b4803b048e03d4044800b010a0b942b5822881eb03d401d80f703264e240c340f780761cac94e819c81eb055c94e80ae802f005c9d18ccd068e00340d1813d1b5e03d46d193031b4a03fc0088c531b5203f43ae40f581ee03d46d493b71b49068e2b4800d241207020c7c13302ad05be0e28665030905a60c68fc103c9051e0a3846d0395051e06981cf2372054209bd28d00610236123808d007504b610b81730ae605e208dc1cf105e275a047c1df011e06ba048c091023604b4057411b817e04dc090800302ae02440bf837b02ba0d9c08d41378ad6044a055c157015e1984054866b048e02ac33d412d817e312c0a841138102044c096813701e2000c0ab80ad1ff215b40d74137810202fc8f58150825b020405f81510aaa073a089c15d0226046e8f881b2822702040dc80bf02a2044c701815682270d2404081b90006033c05781cf06fa0b14518834d0aa902fe01c80a59b2a00e400180af0226073c02d81b3014a06ec2b8805f0102035c0b0903b03bd029608980bf039e00e46ca80d70102000c52480ae81371a6c052809b13a102fe01c8113039e016c0d9821302c202fc2b481af250a070c3a441138ad602b405fc05b017d043e20483f28177102405d40118822004207fc415002103de20b801081eb103400840c787d6004205ac6350021003e2b0800e8157114400740a588aa003a04dc593001d02562a8800e810705a4007405d91460172036c00313c901961dc806c80b7016c2b3800f00ca06bc02d856b010203ec0ef40658ada016e01c8003015e073c02d80810f1623640dd405f837221da02dc05b0076073c032804b0072000c0578563001e017c1238663069d019e2b481ae80bf073c032804b0ac6003c221805b007613a401c80650096073c2b1800f2392142c0ef405b84ae073c01c8003015e01940258067035e08340418081098249e4129828f052a016c04d805e810700e400180af00ca012c039c6630ac60f2400740678072000c0578065009615a404086a9047a0042032c03900ce019433082090026073c1238003015e00ec00584c7056a046c11840678072000c0578209048e0b4405188f10075019601c8003015e0824123811d04ce236c6ae865b00761b8c2f3835f012a156c3924039807202bc032866100ce4db4041406782ae00e405792e1037606cc033808100e60d9c07a872080cf077c0d98039015e055c97081bb06ce30d406b406580ce012c0398039015e4b840dd806502ad01ce063815680cf00e405792e10376055c321808301ee06ca01cc15700ce012c05a8039036601cc06388c880e70d9c055406780e6051c05a81570ac6019c040407382ae01cc01d82750422091c04286f10b8e19ac3c4860f17d2416405286ba81ef0d9c38f80c78de6077a05ac0c7001e055c07b804b016a19ac123867b087635fc0ef40f782ae003c21b81de80cb019438f40c78cc202d600780ff02ad0296154819900ca044a01cc5651146012c039803b02ae17240d781df09fa1bcc36c82ef007101ce05280af26ce01ca052c0a51146020a039c0a501ee1abc06382470096084c0ef820d00e649e400882530cbe09da052c0a50ac606cc0ab8081016a4b8442e81ba816b02d405740a582ae003c0878847015e029408dc5690101043e07b81cf001e06bc27f81c1021e226207bc56b01ed03fe91f81de81ef03fc0578157010203dc025863103bd03fe07b815725c2000404181bb010221740d940f782ae03dc97080010376020407a90e481ef055c05782d1036615ac05a808081eb15e40ef40cf817e02b2065d2c904fe4b9c01d81ef018b491c12340c18982073a052c0a5036602d606581de814b0294055c809037502962ba81b9014a15b443b81ce814b06bc2ba92051de9020e025800325c2211c0ab81bb0076172472382530106003c88d81cf0ad602040dc8e1881074b8400188470076012c7238253259219840dd81570ac602040dc80e280cf334c0ef406586ce228c0d9405f967e2e6401d4051a40a3c0201cce511d5d00de0968030806b01c4018402f801a055a015c67b048d00860dc8196803b0ec40084003a41200d424e801d001e017c37f9057048e012c017803b0006008401581670e564b1c31586d70022438401b83c9252a3f42015c0ab005e00ec0018021006a0074007915303361b2c25a85a704390086006800300be1274120804b20ae091c2e787910c91000e006805f003a003c05580bf006a1b1424e805f1b2a000c01c80c10041000e02f802b1b2a15c401a86cb096a1b143308003093a012c017803b20ae091c00e800f0dfe02ac870816f0ff60044315805100ee169c0f1405180a2)))) (q (q (ReplayFast.packedGroup 6 0x3400a80810026003400181bb001600cc01d40158026003400a80330076436486381f7020500ce0018116802b0d240df819b03b2436403e809f049e00ec446805b027d004e009870f008d004e023878b00620034009801501ae00cc040819b03b203e42f44033802a035c08280030066004c02b821d25a6019a02bc01501ae004c00181c513ae03d40df4033808e0054019814900061bfc180814323b20364707875b27a500ce00a80d7067a0724082853d019900560098003010e00540f6819d038a07940eb85011b2a15c402b82c3057e152c0af8549087a00ca02bc047000600546ca857100260794280819d038a0c042a5805714610056023800300ba0052019c71901e643d41b98120802b00540238087001a004c00181bf03b2066c040820703c2027c162850105020de4350825303aa0a940fa82f52366068c0ae81ab01c9005604380130006168c019821d002a043402f82c5038e03ac0368a9521c600ec0ba909c80bf065c4eb805f02a904362d1810d03cd00560098003038a019c00a8168821b130416281c68067021c2d180130006043401984c101ea079a019c013010e168c086803304962a540bb90e2821b000c0eb821f06fd00ce0438013043a1af4330803313ae03d68f581c680670034001846f0876110c02580331bf22a5401d8713004103960da843f0a9d001637f800d0bb618340024087885a011e023815b09a501b603d801520a9011e0098003008e05940b3807703ba0b1409b405b810e46e423783a9003a10ec221803b0096467c14487971bf1011e00681b303c615a40b18043a3ee00c201ed2b1048d00a60fb80f6802700a4009816b1012000c025803d00ee05942608043048e49e4331889d04a61af404282bd007608345cc80e50521010e001804b03ba00f403b816509821bf4294903d006100f6001816501ae110c8d882470dfa4d9c01d90690cc21c9428581e2806f1bfc3928219251500a6451802902d6000c0b281e3006e24fc03b40378ad205ac00681b300521bfc0b184ff017200f44ef803a80534c4401d88a302d604fc0b18e7503c5004e9048809001e1bfc4518e4704c602cc036400f801a228c0258037001e1b947298118801f004c01d88a3024a00a406b805b008600dc0078009248602b40df400f8076016c07a80eb0096016c2e481b9021a15c4023800f02ba1cc4045410d8372016c2d5810d02660142086c1b900b609d40a5830123e201441bf837b06b20574098829f06d6094c0bf88830c9903d62bc90e51fd6025a021c029027d00de01480d7027e05cc0b88189006e0142014c14f02ba03d42b58043005206240b98171006e3c02021c56d01e900a607a830106b2094c009803b1146012c0a7815d0ad64b2433c846304ea0434014814b0012054c0d08cdb03720dac02187691fe100a607a812506020d6412980130076228c025814f02ba15ac96486790b92193422286af04ea3bd47fc85870e36081c1bc802906f5043608681d881eb0494180835904a6053c0ae80130076228c025827514be06140e392c90cee19e4006805b01ea15a409d40f5837a03d40e88af902fa0604189804d035606d48544153812e3c04004414f834a04964518301002600ec025835904a64b2405981fc823302cc12340138026018600680388027004c2878125108e0462009c0610026012c0b8868d04ad0496009804b060204947298246823305c4006805b0232061c0258301024a091c7289278824301e41bd411da3ea116207fc289007503d609981d0819f063c0b840c984a6116205bc01d242902c6778804a80cf019c0e2830b033a087c04f81db0305019e0a980f5033a454c01d400b812a073c2f680af02a202c4123800b024218f40338080816302540e780af02a20b140588137010102c606b93cb223e012a04ac3490ad6033a03fc091000e06ea02ec05d00fd024e049801f007602541198135045239ea04ac09503a2275c532814f02d5025605b8095016203fa05bd243033d02c60f981fb0c8602541238085098e18f416083ad0456052c06b82f501a21e6412e8a750dd2058a04ac69f0192082421d8571012a084c6c681628127003400f803b038e024c0ec856901ae086c5eb80968127071c006801f007602c40cb81f701260a0c40382468163075c0e3801f007602c40ee80b72486025a05bc13f270e03aa058c1c70412091c0428dc10c7a07bc3678096803f003408b801f038e06ec0ec81d71ab601ec0cb80b727be077203dcd5b03de415419c8282803f045c006807b015e073c04080b1003e0542058c00d017d01ee08b85db01621fb403b8d9523e2391c37f807a80bf15cc02f40b7823a02da08bc56901ae089408b8219044d045e00685db0dfe045c10d81c703ba004c3068ba1032d089e10e82250ad21bfc06b8227007a02dc05cc13302c502de2ed80b91d4202da01ec5db061e0c4c17781ef01720a2401e8162844f087400685db0ad21bfc08b860d044e07141198ba10339089e00685690bb61bfc08b87290c1a035c2b485db0ae216c42a4843b233e094c94c89d7033e08dc42284dc843b003410e4225801a02c410ec0910375085e10c87fe842705842a64211a42600c2060c0c10101083e7668154838708ac90a41a383b2312c0c6413d82ae020470081de82430b14042861881ff370412340c18182) (q (ReplayFast.packedGroup 6 0x4fc001400b8ada000a004c19b0af20552001c00b001200340018005012a0bac0d9400380060034003800902ae077c37980190d5e06bc040857924b61c7406080fb0155002e004800b00c10056330866b0055002e004800d0149002600188090066002c0f781f700760054004813315f9002600f80190012022c0b88c1f0189002e0058015003e006400180290012022c0b88c1f109a091a005c00b008e058a019c30b033e0924823815480534b3c018401980320cf4001401f800e000a00cc003246204d402a81e48007000c00c80f1003e000c00c81d7046643640b28125000a15ac028818c803f000c00c80f1033a00d40eb40198032007c0cb8049012e00cc26e92191e8a0ea43f7803a803f01241858019043600cc86c88a303b9006600c80491e8a00a200cc029009207bc00c801f007607dc0218154803f018c019401980920104007803300520064099891314ca39ec36b816b0752277c07f401980920104014856b001e015c185801f25a2006401b4041802a0122014c0490066010402681ef00a600140518029033d014e02681ef008201240198003024a067c03e80f6809b013402080490066228c91c819e809b010401982c51146067a020c0490616058c0208171009a0b14019800521b204c409390c705e2052c9e5808b048e1bd402982190159014e36c9189023d013681480091b2a085c06b404981fa003405f815100f2312a019c00d011e0054029804900a600cc026800d0121013602580570cca013202bca6502f50136099831300ae0d9c1b481591226137417a93c308b21b54026864707221ce406e907d21e639bc3688d7d1c121c7202cc2c7036a0dfa02bc71f0da2244a019c00d00a6012c001803300ae05bc02c81ce80af003400181250096015c01d809100ba016c03e815480bb01f40c9405b8cca48fc0564057801a014c025800300ae024402cc1330239015e006804b0cca07f4054818f0bb20282029c033009607440b880030442014c092808b0de6025c0cf82c5040200340d7871d019601f42c182530076143404191b28067000c025803302e20884029800d035e070408e405382c60034020c09710b606ba019c003009600cc332804100a6056400681b3122602e47a284dd05ea1b5c179805908b201341d580d10d7a1e6406140538092000c019804b024a014c46486f3041d014e024804b000600cc332804106d200340488003024a118c029815d00ae13f41258d7c80af015c955813300b3145418786d5123d015e10582371afa0c4c28a82f52786116404e8e6f07560422029c003024a014c11b80c92365014e162812304a646ca024c05501d5010600180330082299407e404180960d241b388c90de60034121403380960624019817b042a064c5328060806706240928193058a027c5188253060236ec1b08f4d02ad000e001800d00a601040198081037204f2019c053008200cc00184dd02e2002404581b90de615e438e85ab16ea0dfa020c053001a000c02481af00ae067c007804102c5015e024800d035e000401d803301310126006804900fd01568c5803080a700340dd809700930844019c00d006606ec04b804301d50106001805302e100ce020804900aa0ea402b80330006064c0108e0102a900ce00680570066024202ac049000200ec1da80550082003401881c100b2000401d83130ad6072a02cc1cf21c206c45794057801a02040cd92191e8a0d2c01d4049808200340cf8035035d01060068003001e02fc020817110b6058a020c003001e003405f8041008f02e482381e28083003405f90d90006003405f8053019d00f60dc8076806f07840f1817910ba03aa019c13300e9007e12780e8802b00c4968801500621bfc0049289209d00562b58005801a00cc0e7800500060034057929122bd004e9c3813e80170bc400681c1061d00160028003001a004c05781db21b100160058005002a012c00f803b007a035c22190690cc215a401b403d801a073c019c0bd0025007e009800d003e02f40e7401f809601cc12b4015801a004c0058275000a012c04081bf040e081486c90c7009207bc00f80330076491c1239279014e00548d84033803e00340408013218e06fc002804b0b9217bc019813f001221f40184033888629f4941401f801a020400990c721b201240df800b000a012c001801f2386010411593970cc2091c37e813f029a15c4396401f83de081410381bf04ea00ec92382470cc649e48d88033002b0964220877f03fe041c0a0400b800a012c009800d003e0054040819b0016036c01d4015802600f400a90d90ad200341244015807a035c025801304aa0d5400a8fcb038e242c0bb8c4a807b003406b804b039e110c009834904820054325401f800e081426940158cc2198c01e400b8102454c0cd4005802a0014005803b2796091c042813f0385002e0058003003d0056009800d000a0204178800b0006005412381e10dea14048c4801f007500ce0e980a70d71005634f87a90c350016002800d017e00140058275000615a4049400b901200160058015000e066c002803b27124f2c123400580160054003819b037e000c9e582470066026c306809f000a4d140f08407111a13bc0e980c71aa500160cd81bf013e093c00240338016001c0f0800b002a004c2808058802b003400380808017) (ReplayFast.packedGroup 5 0xda008c007003e004401d801f000e062400581c7004a001c0cb80eb03b2334c330802b096a13040eb800d037607dc4f686a08057001c0cb80fd000e076407585790b5606b40f581b719a61bcc39082ad013e11bc24c80f321ea04043ea91b9075a1d646f1870d06d900a60bc836703c5009e00f8007001e009c13a802100b200c428080290a921d5421d817b086e00ac91f403182f2216c0f14029833200ec00f85fd03e614042c0858303d205ec0b08a7506c601042a784470ca90086003801f001e009c010817b186a078a013c01f000e03ac0c4870d03b900962b4800280473c4440c81ef01610026003801f0012003c0068039017a05ec0f18003006204ac77e856901d1008606a837a8023003c0ee80bd00c10026005801f0076001c001800900220084075818903ae071c00681bb105e07dc09f86a10d6648fa010c00d006206c46258071015d0046003801f0012012401d8197004605540c9819d06d20dac0068151016601ac123808507e20fbc01240098092002c003803b00a200440cb836906d6003400389d7032e1abc035815105ea009c0f980090086275c035802108e6051c24a87a0804301ac247812e8013001c00185690012066c01080650b55009e003800302aa034c09f85691afe066c232802115290046005803b0022009c0068028804f002c0288049000e071c1b583690006009c2b48110804f00ec0038003039a071c1bf82c3001a046c094923f027d00460288049000e01ac001809f002215a4027846f091e009c0bf8191027e35fc044881106d20dfc161806e809f00ec0038051000600442b4809f00921194013817f032204fc7f8816103b2078403b836906fe0b0c91f8251025220bc0894027800e0412008c0510d5e0124035803b00a6062c8dc9037091e03b41c9804f1462094c15288a501be428c3f387d70022470c90a8223009500462478011021e02ec013915880a7012401d809f00d6001c8dc9037091e0e4c0bf81830322042c02981f903e207dc068805506fe03f202ac29f01de0d42029d1b905061a842fa8ef101de173472740518092002c00f8193030a027c01780070312000c2b481730506094c66d815d069a00340bd8139034d0126003801f000601240c48569207205ca017c01f032600bc01d404da78e10ec81b4049800e000c090804701d500be0fb802e808f30d409f404391c200c2020c36306ca007c01d800700d200962fe81f303f6016417a8114803f002c00240078006007c0038024806f496c12584728067061c0f2925b031900ae00a804a804b0cf4001813f025a0adc1c080251ee500a60e781cb01a5007e2b680048033))) (q (ReplayFast.packedGroup 4 0x4b421f8548801f007c03080190042001c00f800f0026004400c801b00120d9c014802d0de614042c1923f1f7e453c29786610876012c0a28657002a0e140b29249007a038c03b4013803e00940b98007000605e400e8193001e004c0bd401d84ea014200dc00b003e001c012801d030a05cc0d4801b0b590076011800b005e007486881cc803b00bc01380070022007c01d801d0056003c07080b10bea00fc0f14027804e023401d80b50016007c00381ef0062071400681cb001e3c42018c03b004e07bc04680b5004a007c003802f035200ac0078f11006500be01180250006011c0f0402380760094011802f006e00ac018819b03ee039a01bc02f000e0094005816c806300bc0118027011a00ec05a8025003a00ac0588819031900be0118027011a00ec05a800b003e06140c9802f030e007402680b08047009c046803b016a007c003800f005a00740188023030d00c6016801f002200a4012836701c201da016c0110016007c0c2836702d5009e00f8031007600940068019006e470c0258039242a091c40c8027005900de018801f000e003c00c800b002200ec00e81cd030a1cfc0b54031801a002c012801f003204b415b803b0236007405b91c30bee091c0258819045a13bc0e982391e1211cc02286be805700ec00e800b0352) (q (ReplayFast.packedGroup 3 0x72474c40058002211c0044001801a001c00780010016071a000c007001e03ac23180050312004400080188023003c0038197000e075c2318005031203ac008802503b10046004863100f6012a007c003027e002c0078035012100060048001000a001c0078195002200140048001025a0adc123801324a6012a009c009048e000c44688430c1a031c04f8d5680230024001936b08ed003e002800902aa275c0c985010b061bcc38e85491fa2198421d801680130064009800f001214aa007c011002601241b4836b001e00ec00c800b003e000c10181cd02aa00340ef81f705ea0264350830d077215a416186d705e6) (ReplayFast.packedGroup 0 0x241200940048003000208f400580070a82001427781d3020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35180 : (runProg 6 (evenMask 217) (s35180,get4 s35180 0) p35180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h58 h61 h64 h76 h78 h84 h91 h95 h107 h110 h116 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3966,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z891 84),Z5301,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1814,Z5840,Z1814,Z1814⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7259 u95 95),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z166 u20 20),Z4408,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5509,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u110 Z1961 110),Z6786,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2851,Z7465,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),Z4643,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5652,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2095 57),Z6894,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7619 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),(R Z4846 u76 76),(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142)⟩,⟨Z1649,Z5752,Z1649,Z1649⟩,⟨Z2412,(R Z7078 u44 44),Z2412,Z2412⟩,⟨Z3488,(R (R Z7780 u95 95) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4028 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5354 u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1846,Z5858,Z1846,Z1846⟩,⟨(R Z2663 u116 116),(R (R Z7288 u44 44) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z270,Z4464,Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z5552 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6822,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2869,Z7487,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),Z5670,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u110 Z2180 110),(R Z6936 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7660,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4871 u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5780,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2453 u107 107),(R (R Z7128 u28 28) u95 95),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3546,(R Z7821 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R Z5382 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1877,Z6719,Z1877,Z1877⟩,⟨(R Z2692 u20 20),(R (R Z7358 u28 28) u44 44),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4548,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,Z5590,Z1191,Z1191⟩,⟨Z2044,(R (R Z6852 u44 44) u95 95),Z2044,Z2044⟩,⟨Z2914,Z7540,Z2914,Z2914⟩⟩,⟨⟨(R Z491 u78 78),Z4724,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5687,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6993 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3328,Z7713,Z3328,Z3328⟩⟩,⟨⟨Z794,(R Z4893 u76 76),Z794,Z794⟩,⟨Z1740,(R Z5801 u107 107),Z1740,Z1740⟩,⟨Z2498,(R Z7154 u44 44),Z2498,Z2498⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4301,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,Z5401,Z1049,Z1049⟩,⟨Z1923,(R Z6746 u116 116),Z1923,Z1923⟩,⟨Z2825,Z7417,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R Z4610 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R Z5624 u107 107),Z1223,Z1223⟩,⟨Z2069,(R Z6876 u116 116),Z2069,Z2069⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4822 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5703,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2347 u125 125),Z7026,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,(R Z7753 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),(R Z5259 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5820,Z1764,Z1764⟩,⟨(R u121 Z2544 121),Z7182,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z5310,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨Z2623,Z7267,Z2623,Z2623⟩⟩,⟨⟨Z194,Z4416,Z194,Z194⟩,⟨Z1105,Z5522,Z1105,Z1105⟩,⟨(R Z1973 u118 118),(R Z6791 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2855,(R Z7470 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z389 1),Z4654,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5657,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6898,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z7624,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4854 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5760 u107 107),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2423,(R Z7085 u28 28),Z2423,Z2423⟩,⟨Z3498,(R (R Z7785 u95 95) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4036 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5358,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1853,Z5862,Z1853,Z1853⟩,⟨Z2668,Z7301,Z2668,Z2668⟩⟩,⟨⟨Z296,Z4492,Z296,Z296⟩,⟨(R u7 Z1146 7),Z5566,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6831,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2875,(R Z7503 u95 95),Z2875,Z2875⟩⟩,⟨⟨Z450,Z4698,Z450,Z450⟩,⟨(R u91 Z1377 91),(R Z5674 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2209,Z6943,Z2209,Z2209⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z7671 u116 116),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z758,(R Z4876 u76 76),Z758,Z758⟩,⟨Z1712,Z5784,Z1712,Z1712⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7132 u28 28),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3551,(R Z7827 u44 44),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4244,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5386 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1893,(R Z6727 u44 44),Z1893,Z1893⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7375 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z325 71),Z4571,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),Z5595,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2052,Z6860,Z2052,Z2052⟩,⟨(R (R Z2929 u116 116) u128 128),Z7552,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4782 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1447,Z5691,Z1447,Z1447⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6998 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3355,(R (R Z7728 u44 44) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4901 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1749,(R Z5805 u107 107),Z1749,Z1749⟩,⟨(R u57 Z2512 57),(R Z7159 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4306,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,Z5406,Z1067,Z1067⟩,⟨Z1931,Z6758,Z1931,Z1931⟩,⟨Z2829,(R Z7424 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z341 7),(R Z4615 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1227 84),Z5630,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2074,(R Z6881 u116 116),Z2074,Z2074⟩,⟨Z3018,(R (R Z7593 u28 28) u44 44),Z3018,Z3018⟩⟩,⟨⟨Z644,(R Z4830 u76 76),Z644,Z644⟩,⟨Z1562,Z5707,Z1562,Z1562⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7051 u116 116),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3425,(R (R Z7759 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),Z5266,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z5825,Z1770,Z1770⟩,⟨(R u121 Z2551 121),(R Z7198 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4010 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),Z5334,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1824,Z5849,Z1824,Z1824⟩,⟨Z2651,(R Z7274 u44 44),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4448,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),Z5526,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),(R Z6808 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2859,(R Z7475 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),Z4665,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5661,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z6913 u44 44),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7639 u44 44),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4863 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5770,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,(R Z7093 u116 116),Z2437,Z2437⟩,⟨Z3505,(R Z7799 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4043 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),Z5370,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1862,Z5868,Z1862,Z1862⟩,⟨Z2674,Z7314,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z304 7),Z4506,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5576,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z6842 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2884,Z7511,Z2884,Z2884⟩⟩,⟨⟨(R u14 Z457 14),Z4704,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u91 Z1391 91),(R Z5679 u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2279,(R Z6961 u28 28),Z2279,Z2279⟩,⟨Z3318,Z7675,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z770 14),(R Z4882 u76 76),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1724,Z5788,Z1724,Z1724⟩,⟨(R u110 Z2482 110),(R Z7136 u28 28),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3609,(R Z7833 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4268,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5391,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1905,Z6736,Z1905,Z1905⟩,⟨Z2758,Z7383,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,Z5609,Z1210,Z1210⟩,⟨Z2056,Z6864,Z2056,Z2056⟩,⟨(R u57 Z2941 57),Z7570,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4793 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5695,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u110 Z2323 110),Z7016,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3373,(R Z7741 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z811,Z5222,Z811,Z811⟩,⟨Z1755,(R Z5810 u107 107),Z1755,Z1755⟩,⟨(R u57 Z2521 57),(R Z7163 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,Z5410,Z1074,Z1074⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6762 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2834,(R (R Z7449 u28 28) u44 44),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z361 71),(R Z4619 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z5641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6886,Z2078,Z2078⟩,⟨(R u57 Z3029 57),(R Z7599 u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4836 u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1578 u27 27),Z5730,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2401,Z7061,Z2401,Z2401⟩,⟨Z3441,(R (R Z7765 u28 28) u44 44),Z3441,Z3441⟩⟩,⟨⟨Z871,Z5287,Z871,Z871⟩,⟨Z1782,Z5832,Z1782,Z1782⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7223 u44 44),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4020 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,Z5346,Z915,Z915⟩,⟨Z1831,Z5854,Z1831,Z1831⟩,⟨Z2658,Z7280,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4460,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5530,Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6814 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,(R Z7479 u44 44),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z424 65),Z4674,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5666,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2166,Z6925,Z2166,Z2166⟩,⟨Z3211,(R (R Z7648 u28 28) u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z725 7),(R Z4867 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5776,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u107 107),(R Z7108 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,(R Z7810 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z4200,Z35,Z35⟩,⟨(R u84 Z1001 84),Z5378,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1870 u116 116),Z5872,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2683,Z7342,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z316 7),Z4524,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5586,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2033,(R (R Z6846 u28 28) u116 116),Z2033,Z2033⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7527 u28 28) u44 44),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4713,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5683,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2289 u107 107),Z6976,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3323,(R Z7696 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z774 14),(R Z4888 u76 76),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1731,(R Z5794 u107 107),Z1731,Z1731⟩,⟨Z2489,Z7149,Z2489,Z2489⟩,⟨Z3632,(R (R Z7851 u44 44) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4284,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,Z5396,Z1041,Z1041⟩,⟨Z1919,Z6742,Z1919,Z1919⟩,⟨(R (R Z2767 u118 118) u125 125),Z7387,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4598 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,(R Z5617 u107 107),Z1217,Z1217⟩,⟨Z2062,Z6869,Z2062,Z2062⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7578 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z551,(R Z4797 u76 76),Z551,Z551⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5699,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2332,(R Z7020 u116 116),Z2332,Z2332⟩,⟨Z3382,(R Z7748 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z821 1),Z5248,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1760,(R Z5814 u107 107),Z1760,Z1760⟩,⟨(R u121 Z2535 121),(R (R Z7168 u44 44) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4392,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,Z5414,Z1079,Z1079⟩,⟨Z1954,Z6773,Z1954,Z1954⟩,⟨Z2840,(R (R Z7457 u44 44) u95 95),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z365 71),Z4632,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5647,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2082,Z6890,Z2082,Z2082⟩,⟨(R u121 Z3046 121),Z7613,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4841 u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5745,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2407,(R Z7072 u28 28),Z2407,Z2407⟩,⟨Z3447,(R Z7770 u95 95),Z3447,Z3447⟩⟩,⟨⟨Z883,Z5293,Z883,Z883⟩,⟨Z1791,Z5836,Z1791,Z1791⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7251 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3984 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),Z5305,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1815 u107 107),Z5841,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2613,(R (R Z7261 u44 44) u95 95),Z2613,Z2613⟩⟩,⟨⟨(R u84 Z183 84),Z4412,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5513,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1963,Z6787,Z1963,Z1963⟩,⟨Z2852,(R Z7466 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z370 71),Z4644,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5653,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2115 121),Z6895,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7620,Z3071,Z3071⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),(R Z4847 u76 76),(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5754 u107 107),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2413,Z7079,Z2413,Z2413⟩,⟨Z3489,(R Z7782 u95 95),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4030 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u27 27),Z5355,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1848,Z5859,Z1848,Z1848⟩,⟨(R Z2664 u116 116),Z7295,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z292,Z4476,Z292,Z292⟩,⟨(R u7 Z1141 7),(R Z5553 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6823,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2872,(R Z7491 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨(R u91 Z1370 91),Z5671,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2186 u122 122),Z6939,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3254,Z7661,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4873 u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5781,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,(R Z7129 u28 28),Z2454,Z2454⟩,⟨Z3547,(R Z7823 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R Z5383 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,Z6720,Z1879,Z1879⟩,⟨Z2719,(R Z7364 u95 95),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),(R Z4554 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z5591,Z1196,Z1196⟩,⟨Z2045,Z6856,Z2045,Z2045⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7546,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z4729,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u84 Z1431 84),Z5688,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2294 u76 76),(R Z6995 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3351,(R Z7714 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z804,(R Z4895 u76 76),Z804,Z804⟩,⟨Z1741,(R Z5802 u107 107),Z1741,Z1741⟩,⟨(R Z2505 u128 128),Z7155,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z4303,Z88,Z88⟩,⟨Z1051,Z5403,Z1051,Z1051⟩,⟨Z1924,(R Z6754 u28 28),Z1924,Z1924⟩,⟨Z2826,Z7418,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z338 7),(R Z4612 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,Z5627,Z1224,Z1224⟩,⟨Z2070,(R Z6878 u44 44),Z2070,Z2070⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,(R Z4824 u76 76),Z625,Z625⟩,⟨Z1555,Z5704,Z1555,Z1555⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7043 u28 28),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3390,(R Z7754 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),Z5262,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z7192 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4004 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z902 84),Z5312,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,Z5846,Z1819,Z1819⟩,⟨Z2632,(R Z7270 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4428,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5523 u107 107),Z1108,Z1108⟩,⟨Z1977,Z6794,Z1977,Z1977⟩,⟨Z2856,Z7471,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z392 1),Z4655,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5658,Z1288,Z1288⟩,⟨(R u121 Z2128 121),(R Z6899 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z7628 u44 44) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4857 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5764,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2425,Z7088,Z2425,Z2425⟩,⟨Z3500,(R Z7786 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4038 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),Z5359,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1855,Z5864,Z1855,Z1855⟩,⟨Z2669,(R Z7303 u44 44),Z2669,Z2669⟩⟩,⟨⟨(R Z297 u78 78),Z4494,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1148 7),Z5570,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z6835 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2876,Z7505,Z2876,Z2876⟩⟩,⟨⟨(R u14 Z452 14),Z4700,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5675 u107 107),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R Z2210 u44 44) u171 171),(R Z6949 u28 28),(R (R Z2210 u44 44) u171 171),(R (R Z2210 u44 44) u171 171)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7672,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z761 14),(R Z4877 u76 76),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1717,Z5785,Z1717,Z1717⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z7133 u28 28) u44 44),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3559,(R (R Z7828 u44 44) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4245,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5387 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1894,Z6731,Z1894,Z1894⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7377,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z326 71),Z4573,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),Z5596,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2053,(R Z6861 u116 116),Z2053,Z2053⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7553 u44 44),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z515,(R Z4787 u76 76),Z515,Z515⟩,⟨Z1458,Z5692,Z1458,Z1458⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7003 u95 95),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3357,(R Z7732 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z808 u78 78),(R Z4903 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1750,(R Z5806 u107 107),Z1750,Z1750⟩,⟨(R u57 Z2515 57),Z7160,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4307,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z5407,Z1070,Z1070⟩,⟨Z1937,Z6759,Z1937,Z1937⟩,⟨Z2830,Z7428,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z342 7),(R Z4616 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,Z5632,Z1228,Z1228⟩,⟨Z2075,(R Z6883 u116 116),Z2075,Z2075⟩,⟨(R u57 Z3019 57),(R Z7594 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4832 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1563,Z5715,Z1563,Z1563⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7053,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3427,(R (R Z7761 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),Z5275,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z5826,Z1773,Z1773⟩,⟨Z2556,Z7199,Z2556,Z2556⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4012 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),Z5338,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1825,Z5850,Z1825,Z1825⟩,⟨Z2652,(R Z7276 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4450,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5527,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z6810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2860,Z7476,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z418 65),Z4666,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5663 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6917,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7642,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4864 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,(R Z7097 u28 28),Z2441,Z2441⟩,⟨Z3506,Z7800,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4044 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z5371,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1867 u116 116),Z5869,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2677,(R Z7322 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z305 7),Z4507,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5579,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z6843 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,(R Z7518 u44 44),Z2885,Z2885⟩⟩,⟨⟨(R u14 Z459 14),Z4706,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5680,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2280,Z6965,Z2280,Z2280⟩,⟨Z3319,(R Z7676 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z771 14),(R Z4883 u76 76),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1726,(R Z5789 u107 107),Z1726,Z1726⟩,⟨(R u110 Z2484 110),(R Z7139 u95 95),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3610,(R (R Z7844 u44 44) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4272,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5393,Z1023,Z1023⟩,⟨Z1909,(R Z6738 u28 28),Z1909,Z1909⟩,⟨Z2761,(R Z7384 u44 44),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),Z4583,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,Z5612,Z1212,Z1212⟩,⟨Z2057,(R Z6865 u44 44),Z2057,Z2057⟩,⟨(R u57 Z2945 57),Z7571,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4794 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5696,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u110 Z2325 110),Z7017,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3375,(R Z7742 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z5233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5811 u107 107),Z1757,Z1757⟩,⟨(R u57 Z2522 57),(R Z7165 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,Z5411,Z1075,Z1075⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6767,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2836,(R (R Z7451 u28 28) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z362 71),Z4624,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),Z5642,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2079,Z6887,Z2079,Z2079⟩,⟨(R u57 Z3030 57),(R (R Z7601 u44 44) u95 95),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z651,(R Z4838 u76 76),Z651,Z651⟩,⟨(R Z1579 u27 27),Z5736,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2402,Z7062,Z2402,Z2402⟩,⟨Z3443,(R (R Z7766 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z873,Z5288,Z873,Z873⟩,⟨Z1787,Z5833,Z1787,Z1787⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7232,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5350,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1834,Z5855,Z1834,Z1834⟩,⟨(R Z2660 u116 116),(R Z7281 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z247,Z4461,Z247,Z247⟩,⟨(R u7 Z1132 7),Z5540,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,Z7480,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z427 65),Z4676,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5667,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u110 Z2173 110),Z6926,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3231,(R Z7649 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4868 u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5777,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2450 u107 107),Z7112,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3522,(R Z7812 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4204,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z5379,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨(R Z2688 u20 20),Z7347,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4528,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1177 u95 95),Z5587,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2038,(R Z6847 u28 28),Z2038,Z2038⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7528 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4716,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u91 Z1424 91),Z5684,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6978 u44 44),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3325,(R Z7698 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z775,(R Z4889 u76 76),Z775,Z775⟩,⟨Z1734,(R Z5797 u107 107),Z1734,Z1734⟩,⟨(R u110 Z2491 110),(R Z7150 u116 116),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z5397,Z1044,Z1044⟩,⟨Z1920,Z6743,Z1920,Z1920⟩,⟨(R (R Z2769 u118 118) u125 125),Z7405,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4600 u107 107),Z334,Z334⟩,⟨(R u84 Z1219 84),(R Z5619 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2064,(R Z6870 u44 44),Z2064,Z2064⟩,⟨(R u121 Z2955 121),Z7582,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z557,(R Z4798 u76 76),Z557,Z557⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5700,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2334,Z7022,Z2334,Z2334⟩,⟨Z3384,(R Z7749 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),Z5251,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5815 u107 107),Z1761,Z1761⟩,⟨(R u121 Z2538 121),(R Z7170 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩⟩,⟨⟨⟨Z163,Z4396,Z163,Z163⟩,⟨Z1082,Z5415,Z1082,Z1082⟩,⟨(R u110 Z1955 110),Z6780,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2848,(R Z7458 u95 95),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),Z4636,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),Z5648,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7614 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4842 u76 76),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5746,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2408,Z7075,Z2408,Z2408⟩,⟨Z3469,(R Z7776 u95 95),Z3469,Z3469⟩⟩,⟨⟨Z884,Z5294,Z884,Z884⟩,⟨Z1794,Z5837,Z1794,Z1794⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7252 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3988 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z5308,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1816 u107 107),Z5842,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2619,Z7265,Z2619,Z2619⟩⟩,⟨⟨(R u84 Z186 84),Z4413,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5519,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u110 Z1965 110),(R Z6789 u44 44),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2853,Z7468,Z2853,Z2853⟩⟩,⟨⟨Z386,Z4650,Z386,Z386⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5654 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2117 121),Z6896,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z7621 u116 116),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z705,(R Z4848 u76 76),Z705,Z705⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5756 u107 107),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2415,(R Z7080 u116 116),Z2415,Z2415⟩,⟨Z3491,(R (R Z7783 u44 44) u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4031 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5356,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1849,Z5860,Z1849,Z1849⟩,⟨Z2665,(R Z7297 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z294 u78 78),Z4484,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),(R Z5557 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z6824,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2873,Z7495,Z2873,Z2873⟩⟩,⟨⟨Z440,Z4692,Z440,Z440⟩,⟨(R u91 Z1375 91),(R Z5672 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2204,Z6940,Z2204,Z2204⟩,⟨(R (R Z3258 u125 125) u128 128),Z7667,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4874 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5782,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,(R Z7130 u28 28),Z2463,Z2463⟩,⟨Z3548,Z7824,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4236,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R Z5384 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,Z6724,Z1885,Z1885⟩,⟨Z2735,(R (R Z7368 u95 95) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),Z4568,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z5592,Z1197,Z1197⟩,⟨Z2047,Z6858,Z2047,Z2047⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7547,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z493,Z4730,Z493,Z493⟩,⟨(R u84 Z1435 84),Z5689,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2295,(R Z6996 u28 28),Z2295,Z2295⟩,⟨Z3352,(R Z7716 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4896 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1744,(R Z5803 u107 107),Z1744,Z1744⟩,⟨Z2507,(R Z7156 u116 116),Z2507,Z2507⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4304,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,Z5404,Z1054,Z1054⟩,⟨Z1925,Z6756,Z1925,Z1925⟩,⟨Z2827,(R Z7419 u44 44),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z339 7),(R Z4613 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),Z5628,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2072,(R (R Z6879 u44 44) u116 116),Z2072,Z2072⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z637,(R Z4826 u76 76),Z637,Z637⟩,⟨Z1556,Z5705,Z1556,Z1556⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7047,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3422,(R (R Z7755 u28 28) u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),Z5263,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1766,Z5823,Z1766,Z1766⟩,⟨(R u121 Z2548 121),Z7195,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4006 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),Z5328,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1821,Z5847,Z1821,Z1821⟩,⟨(R Z2634 u179 179),Z7272,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5524,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6795,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2857,(R Z7472 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z395 1),Z4656,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5659,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2131 u107 107),Z6900,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3107,(R Z7633 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z714 7),(R Z4860 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5766,Z1659,Z1659⟩,⟨Z2430,Z7089,Z2430,Z2430⟩,⟨Z3501,(R (R (R Z7792 u44 44) u95 95) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4040 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5360,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1857,Z5866,Z1857,Z1857⟩,⟨Z2671,Z7304,Z2671,Z2671⟩⟩,⟨⟨(R Z298 u78 78),Z4496,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),Z5573,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6840 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,Z7506,Z2877,Z2877⟩⟩,⟨⟨(R u14 Z453 14),Z4701,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5677 u107 107),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R (R Z2212 u44 44) u171 171),Z6953,(R (R Z2212 u44 44) u171 171),(R (R Z2212 u44 44) u171 171)⟩,⟨(R (R Z3263 u95 95) u125 125),Z7673,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4880 u76 76),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1718,Z5786,Z1718,Z1718⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z7134 u28 28),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3606,(R Z7830 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4246,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5388 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1897,Z6734,Z1897,Z1897⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7378,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),Z4576,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),Z5597,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,Z6862,Z2054,Z2054⟩,⟨(R u57 Z2939 57),(R Z7555 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4790 u76 76) u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1461,Z5693,Z1461,Z1461⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7009,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3359,(R (R Z7735 u28 28) u95 95),Z3359,Z3359⟩⟩,⟨⟨(R Z809 u76 76),(R Z5199 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1752,(R Z5808 u107 107),Z1752,Z1752⟩,⟨(R u57 Z2516 57),(R Z7161 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4308,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,Z5408,Z1072,Z1072⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6760 u44 44),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2832,(R Z7440 u44 44),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z343 7),(R Z4617 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,Z5636,Z1232,Z1232⟩,⟨Z2076,Z6884,Z2076,Z2076⟩,⟨(R u57 Z3020 57),(R (R Z7595 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4833 u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1574 u27 27),(R Z5722 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7056,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3428,(R (R Z7763 u28 28) u44 44),Z3428,Z3428⟩⟩,⟨⟨Z859,(R Z5281 u107 107),Z859,Z859⟩,⟨Z1776,Z5827,Z1776,Z1776⟩,⟨Z2560,(R Z7217 u28 28),Z2560,Z2560⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4014 u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z5340,Z908,Z908⟩,⟨Z1828,Z5851,Z1828,Z1828⟩,⟨Z2656,Z7278,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4452,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5528,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z6812,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2862,(R Z7477 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z421 65),Z4667,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z5664,Z1322,Z1322⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6920,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7645 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4865 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5773,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,Z7101,Z2443,Z2443⟩,⟨Z3517,(R Z7801 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4046 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z5374,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1868 u116 116),Z5870,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2678,Z7326,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z306 7),Z4508,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5582,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R (R Z6844 u28 28) u44 44),Z2030,Z2030⟩,⟨Z2888,(R Z7525 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z476,Z4708,Z476,Z476⟩,⟨(R (R u91 Z1393 91) u95 95),Z5681,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2282,(R Z6967 u44 44),Z2282,Z2282⟩,⟨Z3321,(R (R Z7683 u44 44) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z772 14),(R Z4884 u76 76),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1729,(R Z5790 u107 107),Z1729,Z1729⟩,⟨Z2485,Z7145,Z2485,Z2485⟩,⟨Z3611,Z7847,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4276,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z5394,Z1032,Z1032⟩,⟨Z1911,Z6740,Z1911,Z1911⟩,⟨Z2764,Z7385,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),Z4584,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),Z5613,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2059,Z6866,Z2059,Z2059⟩,⟨(R u57 Z2946 57),Z7572,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z547,(R Z4795 u76 76),Z547,Z547⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5697,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u110 Z2326 110),(R Z7018 u44 44),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3378,(R Z7743 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z817 1),Z5245,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5812 u107 107),Z1758,Z1758⟩,⟨(R u57 Z2524 57),Z7166,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3670⟩⟩,⟨⟨⟨Z141,Z4384,Z141,Z141⟩,⟨Z1076,Z5412,Z1076,Z1076⟩,⟨Z1951,Z6771,Z1951,Z1951⟩,⟨Z2838,(R Z7454 u95 95),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z363 71),Z4628,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),Z5645,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2080,Z6888,Z2080,Z2080⟩,⟨(R u57 Z3032 57),Z7606,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4839 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1606,Z5739,Z1606,Z1606⟩,⟨Z2404,(R Z7064 u44 44),Z2404,Z2404⟩,⟨Z3445,(R Z7767 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z881,Z5290,Z881,Z881⟩,⟨Z1788,Z5834,Z1788,Z1788⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7244 u44 44),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),Z5352,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,Z5856,Z1837,Z1837⟩,⟨(R Z2661 u116 116),Z7282,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u14 Z265 14),Z4462,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u7 Z1135 7),Z5549,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z6819 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,(R Z7483 u44 44),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z428 65),Z4680,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1338 u122 122),Z5668,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u110 Z2175 110),(R Z6928 u44 44),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7654 u95 95),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4869 u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z5778,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2451,Z7117,Z2451,Z2451⟩,⟨Z3524,(R (R Z7813 u44 44) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4210,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z5380,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1873,Z6715,Z1873,Z1873⟩,⟨(R Z2689 u20 20),(R Z7351 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4540,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5588,Z1182,Z1182⟩,⟨Z2041,(R Z6849 u95 95),Z2041,Z2041⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7529 u28 28) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z4721,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5685,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6981,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3326,(R Z7699 u95 95),Z3326,Z3326⟩⟩,⟨⟨Z777,(R Z4891 u76 76),Z777,Z777⟩,⟨Z1735,(R Z5799 u107 107),Z1735,Z1735⟩,⟨(R u110 Z2493 110),Z7152,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4296,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5399,Z1046,Z1046⟩,⟨Z1921,(R Z6744 u44 44),Z1921,Z1921⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7413 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4602 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),(R Z5620 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2067,Z6871,Z2067,Z2067⟩,⟨(R u121 Z2956 121),Z7587,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R (R Z4817 u76 76) u107 107),Z599,Z599⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5701,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2336,(R Z7023 u44 44),Z2336,Z2336⟩,⟨Z3385,(R (R Z7750 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z828 1),Z5256,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1762,(R Z5816 u107 107),Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z7171,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4400,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,Z5416,Z1088,Z1088⟩,⟨Z1957,(R Z6783 u28 28),Z1957,Z1957⟩,⟨Z2849,Z7461,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z367 71),Z4640,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),Z5649,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R Z6892 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),(R Z7616 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),(R Z4843 u76 76),(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5748,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2409,Z7076,Z2409,Z2409⟩,⟨Z3471,(R Z7777 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R Z885 u20 20),Z5296,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1797,Z5838,Z1797,Z1797⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7253 u28 28) u44 44),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3996 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z5309,Z897,Z897⟩,⟨(R Z1817 u107 107),Z5843,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2620,Z7266,Z2620,Z2620⟩⟩,⟨⟨(R Z189 u76 76),Z4414,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1103,Z5521,Z1103,Z1103⟩,⟨(R u110 Z1968 110),Z6790,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2854,Z7469,Z2854,Z2854⟩⟩,⟨⟨Z387,Z4652,Z387,Z387⟩,⟨(R u121 Z1279 121),Z5655,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z6897 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7622,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4853 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5759 u107 107),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2417,Z7081,Z2417,Z2417⟩,⟨Z3495,(R Z7784 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4032 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),Z5357,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1851,Z5861,Z1851,Z1851⟩,⟨Z2667,Z7300,Z2667,Z2667⟩⟩,⟨⟨(R Z295 u78 78),Z4491,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1145 7),Z5564,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6828,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2874,(R Z7502 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u14 Z446 14),Z4696,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u91 Z1376 91),(R Z5673 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2207,(R Z6942 u44 44),Z2207,Z2207⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7668,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4875 u76 76) u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1706,Z5783,Z1706,Z1706⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7131 u28 28),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3550,(R Z7825 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4240,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),(R Z5385 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,Z6725,Z1888,Z1888⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7371,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z324 71),Z4570,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1202,Z5593,Z1202,Z1202⟩,⟨Z2050,(R Z6859 u44 44),Z2050,Z2050⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7550 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z500,Z4732,Z500,Z500⟩,⟨(R u84 Z1438 84),Z5690,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,(R (R Z6997 u28 28) u44 44),Z2310,Z2310⟩,⟨Z3353,Z7717,Z3353,Z3353⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4899 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1746,(R Z5804 u107 107),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z7158,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4305,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z5405,Z1058,Z1058⟩,⟨Z1928,Z6757,Z1928,Z1928⟩,⟨Z2828,Z7420,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z340 7),(R Z4614 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1226 84),Z5629,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2073,(R Z6880 u44 44),Z2073,Z2073⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7592 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z638,(R Z4827 u76 76),Z638,Z638⟩,⟨Z1557,Z5706,Z1557,Z1557⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7049 u44 44),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3424,(R (R Z7757 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),Z5264,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,Z5824,Z1768,Z1768⟩,⟨(R u121 Z2550 121),Z7196,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4008 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R Z5331 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,Z5848,Z1822,Z1822⟩,⟨(R Z2635 u179 179),Z7273,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4440,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5525,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z6806,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2858,Z7474,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),Z4660,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5660,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,Z6911,Z2136,Z2136⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7637,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4862 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5767,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,(R Z7091 u44 44),Z2435,Z2435⟩,⟨Z3503,Z7798,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4042 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),Z5361,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1859,Z5867,Z1859,Z1859⟩,⟨Z2672,(R Z7305 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z302 7),Z4505,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5575,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z6841 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R Z7508 u44 44),Z2878,Z2878⟩⟩,⟨⟨Z456,Z4702,Z456,Z456⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5678 u107 107),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2215 u171 171),(R Z6955 u44 44),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3317,(R Z7674 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z768,(R Z4881 u76 76),Z768,Z768⟩,⟨Z1723,Z5787,Z1723,Z1723⟩,⟨(R u110 Z2481 110),(R (R Z7135 u28 28) u116 116),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3608,(R Z7832 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5389 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1903,Z6735,Z1903,Z1903⟩,⟨Z2757,(R Z7381 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z4581,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),Z5606,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2055,Z6863,Z2055,Z2055⟩,⟨(R u57 Z2940 57),(R Z7568 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4791 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1464,Z5694,Z1464,Z1464⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7014 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3372,(R (R (R Z7737 u28 28) u44 44) u95 95),Z3372,Z3372⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5206,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1754,(R Z5809 u107 107),Z1754,Z1754⟩,⟨(R u57 Z2518 57),Z7162,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,Z5409,Z1073,Z1073⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6761,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2833,(R Z7447 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z344 7),(R Z4618 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,Z5640,Z1235,Z1235⟩,⟨Z2077,Z6885,Z2077,Z2077⟩,⟨(R u57 Z3021 57),(R Z7596 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4834 u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1577,(R Z5723 u107 107),Z1577,Z1577⟩,⟨(R u110 (R Z2396 u78 78) 110),(R Z7058 u28 28),(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,⟨Z3430,(R (R (R Z7764 u28 28) u44 44) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z864,(R Z5283 u107 107),Z864,Z864⟩,⟨Z1779,Z5830,Z1779,Z1779⟩,⟨Z2576,Z7221,Z2576,Z2576⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4016 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z5344,Z909,Z909⟩,⟨Z1830,Z5852,Z1830,Z1830⟩,⟨Z2657,(R Z7279 u44 44),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4456,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5529,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z6813,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7478,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),Z4668,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5665,Z1328,Z1328⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6922 u28 28),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7646 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4866 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5775,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2448 u107 107),(R Z7105 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3519,(R Z7808 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4192,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),Z5376,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1869 u116 116),Z5871,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2680,Z7337,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z315 7),Z4510,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z5584,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2032,(R Z6845 u28 28),Z2032,Z2032⟩,⟨Z2897,(R Z7526 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z486,Z4712,Z486,Z486⟩,⟨(R u91 Z1421 91),Z5682,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2285,(R Z6972 u28 28),Z2285,Z2285⟩,⟨Z3322,(R (R Z7693 u28 28) u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z773 14),(R Z4887 u76 76),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1730,(R Z5793 u107 107),Z1730,Z1730⟩,⟨Z2487,(R Z7148 u44 44),Z2487,Z2487⟩,⟨Z3613,(R (R Z7849 u44 44) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4278 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5395,Z1038,Z1038⟩,⟨Z1914,Z6741,Z1914,Z1914⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7386 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4594 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),Z5615,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2061,(R Z6867 u116 116),Z2061,Z2061⟩,⟨(R u57 Z2947 57),Z7577,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z548,(R Z4796 u76 76),Z548,Z548⟩,⟨Z1490,Z5698,Z1490,Z1490⟩,⟨(R u110 Z2330 110),Z7019,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3380,(R (R Z7746 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z819 1),Z5247,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1759,(R Z5813 u107 107),Z1759,Z1759⟩,⟨(R u57 Z2525 57),(R Z7167 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3689⟩⟩,⟨⟨⟨Z152,(R Z4386 u107 107),Z152,Z152⟩,⟨Z1077,Z5413,Z1077,Z1077⟩,⟨(R u110 Z1952 110),Z6772,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2839,(R Z7455 u95 95),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z364 71),Z4631,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1256 u27 27),Z5646,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2081,Z6889,Z2081,Z2081⟩,⟨(R u121 Z3045 121),Z7612,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4840 u76 76) u107 107),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1614,Z5741,Z1614,Z1614⟩,⟨Z2405,Z7070,Z2405,Z2405⟩,⟨Z3446,(R (R Z7768 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z882,Z5292,Z882,Z882⟩,⟨Z1790,Z5835,Z1790,Z1790⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7249 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4026 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5353,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1845,Z5857,Z1845,Z1845⟩,⟨(R Z2662 u116 116),(R Z7285 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u14 Z267 14),Z4463,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1137 7),(R Z5551 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z6820 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,(R (R Z7484 u44 44) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z430 65),Z4684,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5669,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2177,Z6934,Z2177,Z2177⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7659 u95 95),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4870 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5779,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u107 107),(R Z7118 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3545,(R Z7815 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z5381,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1876,Z6717,Z1876,Z1876⟩,⟨(R Z2691 u20 20),(R Z7356 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z319 71),Z4545,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,(R Z5589 u107 107),Z1184,Z1184⟩,⟨Z2042,(R Z6850 u95 95),Z2042,Z2042⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7533 u95 95),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z490 u76 76),Z4722,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1427 91),Z5686,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6988 u44 44),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3327,(R (R Z7701 u44 44) u95 95),Z3327,Z3327⟩⟩,⟨⟨Z783,(R Z4892 u76 76),Z783,Z783⟩,⟨Z1736,(R Z5800 u107 107),Z1736,Z1736⟩,⟨(R u110 Z2495 110),Z7153,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4300,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,Z5400,Z1047,Z1047⟩,⟨Z1922,Z6745,Z1922,Z1922⟩,⟨(R Z2771 u125 125),Z7416,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4604 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5623 u107 107),Z1222,Z1222⟩,⟨Z2068,(R Z6874 u44 44),Z2068,Z2068⟩,⟨(R u121 Z2957 121),(R (R Z7588 u28 28) u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4820 u76 76),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5702,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2339,(R Z7025 u116 116),Z2339,Z2339⟩,⟨Z3386,(R (R Z7752 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),Z5257,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5819,Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R Z7172 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3750⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4404,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5417,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u110 Z1959 110),Z6785,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2850,Z7462,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),Z4641,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),Z5650,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z6893,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7618,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),(R Z4844 u76 76),(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5750,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2411,Z7077,Z2411,Z2411⟩,⟨Z3472,(R (R Z7778 u44 44) u95 95),Z3472,Z3472⟩⟩,⟨⟨(R Z887 u20 20),Z5299,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1813 u107 107),Z5839,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7254 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z3895 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35180 ok35180)
