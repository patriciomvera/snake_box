import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s36473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342681) (lf 57349) (lf 57349)) (node (lf 4228112407) (lf 8486340029205837201436) (lf 4228112407) (lf 4228112407)) (node (lf 4362584096) (lf 1008926169741606976) (lf 4362584096) (lf 4362584096)) (node (lf 1843297) (lf 7453340371076686266388) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 954862086377865268) (lf 1155211) (lf 1155211)) (node (lf 15369281669) (lf 918828887755554860) (lf 15369281669) (lf 15369281669)) (node (lf 13960265924) (lf 1035951066443415638) (lf 13960265924) (lf 13960265924)) (node (lf 127008828350631) (lf 8191102054232423186464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1712273) (lf 116557292929088) (lf 1712273) (lf 1712273)) (node (lf 1433771) (lf 9150539922645040398388) (lf 1433771) (lf 1433771)) (node (lf 53331750395921) (lf 134705073422430) (lf 53331750395921) (lf 53331750395921)) (node (lf 1728691) (lf 8781559999676346351658) (lf 1728691) (lf 1728691))) (node (node (lf 101165808402580) (lf 126450683002891) (lf 101165808402580) (lf 101165808402580)) (node (lf 7010591510958326464662) (lf 8855419040162426601526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 5903651734897633214476) (lf 66526426882133) (lf 66526426882133)) (lf 3260685))) (node (node (node (lf 1335429) (lf 774704900767711243) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 8486457122796149047324) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 8265096220299510841420) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490593) (lf 909828289865531414) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 95118293049477) (lf 837769590141796363) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282355879) (lf 8486484153190006341676) (lf 12282355879) (lf 12282355879)) (node (lf 14698504387) (lf 8855473103149164445786) (lf 14698504387) (lf 14698504387)) (node (lf 16040878283) (lf 7453232293481722200100) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161240211) (lf 126450682822667) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 8855464075059188760628) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 999883785980035080) (lf 16175079633) (lf 16175079633)) (node (lf 7986667575) (lf 999913478834339920) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 1026943869403299936) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115739) (lf 1008908577555349562) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 747674510937079820) (lf 1794139) (lf 1794139)) (lf 3277079))) (node (node (node (lf 2483101701) (lf 1026906483658555403) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 9150593952646429409308) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 8486529206778466173004) (lf 15369543875) (lf 15369543875)) (node (lf 1876195) (lf 6272613645666841002010) (lf 1876195) (lf 1876195))) (node (node (lf 647179) (lf 1026920779659116598) (lf 647179) (lf 647179)) (node (lf 10994520700901422022666) (lf 8264961099116549947444) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301325) (lf 134705073340424) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194287) (lf 101166210678822) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312389) (lf 1080976070084001868) (lf 10537312389) (lf 10537312389)) (node (lf 6863008549520194945170) (lf 954863182198341686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981901281160872082) (lf 999903577189629960) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105533) (lf 999903577860980798) (lf 2105533) (lf 2105533))) (node (node (lf 18143888187405) (lf 1117019159478976523) (lf 18143888187405) (lf 18143888187405)) (node (lf 846779546229620890) (lf 1035930175722405946) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 7305766414088694906892) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559))) (node (node (node (lf 188423) (lf 94567328825388) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 8412724220483030745172) (lf 56630687883331) (lf 56630687883331)) (node (lf 57181383196708) (lf 909828290133966874) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1433759) (lf 102263641784378) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 1026919677798383668) (lf 11611234469) (lf 11611234469)) (node (lf 7449862223) (lf 1103503965503078436) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 936839988938145830) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 954863182332723254) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 6272559594774731063308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195139)) (node (node (lf 103914386137229) (lf 9150395794262824747036) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 1026932871938015296) (lf 4362592303) (lf 4362592303)) (node (lf 53332690034767) (lf 7674521155976508391444) (lf 53332690034767) (lf 53332690034767)) (lf 3211591)))) (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 10805829783) (lf 981870486714056732) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1117012562409111616) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 7453178242589612261398) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 981883684142137396) (lf 1155085) (lf 1155085)) (node (lf 125906229436549) (lf 8855355984270085161004) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1080989262411497558) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 7453250305681208459296) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3422724115) (lf 5771886603) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 1035926877187522612) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078755344) (lf 738667307118723080) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007253) (lf 909831590682116158) (lf 2007253) (lf 2007253))) (node (node (lf 118759605141654) (lf 136347495612427) (lf 118759605141654) (lf 118759605141654)) (node (lf 9076653869361651826838) (lf 8855446061760190873654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248486510676) (lf 7453178237092054122508) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3211535))) (node (node (node (lf 1335431) (lf 85766202163211) (lf 1335431) (lf 1335431)) (node (lf 10625756950164884652048) (lf 1008892084881113116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 7453340372176197894166) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 6346382602072256233604) (lf 954863185621057590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486322024707295297670) (lf 9150593961442522431532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 8855464099248444571744) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973761226) (lf 909828290805055524) (lf 15973761226) (lf 15973761226))) (node (node (lf 46732801122323) (lf 131950724382784) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187603) (lf 9150666023434607001652) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966672) (lf 765703198936973320) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136356019617974) (lf 130854232637544) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 120407194820755) (lf 1035951066443415563) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088820293658) (lf 1116994970222854202) (lf 34088820293658) (lf 34088820293658)) (node (lf 51683154083866) (lf 7305676342096147333132) (lf 51683154083866) (lf 51683154083866)) (lf 3195163))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 8855473069064303984668) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 9150621000632472748108) (lf 15369609413) (lf 15369609413)) (node (lf 15504007363) (lf 7453223280784909303834) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 1035927976698888203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 9150404814656219037748) (lf 11611234467) (lf 11611234467)) (node (lf 990904631520952460) (lf 1103503964563554326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317645164718) (lf 7969849215037097885734) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14295408773) (lf 116557292945492) (lf 14295408773) (lf 14295408773)) (node (lf 3557179412) (lf 1026920777310011446) (lf 3557179412) (lf 3557179412)) (node (lf 46734814781461) (lf 936857579513495560) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753864720572) (lf 936857581124190278) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 17594132365324) (lf 6715389547731715719196) (lf 17594132365324) (lf 17594132365324)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 7453376395475658784780) (lf 14832853205) (lf 14832853205)) (lf 3326247))) (node (node (node (lf 1368199) (lf 1026915279751708683) (lf 1368199) (lf 1368199)) (node (lf 10773348927598900822020) (lf 837764092986343468) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504854511622) (lf 8486529211176512684116) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099004218327990436) (lf 7453340374375221149722) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187857) (lf 981886982677020730) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 7822338320538517733428) (lf 12684992677) (lf 12684992677)) (node (lf 14966989007) (lf 1103492970520854566) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 8781650069469870669862) (lf 811059) (lf 811059))) (node (node (lf 100615985488019) (lf 1117009264881107028) (lf 100615985488019) (lf 100615985488019)) (node (lf 279253416822489110) (lf 8486457137089800208438) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 52232775721031) (lf 7305577262904345001996) (lf 52232775721031) (lf 52232775721031)) (lf 3260675)) (node (node (lf 8117414157133615939732) (lf 819740899860201500) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341815) (lf 981901273039798336) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 7453178241490100633620) (lf 6376087639) (lf 6376087639)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3244399) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 1116978477548437532) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 1117015860944044096) (lf 6644359235) (lf 6644359235)) (node (lf 53332220182560) (lf 7453223278585886048278) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 80999653353768227677749252) (lf 1026919680415924276) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10846928735012479320070) (lf 8855392013067104190508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500754599946) (lf 1117024657037197398) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108012517094375590) (lf 7453340377673756033056) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10134659219) (lf 119856096297024) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 8486484157588052852788) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 891795194289242120) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 909834889216999492) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 1026940568519524363) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515703) (lf 9150611981338590085174) (lf 1515703) (lf 1515703)) (node (lf 15101272277) (lf 828750301761896460) (lf 15101272277) (lf 15101272277)) (lf 3326223))) (node (node (node (lf 1597579) (lf 954848892238331932) (lf 1597579) (lf 1597579)) (node (lf 15100813471) (lf 1116978477548617756) (lf 15100813471) (lf 15100813471)) (node (lf 55530505150469) (lf 1080976068271849548) (lf 55530505150469) (lf 55530505150469)) (node (lf 9445746397715736690848) (lf 891795196571336726) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 7527046286980775231620) (lf 100061329932299) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515685) (lf 9150620983040286703660) (lf 1515685) (lf 1515685)) (node (lf 43985633099788) (lf 9150666047623862812768) (lf 43985633099788) (lf 43985633099788)) (node (lf 130857051963562) (lf 7453250308979743342630) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10182981046450943836164) (lf 954875276826345483) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550840499) (lf 837769592020877366) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 855777391849848840) (lf 6107619411) (lf 6107619411)) (node (lf 8121139288) (lf 8191246185913173721150) (lf 8121139288) (lf 8121139288))) (node (node (lf 8043492070650799079562) (lf 1117015860944044043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 954865381355978810) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 8781415867995595816972) (lf 122610379350219) (lf 122610379350219)) (lf 3178785))) (node (node (node (lf 10000375941) (lf 810742500255236140) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 810742496698466348) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1026937269984608340) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 7453232287984164061210) (lf 1876069) (lf 1876069))) (node (node (lf 1433745) (lf 1116992772206690358) (lf 1433745) (lf 1433745)) (node (lf 12550758563) (lf 8264979113515059462196) (lf 12550758563) (lf 12550758563)) (node (lf 5436465223) (lf 1103503964831989786) (lf 5436465223) (lf 5436465223)) (node (lf 7584202856) (lf 7453367402570055188518) (lf 7584202856) (lf 7584202856))) (node (node (lf 117110136348821) (lf 981901273039798283) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996995733) (lf 7822338321638029361206) (lf 103915996995733) (lf 103915996995733)) (node (lf 46734747664404) (lf 1071967769371164680) (lf 46734747664404) (lf 46734747664404)) (node (lf 7919616062) (lf 999907975907491910) (lf 7919616062) (lf 7919616062))) (node (node (lf 103914386186389) (lf 810733699129049116) (lf 103914386186389) (lf 103914386186389)) (node (lf 851282596235411612) (lf 9150593969139103825978) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101305037) (lf 7969903243938975268876) (lf 15101305037) (lf 15101305037)) (lf 3260715))) (node (node (node (lf 1188959098322862084) (lf 1080958476085461003) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 99517413499043) (lf 954857684640202796) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503843527) (lf 9150621005030519259220) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 7674737332057157451802) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731785) (lf 1035930175722176523) (lf 2214731785) (lf 2214731785)) (node (lf 846771849111306380) (lf 8486421107193269551156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 134703329247300) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 101166479114282) (lf 2007267) (lf 2007267))) (node (node (lf 14563860629) (lf 119852807929867) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091763) (lf 1008906378532274230) (lf 105015777091763) (lf 105015777091763)) (node (lf 47834326425623) (lf 8191020978444014092300) (lf 47834326425623) (lf 47834326425623)) (lf 3211529)) (node (node (lf 1302559) (lf 8486322014807327686684) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 1080980466318344256) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195727) (lf 7453205263087864905748) (lf 123710025195727) (lf 123710025195727)) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 954848888681562140) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1080990361923141696) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490649) (lf 8191102048734865047574) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112709673787525) (lf 1080962875944468532) (lf 112709673787525) (lf 112709673787525)) (node (lf 88859811120685952352403462) (lf 1080958476085805100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980291) (lf 9150593986731289870426) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642343) (lf 891800694129475616) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403111059) (lf 125353386082368) (lf 10403111059) (lf 10403111059)) (node (lf 1417361) (lf 8486511179185817124916) (lf 1417361) (lf 1417361)) (node (lf 14027432081) (lf 738675003700232200) (lf 14027432081) (lf 14027432081)) (node (lf 974935) (lf 999907981276201030) (lf 974935) (lf 974935))) (node (node (lf 85232590957989897477251082) (lf 1080983764853276683) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 918836583665762362) (lf 16711622837) (lf 16711622837)) (node (lf 16711950553) (lf 828753600296828940) (lf 16711950553) (lf 16711950553)) (lf 3326229))) (node (node (node (lf 7158066364012550996100) (lf 981870486713761803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 9150566931048665137180) (lf 15100813457) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 8412724216084984234060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778806339) (lf 8191327228716233981974) (lf 6778806339) (lf 6778806339))) (node (node (lf 647185) (lf 1008906381149601846) (lf 647185) (lf 647185)) (node (lf 32438613270563) (lf 7527091336166825705524) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724082829) (lf 9150666050922397696102) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 909828290939273254) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295408787) (lf 1008918473160097803) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 8486340043499488362550) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 111063023042568) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 909831585313407038) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1286173) (lf 1117018061242564708) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 8855392020763685584954) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 936849886958714892) (lf 122610245001371) (lf 122610245001371)) (lf 3326241))) (node (node (node (lf 13221666949) (lf 918828891043889196) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 7822239236948668891180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 8265123246295321624660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 7453250302382673575962) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695883) (lf 918836583665713163) (lf 1695883) (lf 1695883)) (node (lf 3020242980) (lf 954862082686713908) (lf 3020242980) (lf 3020242980)) (node (lf 6375989323) (lf 134700912672800) (lf 6375989323) (lf 6375989323)) (node (lf 17248952559) (lf 7674755353052736733222) (lf 17248952559) (lf 17248952559))) (node (node (lf 47832447049751) (lf 1026937272333533268) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 8412634131997808754742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 5682263784414951669772) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248952545) (lf 1071975465952804952) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638229) (lf 8264952078723155656732) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356244511) (lf 8855473085556978401338) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832738461) (lf 936825695286984716) (lf 14832738461) (lf 14832738461)) (lf 3178821))) (node (node (node (lf 106507) (lf 819754091852234763) (lf 106507) (lf 106507)) (node (lf 11611185285) (lf 1035922479140831276) (lf 11611185285) (lf 11611185285)) (node (lf 14564335815) (lf 1035947767908483158) (lf 14564335815) (lf 14564335815)) (node (lf 4353927054535982596166) (lf 7453223284083444187168) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1187981) (lf 1116994970222805003) (lf 1187981) (lf 1187981)) (node (lf 7449468971) (lf 8265096207105371308084) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 16443179112) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 7453376411968333201450) (lf 2023635) (lf 2023635))) (node (node (lf 12416458901) (lf 123154631229526) (lf 12416458901) (lf 12416458901)) (node (lf 105015642841239) (lf 1116992771199778870) (lf 105015642841239) (lf 105015642841239)) (node (lf 4353854988144777674774) (lf 7010438364923710062604) (lf 4353854988144777674774) (lf 4353854988144777674774)) (lf 3326217)) (node (node (lf 6375612447) (lf 837755298369716252) (lf 6375612447) (lf 6375612447)) (node (lf 105015575691422) (lf 125351037157440) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269373598) (lf 8191102047635353419796) (lf 123160269373598) (lf 123160269373598)) (lf 3260753))))) (node (node (node (node (node (lf 90117) (lf 3162463) (lf 90117) (lf 90117)) (node (lf 6375596055) (lf 8855274910680699322396) (lf 6375596055) (lf 6375596055)) (node (lf 532512) (lf 1026940568519524416) (lf 532512) (lf 532512)) (node (lf 53332690018385) (lf 8191210134026410508308) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1269899) (lf 98965106901044) (lf 1269899) (lf 1269899)) (node (lf 99517413499013) (lf 8265060173910305767468) (lf 99517413499013) (lf 99517413499013)) (node (lf 14497136836) (lf 1080987063388209238) (lf 14497136836) (lf 14497136836)) (node (lf 135805726941383) (lf 747685506053357600) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 116553870213131) (lf 1204243) (lf 1204243)) (node (lf 1433767) (lf 981883680853770292) (lf 1433767) (lf 1433767)) (node (lf 12396644407632502292496) (lf 666609712007053320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1108019663920054450) (lf 936842187961401386) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118757994446996) (lf 131950455947350) (lf 118757994446996) (lf 118757994446996)) (node (lf 9076653869361651925158) (lf 9150566945342316298294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 6272586616372495335436) (lf 66526963769431) (lf 66526963769431)) (lf 3293453))) (node (node (node (lf 1597573) (lf 774704907143184412) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 8855392004271011168284) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 8412670172889455689804) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 972878684648833046) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112710479093893) (lf 837769595577647158) (lf 112710479093893) (lf 112710479093893)) (node (lf 15503581351) (lf 9150566939844758159404) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 9150621008329054142554) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878251) (lf 828755800930730020) (lf 16040878251) (lf 16040878251))) (node (node (lf 7748434236364146507923) (lf 126453166161984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 9150611980239078457396) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 738678302235164680) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 999917876880851032) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 1026943867054456843) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1026922976333267002) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 8781397853597086302220) (lf 52232909840411) (lf 52232909840411)) (lf 3293463))) (node (node (node (lf 4630585349) (lf 1035913683047514123) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 8486529180390187106332) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 8855464088253328293964) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 828750302701420570) (lf 15369789635) (lf 15369789635))) (node (node (lf 385055) (lf 1026920777309929483) (lf 385055) (lf 385055)) (node (lf 10994520702000933650442) (lf 8412535051706494795828) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769924) (lf 1103463281961631756) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507192058063) (lf 1071957877524906022) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147990677) (lf 1117004866834595916) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 100061330014262) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1071961172301299720) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 1071961172301643838) (lf 2007261) (lf 2007261))) (node (node (lf 17594132414484) (lf 1117019160754192486) (lf 17594132414484) (lf 17594132414484)) (node (lf 855786745484361882) (lf 1116994970223034426) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 7453340366678639755276) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943))) (node (node (node (lf 319495) (lf 981879286095626284) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 8486322023603420708908) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687948871) (lf 8486511196778003169364) (lf 56630687948871) (lf 56630687948871)) (node (lf 125909316706469) (lf 936849887898239002) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695903) (lf 102260353220619) (lf 1695903) (lf 1695903)) (node (lf 11611234445) (lf 1035926877187342388) (lf 11611234445) (lf 11611234445)) (node (lf 4058707078566841499718) (lf 1103512761596231716) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 974931) (lf 8191327237512327004198) (lf 974931) (lf 974931))) (node (node (lf 10671546515) (lf 1035944471856726100) (lf 10671546515) (lf 10671546515)) (node (lf 30239992635415) (lf 8043735279319965663286) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 828743704692031500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3219847)) (node (node (lf 121506572181645) (lf 6863008536317934354460) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 1080976068271767616) (lf 4362592287) (lf 4362592287)) (node (lf 6510338139) (lf 6272586620770541846548) (lf 6510338139) (lf 6510338139)) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (node (lf 12819112095) (lf 1008892084880932892) (lf 12819112095) (lf 12819112095)) (node (lf 5570601027) (lf 1026943867054456896) (lf 5570601027) (lf 5570601027)) (node (lf 53332622901328) (lf 7674539171474529533974) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 42334217707533) (lf 1008905281906409524) (lf 42334217707533) (lf 42334217707533)) (node (lf 8412526040113556504708) (lf 9150503889449974857772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43435877294147) (lf 1117018059967332438) (lf 43435877294147) (lf 43435877294147)) (node (lf 1108016365720846534) (lf 891813892027105312) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812127763) (lf 9328836672) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 1080962874132316212) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 855760899175186440) (lf 14027448525) (lf 14027448525)) (node (lf 2007221) (lf 972881985465417790) (lf 2007221) (lf 2007221))) (node (node (lf 118759605141652) (lf 136348770959446) (lf 118759605141652) (lf 118759605141652)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956297302) (lf 8191048000041778364428) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3244303))) (node (node (node (lf 1597575) (lf 85771235622940) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516225552) (lf 1026906483659030556) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412128323) (lf 1008918473160179788) (lf 46734412128323) (lf 46734412128323)) (node (lf 8302034753247350751392) (lf 7969849206241004863510) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7526974222789667537028) (lf 954863182198259723) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1368229) (lf 8486529189186280128556) (lf 1368229) (lf 1368229)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973761194) (lf 7453340379872779288612) (lf 15973761194) (lf 15973761194))) (node (node (lf 29139004465157) (lf 136348502523968) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959873587) (lf 837769590544482358) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 101166210138120) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7453367415764194721854) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1080987065200279648) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820228122) (lf 8412634134196832010298) (lf 34088820228122) (lf 34088820228122)) (node (lf 51683154018330) (lf 7453250294686092181516) (lf 51683154018330) (lf 51683154018330)) (lf 3244315))) (node (node (node (lf 2483200005) (lf 1116978477548142603) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 9150620974244193681436) (lf 12013838499) (lf 12013838499)) (node (lf 13758931077) (lf 9150666036628746534988) (lf 13758931077) (lf 13758931077)) (node (lf 15504007331) (lf 6272640667264605274138) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187979) (lf 1035927979182309430) (lf 1187979) (lf 1187979)) (node (lf 12550774955) (lf 837768491032854580) (lf 12550774955) (lf 12550774955)) (node (lf 990906280989720716) (lf 134702523695130) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 8191210143922015158310) (lf 1974385) (lf 1974385))) (node (node (lf 14295670933) (lf 116554004594699) (lf 14295670933) (lf 14295670933)) (node (lf 29140413874196) (lf 1035927976698970166) (lf 29140413874196) (lf 29140413874196)) (node (lf 48933972254741) (lf 999907975236206600) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449862207) (lf 8191327255104513048646) (lf 7449862207) (lf 7449862207))) (node (node (lf 88521223397525) (lf 9150359765465805717532) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058221) (lf 8412724206189379584058) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 8191246158425383026700) (lf 14832853197) (lf 14832853197)) (lf 3162411))) (node (node (node (lf 1630343) (lf 1026915282369413164) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 837764094462738476) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 8855464092651374805076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788124324) (lf 7969849208440028119066) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1140957193) (lf 1008908580172857402) (lf 1140957193) (lf 1140957193)) (node (lf 11611185293) (lf 918833285802065972) (lf 11611185293) (lf 11611185293)) (node (lf 16040730831) (lf 1103503965637296166) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 909828291207708714) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 1117009263874179083) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531458844581576742) (lf 8855392018564662329398) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 52232775720983) (lf 7453151215494289850380) (lf 52232775720983) (lf 52232775720983)) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 8043600157037493141532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341791) (lf 1008922871206674496) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 6272613642368306118676) (lf 6376087631) (lf 6376087631)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 8412634117704157593628) (lf 14966579355) (lf 14966579355)) (node (lf 3615931174303144902723) (lf 1035953265466703936) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 123710025212113) (lf 828753600967917590) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 81000833945388945089052676) (lf 1035926877187244043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144907794593103878) (lf 9150539918246993887276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 8412724223781565628506) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720617126) (lf 8191210140623480274976) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10403094675) (lf 123154362794048) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 8855419039062914973748) (lf 16040583343) (lf 16040583343)) (node (lf 16174948559) (lf 909809593067159560) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 936856486981271620) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 1026940571136852058) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 8855473083357955145782) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 7010483400919983849484) (lf 16711885013) (lf 16711885013)) (lf 3178773))) (node (node (node (lf 1335443) (lf 85770967367708) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 8265123215508996046876) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565911115702338) (lf 1117004865827684428) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 9445746396616225063072) (lf 8781541974282720559126) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 139275) (lf 100064886964278) (lf 139275) (lf 139275)) (node (lf 12349391012) (lf 9150666019036560490540) (lf 12349391012) (lf 12349391012)) (node (lf 42336164282380) (lf 8855473108646722584676) (lf 42336164282380) (lf 42336164282380)) (node (lf 1957999) (lf 855785095410728998) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 112159514869836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170915) (lf 8043618185729653817398) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 909820588183601160) (lf 5839151171) (lf 5839151171)) (node (lf 8121024600) (lf 891817186803892286) (lf 8121024600) (lf 8121024600))) (node (node (lf 8043618172539944263818) (lf 1117015862219309152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 8265096210403906191418) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 855785093665898508) (lf 121510733373595) (lf 121510733373595)) (lf 3211553))) (node (node (node (lf 11074117765) (lf 819749693805658123) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 9150395803058917769260) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1035944469373567060) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139264581) (lf 828755800259641370) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695889) (lf 1116992772475125814) (lf 1695889) (lf 1695889)) (node (lf 6862972516324592599178) (lf 8855274923874838855732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 134702523744288) (lf 6376005711) (lf 6376005711)) (node (lf 7584202832) (lf 7453376409769309945894) (lf 7584202832) (lf 7584202832))) (node (node (lf 117110136283269) (lf 981901276328181844) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 918834385313693750) (lf 99517816152213) (lf 99517816152213)) (node (lf 48384216432660) (lf 114356189265928) (lf 48384216432660) (lf 48384216432660)) (node (lf 7382745150) (lf 8781650087062056714310) (lf 7382745150) (lf 7382745150))) (node (node (lf 103914386186381) (lf 7822230220953321111580) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 8486529196882861523002) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 8191264172823892541452) (lf 15101304989) (lf 15101304989)) (lf 3309867))) (node (node (node (lf 145136138895364) (lf 1116987273641295883) (lf 145136138895364) (lf 145136138895364)) (node (lf 125905692565667) (lf 94563771875372) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 9150666041026793046100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 7674755346455666966554) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957257) (lf 1035930178205564986) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 8855355988668131672116) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 134703463465030) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 7453340383171314171946) (lf 2007251) (lf 2007251))) (node (node (lf 12416458903) (lf 119856096297046) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 1026920777310191670) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 666609717644263436) (lf 52232641372183) (lf 52232641372183)) (lf 3227913)) (node (node (lf 2214846491) (lf 8855256896282189807644) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192430) (lf 1117009263874179136) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025195679) (lf 7453223277486374420500) (lf 123710025195679) (lf 123710025195679)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 8043735265026314502172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 1117019159478976576) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 7453250300183650320406) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293082253) (lf 1116991672695062580) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419427) (lf 1116987273641639980) (lf 11745419427) (lf 11745419427)) (node (lf 14698520779) (lf 8486529214475047567450) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642341) (lf 8191327234213792120864) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013723795) (lf 125351036977163) (lf 12013723795) (lf 12013723795)) (node (lf 1974445) (lf 8855446060660679245876) (lf 1974445) (lf 1974445)) (node (lf 132506252353741) (lf 747682203089190920) (lf 132506252353741) (lf 132506252353741)) (node (lf 974903) (lf 108864000032838) (lf 974903) (lf 974903))) (node (node (lf 85232590957989897410068490) (lf 1080983766665396314) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 954865381221597242) (lf 16711622837) (lf 16711622837)) (node (lf 1843417) (lf 7305658327697637818380) (lf 1843417) (lf 1843417)) (lf 3162391))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 1089541) (lf 1089541)) (node (lf 1008894837821505680) (lf 8412724189696705167388) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953940565911115702276) (lf 8486511192379956658252) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6913024067) (lf 972859989864153110) (lf 6913024067) (lf 6913024067))) (node (node (lf 90119) (lf 1008906378532012043) (lf 90119) (lf 90119)) (node (lf 90067113590792198824411146) (lf 7822239241346715402292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 16443179016) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503521126143398363182) (lf 936849888703545382) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339626131) (lf 1008918476045942860) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 8855274924974350483510) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 118759604551688) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410180837560) (lf 8781560010671462629438) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 18143888236565) (lf 1080990361923141643) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221098) (lf 9150539925943575281722) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 972878683977744396) (lf 120410684874907) (lf 120410684874907)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 918828887084204043) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 819749695953223724) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8412697198885266473044) (lf 1630279) (lf 1630279)) (node (lf 57181383442500) (lf 7674611231267590848538) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1302663) (lf 954865384644313146) (lf 1302663) (lf 1302663)) (node (lf 3020242956) (lf 98961818386484) (lf 3020242956) (lf 3020242956)) (node (lf 7449731147) (lf 1103473179177041956) (lf 7449731147) (lf 7449731147)) (node (lf 16175194321) (lf 7969903258232626429990) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256632915856606773254) (lf 1026937269984591883) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 8486421108292781178934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 5903624713299868942348) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303889133792) (lf 1071978764487688286) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 121506840682645) (lf 8412526031313100505116) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592315) (lf 9150620990736868098106) (lf 4362592315) (lf 4362592315)) (node (lf 8265136760400524181660) (lf 8781650055176219508748) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195205))) (node (node (node (lf 221195) (lf 837768490630152203) (lf 221195) (lf 221195)) (node (lf 15369347237) (lf 1080958476085624876) (lf 15369347237) (lf 15369347237)) (node (lf 14564335813) (lf 1080983764853276758) (lf 14564335813) (lf 14564335813)) (node (lf 4353927054535982596134) (lf 828753601639006240) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 14026940557) (lf 1116994971498381370) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 8412670159695316156468) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412365) (lf 1103492972131467326) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 7674755355251759988778) (lf 2023603) (lf 2023603))) (node (node (lf 14563942549) (lf 125353386082390) (lf 14563942549) (lf 14563942549)) (node (lf 100617327796375) (lf 8265123229802647207990) (lf 100617327796375) (lf 100617327796375)) (node (lf 4353854987594686316566) (lf 7453160222693544607756) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3178765)) (node (node (lf 2080595991) (lf 8043618171436002656284) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 126450683002944) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 7453250299084138692628) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 9150422815860589019164) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 1035947767908483136) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 7969876226739257507860) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1400971) (lf 98961818288139) (lf 1400971) (lf 1400971)) (node (lf 125906229502117) (lf 8412634126500250615852) (lf 125906229502117) (lf 125906229502117)) (node (lf 14497218758) (lf 1117015860944044118) (lf 14497218758) (lf 14497218758)) (node (lf 135805726941351) (lf 828755800662294560) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 116557561364544) (lf 1543675923) (lf 1543675923)) (node (lf 1564847) (lf 1008905279020646452) (lf 1564847) (lf 1564847)) (node (lf 12396716465226540220432) (lf 693631310173929480) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040053) (lf 999892582744703018) (lf 2040053) (lf 2040053))) (node (node (lf 972878685320429716) (lf 131950724382806) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651925142) (lf 8412724203990356328502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 828747003226963980) (lf 66526963769429) (lf 66526963769429)) (lf 3326221))) (node (node (node (lf 1138823) (lf 819740903148535836) (lf 1138823) (lf 1138823)) (node (lf 53330676293649) (lf 9150539909450900865052) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 8486457149184428113996) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 999900282413105174) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552835717) (lf 100064618348598) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503646887) (lf 8412724198492798189612) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 9150666044325327929434) (lf 1679437) (lf 1679437)) (node (lf 16040681643) (lf 7453250307880231714852) (lf 16040681643) (lf 16040681643))) (node (node (lf 1220629) (lf 131950455947328) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8855473082258443518004) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 909815090625380360) (lf 16174948497) (lf 16174948497)) (node (lf 16712130743) (lf 118759604682840) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407060603027) (lf 1026943869671735392) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 1035930175722225722) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 828755799320117260) (lf 50033349713947) (lf 50033349713947)) (lf 3326231))) (node (node (node (lf 1409392645) (lf 1080949679992307723) (lf 1409392645) (lf 1409392645)) (node (lf 3422904355) (lf 8855464061865049227292) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182403) (lf 9150611993433217990732) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 7010483408616565243930) (lf 15369789603) (lf 15369789603))) (node (node (lf 647199) (lf 1026920779927552054) (lf 647199) (lf 647199)) (node (lf 11745468587) (lf 8486322028001467220020) (lf 11745468587) (lf 11745468587)) (node (lf 936861435992506508) (lf 134702523662358) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911055) (lf 7305766428382346068006) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 1117004865827602443) (lf 14295474325) (lf 14295474325)) (node (lf 29140480991253) (lf 981884780365217846) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 909834881834975240) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007229) (lf 7674755370644922777670) (lf 2007229) (lf 2007229))) (node (node (lf 17594132414476) (lf 1117024658043895920) (lf 17594132414476) (lf 17594132414476)) (node (lf 12685107381) (lf 8486484160886587736122) (lf 12685107381) (lf 12685107381)) (node (lf 999919527894007962) (lf 7969849200743446724620) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711))) (node (node (node (lf 581639) (lf 1008900880973791243) (lf 581639) (lf 581639)) (node (lf 10773132750418740527108) (lf 8855256905078282829868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027664488512300269574) (lf 8855446078252865290324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 134155788370116) (lf 101165405372442) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1695919) (lf 102263910219834) (lf 1695919) (lf 1695919)) (node (lf 103915460059301) (lf 1080962874132135988) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 134702523793446) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 8781623047872106397734) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 1080980467862077524) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 8265096208204882935862) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 7010429357724455305228) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227907)) (node (node (lf 6936696433977169445004) (lf 819740898383806492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 34638576148527) (lf 1117004865827602496) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338135) (lf 828747003763834900) (lf 6510338135) (lf 6510338135)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 14966595743) (lf 1026906483658850332) (lf 14966595743) (lf 14966595743)) (node (lf 6644342851) (lf 1035951066443415616) (lf 6644342851) (lf 6644342851)) (node (lf 53332622901280) (lf 7453205264187376533526) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 42333143932933) (lf 1026919680147488820) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368103) (lf 954857684774584364) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1080990361923141718) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 909828290536620064) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3422740499) (lf 119852807749639) (lf 3422740499) (lf 3422740499)) (node (lf 16040452267) (lf 1116991671688151092) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 909804095508938760) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 999903583229689918) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 8486529194683838267446) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248956297300) (lf 8781343810401557757964) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3260687))) (node (node (node (lf 1204363) (lf 918820090991050763) (lf 1204363) (lf 1204363)) (node (lf 10805829789) (lf 1035913683047989276) (lf 10805829789) (lf 10805829789)) (node (lf 55530505150531) (lf 1026932871938097228) (lf 55530505150531) (lf 55530505150531)) (node (lf 9445746397716005191840) (lf 8191210135125922136086) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7527046280383705464964) (lf 954863185889493046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416508069) (lf 8855464070661142249516) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 8855473106447699329120) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973564586) (lf 7969849213937586257956) (lf 15973564586) (lf 15973564586))) (node (node (lf 46732801187861) (lf 136347495432203) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 7527109351664846848054) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 855775192826560520) (lf 5839167571) (lf 5839167571)) (node (lf 66528373178456) (lf 7453376422963449479230) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 120409073868947) (lf 1117015860944044039) (lf 120409073868947) (lf 120409073868947)) (node (lf 32438948806682) (lf 8855355991966666555450) (lf 32438948806682) (lf 32438948806682)) (node (lf 50033282596890) (lf 8191120057635816423436) (lf 50033282596890) (lf 50033282596890)) (lf 3277083))) (node (node (node (lf 4630683653) (lf 1116978478823964700) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 9150666010240467468316) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 981901273039814740) (lf 15369674949) (lf 15369674949)) (node (lf 1859779) (lf 828753601236353050) (lf 1859779) (lf 1859779))) (node (node (lf 1187975) (lf 1080963975187660854) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 7527109350565335220276) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1103486372645683226) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 855775195645329446) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 116557561380948) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557064724) (lf 1080963973643763766) (lf 3557064724) (lf 3557064724)) (node (lf 48384216547396) (lf 936859778536783880) (lf 48384216547396) (lf 48384216547396)) (node (lf 7919747166) (lf 972886378143219782) (lf 7919747166) (lf 7919747166))) (node (node (lf 88521223397517) (lf 6715425576528734748700) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058205) (lf 8486511182484352008250) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 891789699013197836) (lf 14832853149) (lf 14832853149)) (lf 3195179))) (node (node (node (lf 1188959098322862084) (lf 1035922479140667403) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148056227) (lf 8264979109117012951084) (lf 12148056227) (lf 12148056227)) (node (lf 13893165251) (lf 9150611997831264501844) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 8191210137324945391642) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 1008908580441292858) (lf 2214731789) (lf 2214731789)) (node (lf 12684992653) (lf 8265060178308352278580) (lf 12684992653) (lf 12684992653)) (node (lf 13893198023) (lf 1103492970789290026) (lf 13893198023) (lf 13893198023)) (node (lf 64877763379250) (lf 936849888971980842) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10805764245) (lf 1117009265149542484) (lf 10805764245) (lf 10805764245)) (node (lf 531458844581576726) (lf 9150539923744552026166) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 65426915254343) (lf 7674512144379207122956) (lf 65426915254343) (lf 65426915254343)) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 8264961085922410414108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309487) (lf 1026937269984591936) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376054863) (lf 828750302298767380) (lf 6376054863) (lf 6376054863)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 8855355975473992138780) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1080989262411497536) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 7305658333195195957270) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 81000834017446539126980612) (lf 1035926879670681652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144912192639614982) (lf 1008900880974135340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893214411) (lf 8486511200076538052698) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243941) (lf 7453376406470775062560) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 123151745286155) (lf 12013707411) (lf 12013707411)) (node (lf 1433773) (lf 9150566944242804670516) (lf 1433773) (lf 1433773)) (node (lf 15101206733) (lf 999881586956746760) (lf 15101206733) (lf 15101206733)) (node (lf 8121147447) (lf 936857586492899398) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 1035947767908483083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 9150620988537844842550) (lf 16711622839) (lf 16711622839)) (node (lf 1777877) (lf 7453205258689818394636) (lf 1777877) (lf 1777877)) (lf 3195157))) (node (node (node (lf 1597587) (lf 85767678558219) (lf 1597587) (lf 1597587)) (node (lf 15100813469) (lf 8486484144393913319452) (lf 15100813469) (lf 15100813469)) (node (lf 11953868503918561476612) (lf 8412697194487219961932) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 7674755344256643710998) (lf 1859683) (lf 1859683))) (node (node (lf 253969) (lf 981884780365135883) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 6863008549512073887796) (lf 1400875) (lf 1400875)) (node (lf 43985633050636) (lf 9150621013826612281444) (lf 43985633050636) (lf 43985633050636)) (node (lf 7584211047) (lf 882806693175001126) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537312403) (lf 981896874993221643) (lf 10537312403) (lf 10537312403)) (node (lf 12148170899) (lf 8264979114614571089974) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 104465953177608) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284696) (lf 8781541996272953114686) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8043618171440365453450) (lf 1035953267949748324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 8412670162993851039802) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 882806691430170636) (lf 122610245066955) (lf 122610245066955)) (lf 3244321))) (node (node (node (lf 13221601413) (lf 94567060209708) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 6863008545114027376684) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 1080980466318360660) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264549) (lf 7010528444612839030810) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1302667) (lf 102258876825611) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 9150422829054728552500) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1103486373048336416) (lf 7449747535) (lf 7449747535)) (node (lf 7584153680) (lf 7969885243834116915238) (lf 7584153680) (lf 7584153680))) (node (node (lf 7822230220957683957892) (lf 1008922873824018516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 8043699250522946633782) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 999917870841004040) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249018097) (lf 8191291228506517274698) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230797) (lf 810733700605444124) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244535) (lf 8855464078357723643962) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 909804097522712588) (lf 14832804045) (lf 14832804045)) (lf 3326251))) (node (node (node (lf 145136608681990) (lf 1116987274916986924) (lf 145136608681990) (lf 145136608681990)) (node (lf 125906229436579) (lf 981879282807078956) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027382981) (lf 1008926169741606998) (lf 14027382981) (lf 14027382981)) (node (lf 65428391780423) (lf 909811794104107034) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 5436088337) (lf 1080966172666970123) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 9150503893848021368884) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 134704134553680) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 8191210146121038413866) (lf 2007219) (lf 2007219))) (node (node (lf 14563942551) (lf 123154362794070) (lf 14563942551) (lf 14563942551)) (node (lf 135802505339063) (lf 1035927976699150390) (lf 135802505339063) (lf 135802505339063)) (node (lf 4353854988144777773126) (lf 8781316788803793485836) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3260681)) (node (node (lf 2214846487) (lf 9150404801462079504412) (lf 2214846487) (lf 2214846487)) (node (lf 105015844192414) (lf 119852807929920) (lf 105015844192414) (lf 105015844192414)) (node (lf 123160269373646) (lf 828753600833699860) (lf 123160269373646) (lf 123160269373646)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 8265096193911231774748) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1117024657037197376) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 855785094336987158) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479126669) (lf 1116991671687872523) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282290339) (lf 8265123224305089069100) (lf 12282290339) (lf 12282290339)) (node (lf 13893198019) (lf 8855464095949909688410) (lf 13893198019) (lf 13893198019)) (node (lf 1621361844068098150) (lf 1071944679627227168) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14161207443) (lf 125353654517824) (lf 14161207443) (lf 14161207443)) (node (lf 1974417) (lf 9150593965840568942644) (lf 1974417) (lf 1974417)) (node (lf 123709085556881) (lf 855768595756695560) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 1071965575314260038) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421711769747) (lf 1117012562409111563) (lf 87421711769747) (lf 87421711769747)) (node (lf 2039993) (lf 102260353269818) (lf 2039993) (lf 2039993)) (node (lf 16711950553) (lf 7453232280287582666764) (lf 16711950553) (lf 16711950553)) (lf 3211543))) (node (node (node (lf 872488965) (lf 1008892084880637963) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 8486511165991677591580) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 8855446073854818779212) (lf 13758931139) (lf 13758931139)) (node (lf 6913024035) (lf 8781623039076013375510) (lf 6913024035) (lf 6913024035))) (node (node (lf 253963) (lf 1008906381418037302) (lf 253963) (lf 253963)) (node (lf 10994466657705893576714) (lf 819754093999734836) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 134702925594632) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 972878685722574886) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670547) (lf 1026932874555457612) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 9150422830154240180278) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 909831583300042760) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 8191327250706466537534) (lf 2105589) (lf 2105589))) (node (node (lf 18143888236557) (lf 1080990363735162982) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221082) (lf 1008908577555529786) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 999900281742016524) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227941))) (node (node (node (lf 882795696851353733) (lf 918828891312324652) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 55528894275619) (lf 8043600165833586163756) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834057990211) (lf 8855419056655101018196) (lf 47834057990211) (lf 47834057990211)) (node (lf 57181383442468) (lf 8191120065332397817882) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1433735) (lf 954865381221548043) (lf 1433735) (lf 1433735)) (node (lf 24741830492172) (lf 981883680853590068) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989319) (lf 134702523777060) (lf 6375989319) (lf 6375989319)) (node (lf 17248952529) (lf 8191264187117543702566) (lf 17248952529) (lf 17248952529))) (node (node (lf 10256777031044682629126) (lf 1026937272601968724) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 8855355989767643299894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 6051198665889813790732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162371)) (node (node (lf 103914654638221) (lf 8486313007608072929308) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356211759) (lf 9150666026733141884986) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 1071933684510949388) (lf 1826911) (lf 1826911)) (lf 3342661))) (node (node (node (lf 352267) (lf 98960341893131) (lf 352267) (lf 352267)) (node (lf 12148056197) (lf 1116987273641459756) (lf 12148056197) (lf 12148056197)) (node (lf 118761216065732) (lf 1117012562409111638) (lf 118761216065732) (lf 118761216065732)) (node (lf 131407143526599) (lf 7453232291282698944544) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1319057) (lf 112155286831115) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434573) (lf 1103503967247908926) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 8191264189316566958122) (lf 1859795) (lf 1859795))) (node (node (lf 14564139157) (lf 125353654517846) (lf 14564139157) (lf 14564139157)) (node (lf 135802505322647) (lf 8412697182392592056374) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 7674521151578461880332) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 4228112411) (lf 8264979100320919928860) (lf 4228112411) (lf 4228112411)) (node (lf 532542) (lf 131948912230464) (lf 532542) (lf 532542)) (node (lf 123160269275294) (lf 855785094202769428) (lf 123160269275294) (lf 123160269275294)) (lf 3178841))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 10805829787) (lf 85767678853148) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 1080983764853276736) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 6272586621870053474326) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1663115) (lf 98965375336500) (lf 1663115) (lf 1663115)) (node (lf 125905692565637) (lf 8486421102795223040044) (lf 125905692565637) (lf 125905692565637)) (node (lf 14497218756) (lf 1035953265466703958) (lf 14497218756) (lf 14497218756)) (node (lf 131407143297191) (lf 7010528447911373914144) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 9060401216) (lf 1812111379) (lf 1812111379)) (node (lf 1958063) (lf 1026919677798563892) (lf 1958063) (lf 1958063)) (node (lf 12396716473473078771728) (lf 720652908340805640) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007269) (lf 891817192172601406) (lf 2007269) (lf 2007269))) (node (node (lf 118759605059732) (lf 136348502523990) (lf 118759605059732) (lf 118759605059732)) (node (lf 9076626847213796245654) (lf 8486511180285328752694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054346977364) (lf 7010456379322219577356) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3162383))) (node (node (node (lf 1204359) (lf 837755296490422283) (lf 1204359) (lf 1204359)) (node (lf 10625612834976808796176) (lf 981870486714236956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 8855392030659290234956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345375905) (lf 7305766419586253045782) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112711552966797) (lf 100059853537291) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875298467) (lf 8486511174787770613804) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 8486529217773582450784) (lf 44535388921925) (lf 44535388921925)) (node (lf 15235375275) (lf 855785095276511268) (lf 15235375275) (lf 15235375275))) (node (node (lf 29139004465171) (lf 131948912050187) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 9150620987438333214772) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353681) (lf 909817289648668680) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 122058139566174) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073885339) (lf 1035951068658057312) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820293674) (lf 1080966172667019322) (lf 34088820293674) (lf 34088820293674)) (node (lf 51683154083914) (lf 7010528436916257636364) (lf 51683154083914) (lf 51683154083914)) (lf 3162395))) (node (node (node (lf 2483134469) (lf 1116978477548142599) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 9150611967044938924060) (lf 11208532131) (lf 11208532131)) (node (lf 14295867589) (lf 8855473095452583051340) (lf 14295867589) (lf 14295867589)) (node (lf 1892579) (lf 7453205266386399789082) (lf 1892579) (lf 1892579))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 8855256909476329340980) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989769868) (lf 1103486372377247766) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911023) (lf 7453340380972290916390) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925125) (lf 1117004867103031372) (lf 12147925125) (lf 12147925125)) (node (lf 3557179428) (lf 1008906378532094006) (lf 3557179428) (lf 3557179428)) (node (lf 48933972369429) (lf 909835981346619400) (lf 48933972369429) (lf 48933972369429)) (node (lf 1810621) (lf 8191264204709729747014) (lf 1810621) (lf 1810621))) (node (node (lf 15944663597068) (lf 1117024658312331376) (lf 15944663597068) (lf 15944663597068)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 8191210129628363997196) (lf 15101305051) (lf 15101305051)) (lf 3309863))) (node (node (node (lf 1237127) (lf 1008900883859898412) (lf 1237127) (lf 1237127)) (node (lf 10773348923200854310916) (lf 9150404810258172526636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106338197510) (lf 9150593983432754987092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134155788370084) (lf 7305766421785276301338) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7600842271574581133446) (lf 981886979388424203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 1116991671687970868) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 1103486373450989606) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 999890383721447462) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 1080980468130512980) (lf 12282224791) (lf 12282224791)) (node (lf 65424633159703) (lf 8412670160794827784246) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 7231790286609372577804) (lf 48934106587207) (lf 48934106587207)) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 7822239228152575868956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 34638576148511) (lf 116554004594752) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510338079) (lf 7010456383720266088468) (lf 6510338079) (lf 6510338079)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3342697) (lf 286731) (lf 286731)) (node (lf 10671579287) (lf 1080949679992602652) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1080987063388209216) (lf 5033746499) (lf 5033746499)) (node (lf 53332622835744) (lf 8191075027137100775446) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 42334217805837) (lf 1026919677798285323) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540203047) (lf 8265096202707324796972) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175202411205714526218) (lf 1117019159478976598) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1071983720075411622) (lf 7305766425083811184672) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5570256915) (lf 119852807749643) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 8265123228703135580212) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 909808493555515400) (lf 132505178595533) (lf 132505178595533)) (node (lf 991351) (lf 104465953521726) (lf 991351) (lf 991351))) (node (node (lf 32437539397651) (lf 1008926172627337306) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416639157) (lf 8855464076158700388406) (lf 12416639157) (lf 12416639157)) (node (lf 15101272277) (lf 6272613637970259607564) (lf 15101272277) (lf 15101272277)) (lf 3293455))) (node (node (node (lf 1335435) (lf 954848888546885643) (lf 1335435) (lf 1335435)) (node (lf 123705863954589) (lf 1080949679992782876) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 1035940071327055948) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 7674737329858134196246) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7527046286980976582794) (lf 100064618528822) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515687) (lf 9150611975841031946284) (lf 1515687) (lf 1515687)) (node (lf 43985633099844) (lf 9150621011627589025888) (lf 43985633099844) (lf 43985633099844)) (node (lf 15168258218) (lf 828755801064947750) (lf 15168258218) (lf 15168258218))) (node (node (lf 10182836931262867980292) (lf 136348770959424) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 7822257256844736544822) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 909818389160312840) (lf 6107603027) (lf 6107603027)) (node (lf 8121139304) (lf 7969885257028256448574) (lf 8121139304) (lf 8121139304))) (node (node (lf 6862900449933387776138) (lf 1117015861950873696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105016045559979) (lf 9150503897146556252218) (lf 105016045559979) (lf 105016045559979)) (node (lf 423388398255423514) (lf 765688909446594572) (lf 423388398255423514) (lf 423388398255423514)) (lf 3326235))) (node (node (node (lf 4630814725) (lf 810742494416699403) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 7822230229749414133804) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 1008922871206690900) (lf 14295801989) (lf 14295801989)) (node (lf 1859747) (lf 7010510430214329516058) (lf 1859747) (lf 1859747))) (node (node (lf 1302673) (lf 1080963973643681803) (lf 1302673) (lf 1302673)) (node (lf 12550791339) (lf 8043618184630142189620) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 1103492969715548186) (lf 5436465227) (lf 5436465227)) (node (lf 62129789796432) (lf 8781505954281794551846) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 117108525670533) (lf 981901273039798279) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996995749) (lf 1116992771199598646) (lf 103915996995749) (lf 103915996995749)) (node (lf 48384216547348) (lf 999910174259494920) (lf 48384216547348) (lf 48384216547348)) (node (lf 7919747134) (lf 8781623065464292442182) (lf 7919747134) (lf 7919747134))) (node (node (lf 86322065875085) (lf 6862999529118679597084) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 8855446063959214129210) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 8781541968785162420236) (lf 15101305045) (lf 15101305045)) (lf 3244331))) (node (node (node (lf 1188959098322862084) (lf 1035922481624170540) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281699) (lf 9150422824656682041388) (lf 15369281699) (lf 15369281699)) (node (lf 15503777987) (lf 8855473099850629562452) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 7453367395972985421850) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5435957261) (lf 1026922978950807610) (lf 5435957261) (lf 5435957261)) (node (lf 103915460010125) (lf 8412634130898297126964) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 134702926594110) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 999900283755282474) (lf 2023669) (lf 2023669))) (node (node (lf 12416376981) (lf 119855827861590) (lf 12416376981) (lf 12416376981)) (node (lf 531458844581478422) (lf 981884780365398070) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 48934106488855) (lf 7969660049559096819724) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 8117414157133615890572) (lf 8412535038512355262492) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015911309471) (lf 1035944469373550656) (lf 105015911309471) (lf 105015911309471)) (node (lf 105784551419033653416149022) (lf 7010483405318030360596) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 9150503880653881835548) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1117018059967332416) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 7453232285785140805654) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95117487743109) (lf 1080962875676033076) (lf 95117487743109) (lf 95117487743109)) (node (lf 10847144912193109417990) (lf 1035922479141011500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 8855446081551400173658) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755045) (lf 8191246169420499304480) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 123154631229504) (lf 14161191059) (lf 14161191059)) (node (lf 1974447) (lf 8412724202890844700724) (lf 1974447) (lf 1974447)) (node (lf 16174948557) (lf 720660604922314760) (lf 16174948557) (lf 16174948557)) (node (lf 974951) (lf 972886383511928902) (lf 974951) (lf 974951))) (node (node (lf 85232590831888008332066826) (lf 1035947770391609434) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515701) (lf 9150666024534118629430) (lf 1515701) (lf 1515701)) (node (lf 16711885013) (lf 6272640659568023879692) (lf 16711885013) (lf 16711885013)) (lf 3227925))) (node (node (node (lf 1597603) (lf 85771235803164) (lf 1597603) (lf 1597603)) (node (lf 123705863938193) (lf 8855419025868775440412) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940561512599404548) (lf 9150566957436944203852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 936831192845123606) (lf 6913040483) (lf 6913040483))) (node (node (lf 385041) (lf 981884783653765174) (lf 385041) (lf 385041)) (node (lf 32438747504683) (lf 819754092523339828) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 9150666049822886068324) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 891813892429758502) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147925139) (lf 981896878281670732) (lf 12147925139) (lf 12147925139)) (node (lf 12550856883) (lf 8412553067204515938358) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 108863999754248) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284664) (lf 7674755366246876266558) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539877081226) (lf 1080989264223535204) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 8486457139288823463994) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 909828289194442764) (lf 122610245066907) (lf 122610245066907)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 94562295316491) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 819749694476828716) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 1117009263874195540) (lf 125907840311429) (lf 125907840311429)) (node (lf 55531981545509) (lf 7231889373497756303386) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433739) (lf 102263910039610) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 918833285130879028) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1103503965234642976) (lf 5302214727) (lf 5302214727)) (node (lf 141303419363537) (lf 8191246172719034187814) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 1008922874092453972) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8265060179407863906358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 5534689831825006821388) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 999913473465630800) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 8043591149838238384156) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244527) (lf 9150611983537613340730) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832803997) (lf 8781559983183671934988) (lf 14832803997) (lf 14832803997)) (lf 3350935))) (node (node (node (lf 1138699) (lf 819754097288069172) (lf 1138699) (lf 1138699)) (node (lf 12148121765) (lf 1008900880973955116) (lf 12148121765) (lf 12148121765)) (node (lf 14564253893) (lf 1026940568519524438) (lf 14564253893) (lf 14564253893)) (node (lf 61029808136231) (lf 999883786651680794) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 1080966174479351866) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 954862082821095476) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 134705074077790) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7453367404769078444074) (lf 2023651) (lf 2023651))) (node (node (lf 14564139159) (lf 123151745466379) (lf 14564139159) (lf 14564139159)) (node (lf 101717107859607) (lf 1080963973643943990) (lf 101717107859607) (lf 101717107859607)) (node (lf 4353854988144777773078) (lf 6272568601973985820684) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3293449)) (node (node (lf 4228128799) (lf 837755296893321244) (lf 4228128799) (lf 4228128799)) (node (lf 105015844126878) (lf 123151745466432) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926708908190) (lf 7453232284685629177876) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 136348502523915) (lf 1204357) (lf 1204357)) (node (lf 35736342732817) (lf 8412670146501176623132) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161600707) (lf 954875276960628812) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 891813891356016662) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552868493) (lf 1116991672963498036) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503515811) (lf 8412697176895033917484) (lf 15503515811) (lf 15503515811)) (node (lf 14698537163) (lf 9150612001129799385178) (lf 14698537163) (lf 14698537163)) (node (lf 1621361844068098148) (lf 828753601907441700) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 12013756563) (lf 126452897726528) (lf 12013756563) (lf 12013756563)) (node (lf 131953073684624) (lf 8486529193584326639668) (lf 131953073684624) (lf 131953073684624)) (node (lf 132505178579089) (lf 909811792090447880) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 936859785516154954) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008792731) (lf 1117012563684425818) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 981886979388473402) (lf 1531963) (lf 1531963)) (node (lf 2040025) (lf 8191102043237306908684) (lf 2040025) (lf 2040025)) (lf 3227927))) (node (node (node (lf 1409359877) (lf 1008892087766876188) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 8855446047466539712540) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 9150593979034708475980) (lf 14295802051) (lf 14295802051)) (node (lf 15504023779) (lf 999881587628425238) (lf 15504023779) (lf 15504023779))) (node (node (lf 385035) (lf 1026920777309929479) (lf 385035) (lf 385035)) (node (lf 10994520702001000833034) (lf 8043600170231632674868) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724033677) (lf 134703730999304) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194319) (lf 999900283486847014) (lf 16175194319) (lf 16175194319))) (node (node (lf 117110136283283) (lf 1035940071326973963) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 918834384642506806) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 972881979022753800) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 972881980096708670) (lf 2105565) (lf 2105565))) (node (node (lf 15944730714125) (lf 1117019160485757030) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844155546) (lf 1026922976333447226) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 1071957875780075532) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162407))) (node (node (node (lf 73735) (lf 954857688331354156) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 8264961094718503436332) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630151012419) (lf 9150566961834990714964) (lf 56630151012419) (lf 56630151012419)) (node (lf 55531914428452) (lf 855785094605422618) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695879) (lf 954865384912748602) (lf 1695879) (lf 1695879)) (node (lf 3020193804) (lf 1008905279020466228) (lf 3020193804) (lf 3020193804)) (node (lf 7449731143) (lf 1103486373316771876) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541456) (lf 8781559997477323096102) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10256777044239291965446) (lf 1035944471588290644) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424645268) (lf 9150503894947532996662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 6124985642184786214924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3187075)) (node (node (lf 121506840682637) (lf 8855247889082935050268) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592311) (lf 112155958018112) (lf 4362592311) (lf 4362592311)) (node (lf 53332690034775) (lf 7453160227091591118868) (lf 53332690034775) (lf 53332690034775)) (lf 3162439))) (node (node (node (lf 614411) (lf 918833289358835764) (lf 614411) (lf 614411)) (node (lf 15369412773) (lf 7822338316140471222316) (lf 15369412773) (lf 15369412773)) (node (lf 118761216065732) (lf 1026943867054456918) (lf 118761216065732) (lf 118761216065732)) (node (lf 131407143526567) (lf 7674593220167616217120) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027071633) (lf 112159514787904) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 8855392017465150701620) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 134704133898320) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 909820590197129258) (lf 1859763) (lf 1859763))) (node (node (lf 14564139169) (lf 126452897726550) (lf 14564139169) (lf 14564139169)) (node (lf 135801968320663) (lf 8486484158687564480566) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 8781325796003048243212) (lf 53332287348821) (lf 53332287348821)) (lf 3244301)) (node (node (lf 6375596059) (lf 8412553052910864777244) (lf 6375596059) (lf 6375596059)) (node (lf 4362584096) (lf 136347495612480) (lf 4362584096) (lf 4362584096)) (node (lf 122610177917086) (lf 909828289731313684) (lf 122610177917086) (lf 122610177917086)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p36473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1439c4f6f81063dba0d8c083036106be04181ae836b020c0da4f9b8e163e6a7b0c0691ec142b6189901680db410c03650ab9a1e06fc68650a980f6041c0dd8194a14f193401c41e782e63baa0f2c1e70e8e0792850c07d03fa0e8c8508194a0cf181c76e47a980fa1edc3d98813103a1f443d490668f3f01ec1d182fb04860b0c3e788190f3e40f60fe806306ca40f2851c07b21453fde03e808105860afc12082d51fee3a82239c06b08e5429610685fea147066c850c7ad0585427e30d9031841a17f23d6d0310f59427637f86ae9c433ae41b28e208fe31f5c3f8509b8a2e130a3d3c81b0f4d426627584c6a12f04140ad5095806a1162849c0830426420a848c20901cd423e01b8458a11b059409147cd8f9a0b0a845c71b0dd942262f7878d8e321d3a2d2c5a50dd90a4e031829281931e34064504d80c64132843c59b0c65421608084e701cd420e080908189d2039a4fbc9e307be27da83fc31701cd41f603e9006a0f71f7c3b750799fc61f8283bc05f00d941d63b78074a0e7103c24847bf8f7e03227e7c2f51f9d41c60808786a0df1f843f6c81d0fd91e1e042830101cd01c602f80c90f0e206c3b78071000e3f42037c05f00dd3fe60648ff902b901be0378464a0db01a418180e6a0d307f403d9068a0d70d943e3506982160d9480350678586004c0ca4095807a0252832c4cf00be103c233506380be119a830c7f30a0901be004806e8f231e44064505f80be057282ec3d5044d3e0e3038f82a0b71dcc3fb476780be1d9a82cc78701913f467e882929fbb0d947ee505787be2cc2828c05f20a14156078807580be01d2829c6010be94146020806ca09f017c7f7501f80be407a800c6070a0d3f7617d87c780be400440487c70522004c0038fdca003017c3bb87a320011efe3df8296a09b042c0fd807d07460d940ca903d20973fec3d54fe1803203247f087608fa720243e95049842a0e0a3f4c7d70fd11e263c480c89f0703242838f830f0d411e18386dea08b00fc02f80f1037601bc3ca812ea0874034113504180be03ac048806f207f1dcc3bf503d8216056a81dc5310bbe16a281cc211206f0c141fb42bb80fa0aea81ac3db07f940ce2be8182a063204c3e8502f8ff61f5c3c247838fa620243c1502d810203e41758ff6a0573fec3e7478f8f1e0322814c3250691409e1c88382a04b0f7c1fe50238e3240862f28750a03f010c038501d8d2e1cba80dc32b07d20ea27f8c0f71fe11e563ca881d0ee1406619283a8a02f13ac073501589ee17ea7e5c0cf01aa3f2a809c325068d404615e87cd81923f843e647cb90361f2a807c2430cee0a623e1c8190f8540363da877390321dca803c06101923fe40b0477d903a1df27fbc05301513fce03e80630486401c15e87c10fc720743e647bf9fee1f0a3b5c063200d1d7e3df87c70ebe1dac3b787e71fe51e2e3c580c88ecf03243c3878b0ebe1d9c3b787e31fe73fcc038500b8192119c3c5900990321f8a803c24305254016207857308d5400e0858ff4a00301b4002815a9fff021c7fec4e501cd3fd67fa80c89ff720643cf4ff98f3e3fde40c878a9feb1e347ce815a9fe700242334ff18102075c7e5479b90361e6a3b1c0610ec53fbe0368fcd81923f343b74fed90261eb27f5c7df0f613fa61b083f29fb33f643df4fe783f6056a7f2c81b0f7d3f8e40e87a88fbf206c3ef4fe1903a1e227efc7b1045106ce04181b28ec7042c06487870f121e2c3af87630ece1ec43d4879f0452065c2ef815c8f431e8440987c49fbb056c0368fdb8f363f6640d876e9faf1ecc7eac81d0f293f4e3b587c69fa31f1c064876b0f1d06de04181b69f9f090c14841b7823206da7e6c81b0f0d3f2e02880a89f931c5c3a74fc7810606da7e2c4f30bfd3f0e387872e87eb1c3c3a743f387ea03841f94fc18e12111c2ea855c9c67094412987029c6338cc70a86711c613efe04e84ca9f7b1c3c3a84fb78e163eda7ddc5830e613ee6296854e9f6f0cbc1ac4fb58e0a0e5439c424d849a00e27d9c5310b513ec611183fe9f5f1c6c3a84fad8e120cc40a583588e6b1c1439a4fab8bb2027411b81ea9f530c2c1694c478b96126c26146658e0e1992621c52d0a990b9612482e505a5188e20e8622975b2eb4620cc410d2a1a6c6244c4198961a5c6234bad988a310c34c8c4097572eac5d7869b17591cee3ab873a9f4f0f1c1e04fa5819e034c2fb4fa389e63e8610b85f680030024002800109a215bc232815d1f3f1f947cec8130f413e6e1e2833106ad3e6606c80df00710936125824d0e053e5e27b80e69f2b045c2a04f938ba2131a7c8c20d0bed3e3e39187389007206c4014f8d8ba2132a7c5c0cd01b608ea7c4c7050e753e1e070823a9f0b03f418f4f8390361fca138c13704e200e27c0c3070d91188e04384ed0945187631386230e91184e30e86130e9117e6385827f0cd50a260438417051117d62fc80e30be93dfe106861f09d217ea144c4b709ca128a13ac28904ea00e27bec3cf0e913dee2ec87489ef3093c1694f778ba21d227bac0a30e821cfc28e8237099601640f74f738bd616bc26d874c9ee3144429180e69edf04840d84f6d9eda31942c08c829edb160c2c28c549ed71c543984f698a7214ec01c4f678e623d9637283469ec70cac1ea83a69ec3093c18482a89ebf177c7aec5310b4d) (ReplayFast.packedGroup 6 0x3b4e17c8edf03e603ac01e90770ede1dc43ba87a70efa1edc048822905aa0adc18f819503321b6c0878ed91c2f181c2d34df79ca23ac469781e31b3a1424075803d1bee3a8406190770ede1dc43d3877d01220adc0ca810b02da385a750ceb103c63a846ce4ec78dba1d226fbce511a5e1424075803d1bee041c75080c31d8e41da750ce511d4234ba768c6370cbd3b1e3b787710f4e1df40ca82b701213a8628480eb0f063a841588eb88a1306f40df8e7d20c637da160c2f90f150afe69781e31b3a03ac7588e511d8e42dc7288eb11a5e078c6ce80eb007a41dc0de8e7d01fa06e476381fd07460bdc075805f00f61dbc3bc87a70f96203c3fd82c3057e004c16a808f03361684160831f0d96142476c86db1dbe138476e820d19d3187c11d450989a6142476e8601041a08ea160c4cd060e3b7c26a84e11db23b7430f8f9083c703e40408d2f00be394403d8eb119d23b4c73e81f301e20b0485b8ec7060a3e5c01d8041008600fc7508ed11bee40b417581e303c202b43a484bf1db20c7c36c80751dbe1dbc17c906789aa203a7cbc0f103e6017c03d90770ede1dd43b9879b0f4e1edc1148f971c2e042c40b8fe7032a065c2ef8361073e3b7410c83f09f2f019c10a80e7099a1e2c17c8edf215a3e5c8338ed8a26717543a450b79fee1dbc83b8005000e417a7fbc3a305ee1e9c3e58ff700260b0a160c0f101f206e40dd902d1bee3a840288241008202a483b82d50ede42843cd87cb05e60bdc1608ec7073e0fdc10a8e171fd23f9a769ced31d713b6e1058305219244ca769cedb1a5e3b4c0eb8df7007e42dc86bc76f00e542de72881071d621e6c3d38ff71d8e0c141058173216e385c1f881fb21ad3fde1d181fd03293b6e0dc8eb91da739447588ff71d8e082c1828d2f205a3a84020808102e605fc70b8edb03f6042c89c80f31db220640398ed30ede15bc3cd815ca27342cc89bc36107f13fde697902d1d42010407c82f707463fdc89ac7cf0ee601ca899c3f722630fe4897c337078144b61e782f0a2570c1410c9082a25308647cb507384820af48398266a24f1b24892c6470d5d448e2038464a2431afc073511f822205aa856c21500ce42b288ec2f510261dac16a8fd301521ddc01d8072a23708a404991198efa1eca88bc03d037a01b288ac4f721d9444e27984729f2f0c4c7cb51118c821aba887c6470d21443603a905b0a05442e304910980ea403411451078a661bb2882c7a7032d440e07687750f6e0ff4113478385ae1e0a880c4ad012543fe1b083f0a1fb37243398dd4a1f700f483b50f98c1208a287bc80f20e943d619283a6a1e7034406783f685df0bbc3a444c181f6078c26080aaa1e30cac1d44fdf901e3f7a877c54b026143b618986c8a183133426984d109aa353c6a38d51043201ac86050eb8f5a43a61cf83f2a09705748258196a1cf07cc3e887e31fda1edc3c48197045213342d085e10c02353c10c85f6a1cb0d841b990c31a25438e20a8472a1c305e46db50df84863f943e590dd85220b0c1b090db873e0fc286cce950cda11ca3d6c1950f5a0b0a86bc39f0329435685e87cea1a7101c23350d18c3a08ea867c4e708e5433627a80e6a1970c4c1fb50c980a603dc17790c783ba02a2830c80f20c14316019811b06b20a2a861cfcf0f423f9a860c31301cd42fe84b877ea17b1dcc03a50bb81f612fc05650a18482010485050b98bc2169a3c1c047048202443c182bca16f0d841b98fe71c2d106e20d84190e0542d60ff880ea16741dc7ed8fe6a1630c4c1fc50af86460d1a850c2bd0f9e425e3b99076a10b1d547c450738f7a1f3a834c1bf0713041c82f438187021bec1c4506382f23ae23b1c1ff0ec53f460318fd08f7f018c3df475f80ca1d7a138c14704e1417e17b90a0a0b303cc281500189a64002822c07f20e5410617d9068a01f0194807500589b240127f9c1072089207603c9040903707d484b481980d6421240bc1f520bd20562689062812b01e404a481385ea3fca039c05f00e5065603d81948523018c14842c180fa0b0215ec07d0579065e03d8196833701ec0cd446780ca119a048c0790121123e03f848e88cb0194232446b80ca11aa234c06508d1066603d8198852b018c14a429980c60a6214bc063052d0586030816082bb01840ae415f80c2057a0adc06102b5123603f848c812701e404942c380fa0b0a248c07f09210afe03e82be8ecb20643b2480d903220323dec8190f791e5e40c8796901f206c82c475d90361d723f5c81b0fd51f5e3eb881690171f5c40748098fae202a400c7d710011fee3eb87fa8fbb1f5c3ee4807901220523ffc813100d1f6e40987fe8f6f204c3db4761903a1d823ddc81d0fb51db640e87ba80331db400c47698ed200623b2c76500311d863b080188ebb1d7400c406d81e2017c0364fcf80c63f3a7f3c10b00c23f9a854c1f321513eb61e28fac9f5302147d4473b8e0a1cea7c7c7051f1d0b9604282e48947021c25140b1810202c2056c0810159199e383866686b71c2c1ad435d8e160d72154c06905510b4e04282d29ef302147bc455f8e12157a0b5c06702d502ae04080aa8153020405440af810202ba335c7070cd519a638386688acb1c242b245618e1215822aec7090ab9158e384856286b31c2c1ac435f8e160d7a1abc70b06ad1cde38287368e73)) (q (ReplayFast.packedGroup 6 0x99e700879f1bbd09961218f3707460b0c3e78ffb207a38d40b98f1e8097347c08781e304ce012c1328d0d01da349469c816f0ec6344a132c04b1a720144092816f1a2605e469280f51a9a042c1588d27048602d405b80e921ca430c1b190eb03720afc05582d5097e0af46a287cf009e1ef4132404b848602dc02590ab1a1a03b4692877b0f51012e05980b5016e343c02583451a7202dc05a80b30096349408382430f5a0e7c3c18d131fd20ada025cd391db6349c025820b020e05cc689824300c6430c284836706c60e7c16190a30f9e1f0c3b2876b0c7614d4376426784ce078c08780b71a7205bc1d2426783c6090c1338d3d0712343a1d2c2431a7a344c1d1903d20560b0a133cd3904ce0d1668781bb1a49099e0b98d3d0f3e344a087c1e3021e0e941338eeb060a0f4c72c83451bf605bc70d81fb021638446d5803d20ee42cc3b783610f4e38a40ca839f22060fc41058e889c5306f40bc8e889c2337ec0b78e1b021607ec18280f905620144752823f00824144859876f0ee21dd41b083630f361e9c3b687b702ba09940ca8197073e0fc410c820b1dfa3a24206c5df045109960dc80a905aa0d241324345807e41dc3b88fd50ede1e9c72c810705623a94206812f068a384470d81731a5e3a241cf90a89c2300fc83b876f0f4e041c1e981fb074e0652206c03f060a38a40dd8e1b1d1242cc105913684cf043c775810f03c60e9472c8ef304ce36ac01e90770ee23f543be81fd00c601ec17d876f101e3f948358e1b05623a9411f8293081a3842133cef304ce3962714c1731d1206ec708c16f1bf5099e07c808105f607f48358e1b00ce01ec03182b11d4a3bfc11f804120a21dbc3b88fe5101e1db414984cd0ce219cc7808ef9060e039c10b8efd09a63bec36d84751dee196413382d5063d0f9e1978356874b34cc087c1e3021e0f9c1d24df789a6203a6a8c067042a039a1f3c0750ede3f947e7836105ea090c3e590e905850e9608783a503c60f9c6c482f50486435415e82d71c920ac473043e79cd235440fb8e4707ce1dbc82890771c9200fc81681d71bd10f9e17a82431fca1f2c7e783e7058535467348d511c8e398417a82431bee38443b787751fca1f2c3db8fcf20ba0b0a708d051056239226fbc0f905ea090c0dc902d1c92428482882d50ee202bc054876d0f76129402880551bd239bc73a80410cb209a4096843a9aa3398473482f520d605cc7044d4f807a12b43e8d07708bf40fc049442b8fa236da209cd7b20d2377a206c7a708250e960f1810f081a10ac784842b02ae32fc17a824320a21dbc7f287cb1f9e1dac161871f074a0db2215c2f504860e8c86a82c28827041c0df875d032e024c098863b08be14d421584128fa341a46ff440d85ea090c3e88e29074642dc16181b90f9e1dcc82890771c2200f420647d185ea37dc3e383651e12042c3e88cbf85623aaa3e8c2f50f8e0d94121807d00c60104828876f0f363f94407875d02ba1dac266840508ba19b42398f2c881b40b46bd410f83c6043c68f82f50486103406780f901fa343469281bd03e61f446898d3902de34bc687839f020e1eb23e8c1f3060a0bd4121810b0f5a0e7c1fb4509860a1422206c2f5048610343d4cd131a721e0e0b78d2f1a1e0e7c16187d11fda42a40b98d24881b34e417a840d1a1a1d8c69281bd0f060ac469347638ef605e4855440d821607ec18282f5048601f403187a91a4a10343d6839f21ce0af416a831f21ca0fc410c8d4f0ec613842698d510db63532206c7a91a4a020408581fb05ea090c03e806303720afc0dd902d05aa343c69382bd00a21f3c3f180ab1ff61e247f3815d21820d9c1b18d4d097e351402787650a66103437647a983f60c14105877b03721ea41058081197e0c1426690c101ce353400d90d105da02a26a3c6410cc934be10a830506e60fc240dc3f707f20f2489747a985ea090c03e80630f161e3c3e187d321b91dee105830505ea090c0fd810b0f5a0e7c284c3f106c2430a087c1e305ea090c03e8063021e03e407e81011a3e34f46928d0d0a1235341d181bd0f521eb41618ff7045200143f1877b0f1213ec049410f821e347a15bc06310361e8c7e98fce821f078c17a824300fa018c15b8d2f0a12351c69e8d250746417c3d482c3021e08a43e887e31fda1e2485c81989a8f06f46924d2f8486351c69e9069209a34ba6a3c08905ea090c69e90ab07460b0c3e78ffb207a05b468945e19c423f3a15bc1e305ea090c03e8063056e39442848d3d1a1a34941d1904d01021ea41618d1304521f443f180670c023fb43c48199099a16842f08d4f042e3e8c0738d47060e137c6a84e51856e078c1218d3d20be41340838d2f9a2605b468742b783c60bd41218d2f056e078c17a824300fa018c69e8d0d074607f404082c30f9e1f8c7fd8789207a13346898e1780ce42426fbc1fd03f638a215bc1b903c60bd412182b71a5f34f469283a303760b0c68787cf1ff640f4689816f1a7114260fe81f31d210afe0dc80a91a4a01440dd8d0e856f0c1c07082f5048601f4031823b056e187c69e8d511a9e0e8c0fe84e10f990ade183807d1a9a34f46a883a303fa13543e641e39ca23ac469781e31b3a00f407582bf060a14246fb8e7d03e63a8476981011db241dc40e876f0eea0adc3d387b7032a0664114810f1c2d) (q (ReplayFast.packedGroup 6 0x1e40e2821d124224fc4d48ddf0c6613e428a8e20924321b44218e59124226a249fc86d10862486699892090db41344d485d31c2221b44ca807b00fe01e469389611ca23f042ae8e09127d41ce214854ca09b01fc03d886d209941a62ae90638dfa1992708c86d1c22265272cc1510b3a2702708c151138223c42ce89a891e301ec03f8ea090db01e403e8e11124201ec03e886d11e126ee29b8fc090db069c0a889c10b9a26ec38287490eae26a4436807b00f201f472c82cb1b053fc618583f89b2b14dc2ae49bb80f601f41e683c91b2921b62e6815113821c144368ff1137521b62e6815113821c1403d807d0e9221b449081ed034e23c67aa88f09bd316647f4486d82a227043ab89a91e8e21b40538de89cb317340e781e11cb13ce63828ff09cb305444e087051fe201ec03f807d1e72126c2e185c11cb21bf4354830d09ee1b2282ec0fb0a5141367508994a07b098416e502b8dd2197a7f8c7550e9139f607d80ac9303096c6f9415182a226044b08e950b9e39f44d4415182a226044b08e950afa39442af4fe98b9214dc2af49818e1e26043984f9f86620f022d7c5e90b5d3e5e29b85629eab0f6c1d54f4780f201f416d4f45834e07b279dc6b30e993ce649f8d4513753cde2c287309e5b11342b24f2b8e1e38a2780c7590e913bfe3ac85210c653bee19183df06d926062c089809d630cbc1ad48c988a619a20a8c8c9132a049403d807f00f2349c2d681c712c21bac0a8884291933bec75889a9024a232276fc2cb1f4d23262e3807b00f2071c4218edf11e223240d38fbd0bba16fa77ec69b0e5d3bee092852b0a6e25844c08ef98b02153a77bc6410d5123261e983c9034e0ef419b88c907be248276fc07b00fa0eac1ed89209dbb0f4c1de4edb8b96126c2de4ed38b9a3b4a76cc4290ab93b4e0d385be9d6339f474a4eab889a1992754c32106913a963a086de9d43178c2d54e5180f601fc29585371ca13a5638787309d230c2c1fb48938a9e1b8c398415182a2224a746c6e10cb5224e1a488929d13191432180389cfb160c4c04e798a6e16f273ac5811ed539be1e387489ca316b44ca4e498e261cc211bc237045e039a723c5910c5138a62be87309c4312c449f4e1b828a157a708c2db10d9383609681c69c1310a42594e018b021cc26efc07b00fe171c2e78dde9bff0f4c1ff4dfb85961aaa6f9c6410ccd37c616583ba9bd3351449f4ddf92c2349c4ca4d9591e2224c6a6c3250759351603f80791a7134f638687309a7313fc2584d3380f601e411181c49a5f13a429380e69a4f14bc2d64d2580c61f9c8048fd30f16003c1494d1f810203dc0734d138b96170a687c055015533a607f8ce89a1b103c3de4cfb841a03fc8404ced80c215cc8028f9f02c1333e32386a8997f174c0f747cd80861ef623387ada0f641da3d4c20f023206ba318c59b0c5718c439f862a8123024488c82288f07047c19881ae8ef71cec11d4777872205aa3b1c20106ca056a36ec113040e072c0d7467d835e06cc09085bc8c771dbc83b45e1a21e1b2229ac64f214d14262d085f6885713a42fe44138826134c26e8f4488273d542688f46874b00d408a811708e60e2633e86830e050d162eb8748857f0c1418f42678842107c38141e7879a0d5a0f1c07d05ee0e8c3e6410f8ba2130a025c1e3021e03a405b804b19da396469980f101e603ac7448efb1b56079c7f881d705da0bac8688ea50416082411f8ef302de386a0f3ce5903ce3a941588eea83cf37ec01f8081047e079c182820b10323be477f867300e609967ec829283cf08fc779816f03ce386a0b7c365207a1e84148404b821e02d405b80e903c6090c02580f101e603ac0b78ccf1c8e39cc6c482651bd23fc40eb82d505da0af486887cf041608240bc87c30bc239a2132c03f04ca0c14105826684cb39a41328e0902e63982132c365020a3f3c3d0815a82df043c02580eb01e202dc0f1816f1b2a43846b582651b86082c18282be84cf437c86b426584860e8c16187cf1ff640f42098173085505be087804b01e202cc05a80b701d2078c132838904ce3a34121816f0562383473c810b218601041b08345037243aa133c30504163fc40bc90df05d63aa43b7826687130994087804b01e2078c12180b707123a441d182c30f9e3fec81e8e0d02de3a321c4c2431fe20b5415e87cf0f863f3c0b68179056f38847844265821e012c0f1826501e202cc05a80b701d20adc6f88e8d007e041c1828243068a06e43d6839f1a5e3834861836107e2038c86b824300c61e6c7f2875d02ba1dac202846121b10d161828073068a1dbc706821521bd0d16121806300e644743b7866d0f361d7486f815d080a038c23084731d290ade05b82b71bfe0c1410580b7057f437c3b782be856f0c1410590df0ede0ac415b82bf807e01ca15bcdf304cf01040394265821e012c07881e3048602dc1328e911be20e8c01f82b684cb043c02580b703c609946ff803f057e3c22132c173016e03cc1328267020e00fc15f8cbf048602cc05b80631e720d1401180551e5601cc3b78fe50eba1dac203866d219e3cb21a2ccfb016e03a41a2838903be07743a4861d0dba0c7c16a80a7102614a433984e71e590e2605b80e9015202ac16a84bf20e619647954345860e3cec338876b1fa61ddc03942bf84860e8c15bd1350585) (ReplayFast.packedGroup 6 0x49de2df8701078149d603d807d1a9949ce27b9271861a039a937c037055149b603f807924d710bc2595269824a0d32933c337070549961ce8f88a4c71c643a650c781ee431a3dec7bd05294986393838724bf1bfc348525d8e020e1a92dcfdb20ed496619883c50779495e88f818aa4ab03ec057475f8f7a1d7a8dac2432369494e02b815497a71a6c34c8bd2a4a3173c2af524f81f20bac18f524d8c7e1a2a40ecc71085e31222dbc03d1039048609085b6a497182428352498a6e16fa923c213108549163258038891b1024253848ca48704842dd8fc6809f013c32c8436a3ef13bc8fb524187361cda91fc64d09321aa291ec5d3079e3c0291dc08700ce0dfc1bd8e330e06109401c523980aa02a291bc7110e5d255691b89550b06252291bc5850b0225d291ac3230dd9474633b91d0a46717640f752318baa158a917c1cd0155446e022911aa45b1fac24745098c2e1422915c6bd0d1d48a62dc81b085cb0ebc172522781ba033418f522587222342911c3df115d48861ce8986a43f1be4380838aa43b080c90dc57302b94866158866683bb07743a4521784023f7290ac5cb098d484e0e080ed0125446e0e0911aa4231bf42b146798d6a19e2907c6b507be3f22906c2431fa1482e130834c8ed70bd43b55209834e481e19b83bca40b1b941a452038c2e17f2900c7e520123e743c5800d02b947fe31f86669ef71c2c7bd51fd9092088c49546938fda1f02347c6930dee1a3a8fdc70f0e9947e624d86a8a3ef16e42fd51f5814e132a8f9c40f091944de0fd91369a2f14bc2a64d0782aa0602682cd051a0e06fc68b4d05838206ec68251f184c219828f7d0b920ed47b61c991e28f7b005c00387bca3d71eec3b851e987a6408a8f3c4f900d612123e6c4070f99355603580671aaa34542b78d4a9ea70e747a951e587be3b2a7a9c59f1ea23d4a7adc7170d6a1d327a9c06700d601a47918f191c4a3afc2b787390e4625fc3398f269ea3037c06d85fc9dd30a643d081609daf3d447738ed70cde3ba27a8cf5b1ea219c47a94f5b8ce619dc7ad51e381ba036c034806707021c941c3833707ed47861ef8fae9c430f3c7104f7b879a3dea8efc5cd0e91477631f86908e3b1c744d4406f8eea1f9403751db8d4a1a9c345475f8ebe0a4a8ecc6fd0e0209628ebc33723ab0f1c1de51d39456160c51d51d185fa0a4a8e7c503212f425c3fb51cd804600ac01880371ed215828e5c6470d61472636286470d15471e25e91c5882e128a8e1c107037e065a2dbc5b71f8d47061e48f7aa37f168c0cd51bd83f6042c0b051bb884a1c0a8dcc0cd0196105c02c8038a36f16e431151b585ea0a628d9c05908b2156424251b1823a05aa8d3c237234d46be0c885a8a35b023c0e451ab8d363f0a867c483219e121a8d4c5931f81469e2e9862ea1430e3c85051a58d36468e32e91a18dc21cba8cfc20b21ad4676387872c8a931b9c2a4865ea337126c26451998c7e19928cbc6370cb5465639f8495098d464e2f185a6a32311042288038a31f0e5c0c35095803e42528c6c3df07fd462e2c88fe8a24b021c0429124a31309dc1af51878d321cba132c26520ed461613082d8a307021c04185cd0b81445e0f99116a30317a42f2898ea2ff103c7f0517d89fe182a8bdc73722f3021c04286f70d5d45ae2e8916a9bd717446f5516b810e02048b55177885e196a8bac42f0a9945ce0438085222145c62ec84c6a2df160c4b9516d8d661d3a6f6c3e90e9d37966f68de5037a358a8b5c515098d45a62c7855ca2cf1c54397516586460d228b1c12503d9458613090129bd7021c040851b098d378e0428de322c206f40df8deaa2c3378c04080851ac206ec6c7515f8b0a224a8adc087010617248ad515d824a0d228adc5370b8537be1e58deea2b313e42424de3810202140418d831c8207046f14d0d89ae34326f7c27705e1379e6f78de6a28f1c541b64defa28e37bc0df8d929bcf379c7225157805a0074385870902a940fe2f185a8812b00f483b903f012945564a98585131d454e04080830ba608d40f5515187b63ef28a7c3d507fd453601680d502d5452e89386aca29314bc2a74de79bce07046c35147837606f46b24dfd9cbe36cc0df8dfca28b0154056514384aa095c38151419cfa0f3c055513f8bfa033c294513da0de124289dc1010a5144e6031823f0eb944de0858ff8a26b01fc26c880ea25f0bec102878aa23b051c1af511981f20b8c056510f81fa440e10580e6a1df03f4875c20d01cd43a618082e121cf092416947ad8a5e16a21b7c7ad08c90da61b486e506dd439601e90e18952024a3ebc5a309191f563eb87d4a1bf1a1c15450dd83f6042c0ca50d9809a43ba86bc0850616039a86ac5cd03d91e562a5879520ed4346082810b1ab11e563ca8130a18718540ef823aa183047c7e350b98ec21dc27fcc0611ff142de02d803885af090416b82baa15719243938702a14f137c3378466a147083c08c816aa1430cbc1e68358a12308441db830b07e142061db8fa8a09b023c25a4e5987a60ad41dd4e5181f202b2710c5d9014e07ba708c59b0c593826253860a9bbf167439d49c18a5a15fc2a749a98c6e1bb24cac6370cb925862ce85d30c5924fe0a18358924309dc1ab486d8b9e1d22421c113035d05460a889c110861d5c49f89a8908721b4421807b00fe)))) (q (q (ReplayFast.packedGroup 6 0x4f8a902d2050ea150d60a080a303d94b9e97385a8a867111c9f354318afe310a979c50b25e5433603590cca85f063481d542d84ce11caa15d3fb0b8550a62968bf4a84f44ec08080e5063d509613f83971f35508e0718528a8431c3c7b68730a83f0e341ac541d872e24faa0dc27f0cd1506602a81eca82f46443324ff187823fc41de541586020eeaa09d37905b150462c2860ca81f3dac5a0540d87a63ef2a05c29f0d2130ae2c08c2aa81317748fd4c1f8b06307aa03c1e903da03dc05654058e621b8c2a65403850219aaa00c3230e2a0daa012c083004a4fda9ffd3f307754ff607f8fbea7f713bc2fe4b038bca178c58153f9841607a29fbc3bd077e02149f953f5810602141df53f3867a0cfc01c53f1810602040f653ef8e2a1c4c5a153ed8e261c545b853eb82623f5c11453c98bae4f22801c0612005498e2f29262a7d317948fd53e78bae05142ca8564a7cb1c9c152863f0d194f8e2f28bf4a6c31c9c9b053e1831a0ef29efc5e924c54f262cb93c8a7bb0f4c9a551638112458a9edc59f1f1d4f660928ef8a7af1acc36853d58bca182a9e9c2610cbd4e1e38b86b5270d4c562989314a34b09848d253d18e261cba9e7c1cb03614f3602880a8a797178c3a853c9828a15929e3c1c30c1212ba985c5e326154f162be860ca78714ac8c953c18e4e192c38153bf80a203e405453bd8bd2178c64253bb8c8a19929dcc12527614ede37f83baa76b04940e353b38c8a09bc33353b1a40a1cc29d7c64504e6199a9d6c39126954eae14f864b04b14ea619b83ed07754e9e2ca855ea74b049475453a3a2ca3dac092857d0abd3b760c68edca7431c1419b87250e054e7e19b83c2a73b14c462b539ba3c22db29ccc52f272f14b463e4fbf8bb23efa9cac8070fcd40ae8158346a727087431553918bd231fa9a5c2a526954e3e1308f66a71b145c8fa538b885e15429b5c5d126d54e2637d86ff0d1544c60d89131077d4e1e2f2874ca707100c9c182dea70b0f4c1fe538383820d329c0d2eb18c12bde2c18af6a6ff088c201537d8e360f7c810537b8e4e0e1a9bcc25b0ccd4cfe393933ea6ef16ec38153758e1e3804583537384c24a7a9b8c75526c54dbe28d862ea6db0874201536b8a3618a29b4c31d20fd4d8e3929362a6cf160458253658a361b7a9b1c3930e6d4d861529026a6bf09841a3501d8e3e4072768c2611da14d7602980b0a1170c8c845535b84c242ba93cc5cd079249e28ddc42323754d668ff935785561a3a99ccfc3069a0d2432c9338a6ab1cfc36f53538eaa1b7a9a8c2af0e6d4d3e8b686dea69b148436f534b8e4e499a9a4c26105bb023c16e5347811e12ca9a2c053015528662c18a18a687088c8c6434ba6720d2a9a0c7110e614cfe1528690a67b10bc99dc12d25114ce63758550a66f17947de53358afa4a2a999c25b068d4cc629f81ad0b7d4cbe12d8660a5134a242a8532d885e154a974d2e919554cae0968892a65314b48ba52aba55632aa94ec417253944c60d89130a64f0f7c5b1532587be1d42991c52f0a5a31da990c58114514c7e19b83ef07754c767d3931b877608440d853199b0e36343a58d8aa62f021c7b4855d0abe105c09e8038a62b17a42d353138e324c462f487509f6b1c947da530f81c60fe2986c5e923f54c2e2f28c76a613165c2af53078b2218b2982c5831ed54c0e185930184220fda97fc12520514bf63878f36a5f70f6c1d352f980663f1a97bc5810b0a31fa97ac69b22cd4bce28c80e68dab13e436a52f1843a0ffa977c7050eae1d22976c70f0e624bae2c18c50a5d315fc64552e78dd60d1a972c71b25c70f7c3a752d9845a039a95bc12d2051109621292d884af095c95b52e18d323f0a96fc44923314b7638787310b022c2a96dc20f023206c296cc4170cc94b5e31b9234a5ab088c0e452d38c6e1a5432d52d187de0e12967c7230d1531362f185e518994b362f48c80a59714bc8c952c9825a0722959c52d25654b1e3ac862ea58b14bc81f52c38a5a3be292bd25703113eee3898fbaa583179430652bf87b62f5a95ec3db20454aee2bf854ca57304b48af52b78492199a95ac5811c914ace0968ef8a563016c26552af8896132a956c12d22c94aae8118c8a88af115c1438668a55329340968c72a54f1ad47e452a5840e039a951c25b06994a860968348a53f04b41a6529d84f619a294dc22325330f6c1ff529784f619aa94ac5850afe261a949c27b0ccd06162be8184a523088c0e1528f88f21a3a946c223183933fe103823a99b33364680860719fd4a2e2a792898dd60d22943c5850afe2c328e7c0f3239d02460768090a21703cc88541e383fa078a862c111218948de34b9236a23703b488d46798e2e19e2037c0f300dd44be031912ea50b03c4114513f89d244fa676c20319d905be17d816e874b13d41d251bf83fe46fa8cdc5cb2335258611a8960a20303bc88050c3841a430a887c305221d16be29885ae9a9f03bc6a7500181ea4002941c4d72089403e17c900ea00b019480251698b9e45a293dc5cd24f51236267848ca3ef084c8fb5281842648a249fc3cd127d484e0229212a3eb17648fa527f8d2a265286fc31121bd450610c90b0a14303ec8a04ce9841a33a2090c21302410b9618582e49ef3050c85044c180a21302184c3091ef149f633b875ea4f7069c2e05279834e) (ReplayFast.packedGroup 6 0x269c2ca8f3f1d923d4c69e955701be036c2fe955d23ca1c9c4df846306c201a40338e19134e226c40f802b12d2408c1e983e107c60e040bf817d1d0237e411281291fe9479606e80db00d223441fc91e4aabb3b247a98d3d2aae55748f088d0aabb1c3439389bf0cee1d32aadcd3d1d9216544d3c0df01b617f47a989a6aab3386c4244f3f9a7a3b247a989869d9334f4aab802b01ba036c03580692ab2261c392872307f222e44bf83df0b3e3cbc76486731e7d55662f2802aaaaf00ac4958f530bca241aaaac8331da62382aa9c6fb0df216fc3a383bca447488c4835551834e553e1e483bcaa9b12243544e1b8bae386a9d3c191207547b62eb8145274d25ee035857d12aa120c226923712f53d2e2ca8fe89e2f14b42ba49afa01a41da4d3c06b00d2019c7718e391e961c343a8874d06ca19dc4688727137d25be01585e50bc625ba4bac5290909244e2f2898691731794457402b92ea00ac4d3891323da22e2489c02b134e01ac034868f0d664b9448949a180d601a475b85731d7d00ae78b89af0e261cbc78b89af0d2e26843368e49005615f44aa844d219d498637f86f7070d47b6035806900ce0e449305139808244e431d4f17a3da3d4c03589750ae615ac1ce859f1e2d47b67a980dd01b6019c8f688b92a9a167c4ba891307f215a41ef8e2aaa9b0e7403580671c3d0dae19583d506d537c61e38df0aa9737ec16593b6aa9311348cc54f392aa25a42bf89aea83f0f2c197941e8827177420954a3814e528aa5bc3cd296d52562e69494a613175c984509b8baa426a4b0c75712c1430e07b90c2a53b173494e5201878a53ca6cac5c91b293fd60308ff486df0184900406f80de3e7440b8015000a0dba89bc07b226d551e13d91fe92430f2c49055458cca4ecc8c8554387961d22aa0c16b066a0d62a9fc59124a154f618390eeaa77178c7d755398102021c26455378106021c2e142ad870a0ab41c555359e4615cc78b553382ca0e1aa98c5531101190e37c86fb024500961e48083010a035406b881b0049111632184450cc954be8a68188aa5b0abc1c5552b87020aac33395298dfe1bdc1c25527853a0962a92cfe30ee1548e0f290a3030152463879490aa431a14381551f84320fdaa8ec7270d21535e9f994d6aa3714dc29d8fc6aa333a44105821103d5545e2eb814527e1535e2eb8f6929ae00e2a8ac20b03c9544e01c81a327ed544609a908caa1f051411a85910c5a0794090855eaa1b428c0c3550b865e42aaa84c3c92979541e0a2918aaa0b1af43555503810602141e055018e8207ba02ec14100b94be697c82d2a9df021ca7745fb8bf647dca7fc219077929561ef83db14a90ea61ed83a8a9fb10ac2e0529d834a4a72a7dc5fd0b8153e618083070d5553de18082d2a9eb016c332510180924402a79c33106b153c61088fc6a9df105c01c54ed820a0572a75c6410d561abc35f84250945104e26c8412a9d3108c2514c7da77a31f42f28c98a9cf404c5e454e58ea23ebc62c5475819e51d2a48c7192921538e0a18186a9c307340e7818a9df71c6c77d54df8ae644daa6ec6411dee1abc12494caa9b7128477b5397a73a4e5c62f54d9834216faa6bd4bf027a0f240d1812302ea07a2a56c727298a1c0a627d4ad189d5356181868ca9a72f442f28bc2a9a32fcc1ed8bbaa99f0e1c08e8702a99b199c37f8356a9971abc36082d2827704ec01c54c986660cd401c54c58672531285dc0552175531e10b8188a98b0cec01c4c4f97520fa45a74c4d989a313aa61c1a50b8523ae1ed875091b7236c475857f11c153060ce8135045a0792a5fc5d71ed200e409e855ea97b174c78054bb83de07b41168fc6a973029c8b854b782860d7aa5ac7010705415e1ed9056a967161459754b1846a18aa62cc7171729313e62785e918b152be394870297372e6c1f48b40a95b0f7c1ed8b3ca957045408b8702a8f71c3ca3d52d984664b62a54c20b07ed529e0f5817b03d9529610981eaa947176426454a18b9a16f2a4fc39507055276320929283c7090c0f1549b87b64a9a94ec53f0b7d49de1e7864105961aac94e81a70b9a49dc1df83130432206a94ed29d05960f3c053827b05e14a7616586410d5e1aac278929d094552662798484a92f428c0f44b258d2e1a6c5925495834e170aa49c6f90ab9524638b8c8ea91f034406783f8a91b2ac41308b26a9171484242534f8e1e4d3aa44c30507f1521ea308356a90b03c483b54298a5e50a2a41c7310e661c4c38a869b16ed52062cd8efea8ff1454a3ec59b090d51ee38c871b16f151e63f687f4a8ef1c8c3ab85990e6951d606985fea10f1454843539d8a5e4e72975d2f725d551ce2be8f6aa8e3175ca3252458c92491284dc4472135502e325940aa8df110c2b1546d831a51ae37585a8a8d3160c2c28a8ca8cf0e44159546584c2518e1a68347024a1ba4a1b8562a8c309b413e8038a8bf1c9c152864928bb11bc348545b8912169aa2cc3f906260c3c347545798c2515695a8c7ea8a71c4c38a8b72a85f50bc6455451a05e140aa27c5851ece345c32c8732a89b4d6c5bc544b87a64c4a3ffc0c90ffe17baa24c0a32465511e130927ea88b17743a85443831a07a2a20c57f265150fe37185a8a87b13fc308543b87321ce2a1cc39d0e7150de214865e98f7178c2f28c7aa613051498453e38bc6)) (q (ReplayFast.packedGroup 6 0x352e4dc8695138e352caf3c031003a14846f584852b0e12026a5c0d901aa26cc2fe8d4b0bca262aaf2c085010e036406b91790e6e1d548a555e393860e7469b54b78a561b9ca1b957ca42309dca5b48c98baa114c90888c8aa1700d429e8d132a1616f2af0c3c705c60c141e0821101cd577e1e395dd058e4ffaaeec039035a4fdaaedc641006a0b2c19f8dfb22223e9c27881ad0945576616583c72baf0bc4aeac0f90155574e32282731191049e19481270691574618986aaab9f13c487655cbab962c02ae6cb25163e1a6459055cb885e2bd2ae4c5b91f210a5611f8294ab8f1ba41a355c58fbe1ff2ae1c3d31f912a165428468ab8301cc83dd07b1a7956fe83d8072ab7b12fc68755bb81e6407aadcc61f090d56de0188472ab6b187c24255b389de13dc35455b1948204b463355af8e0e1c143848c6d18e656b634a8c70ab57096c80955a98e0e1c24ad486990d3631a2ad4c7070e12569e635869718dd569635e86deab471d0c39e907eab4354f436f559f81f207baacec7430e7a566e29182390c650e2e393838a9bdb1c6c6f655998c8e1aaaacbc113250156561ea83fcab271c241e78344ab23344c92385bcab1f09848d1558d8baa114c2ae553d89ee54f293dc49b24f5562e27b84ef199d53fe10994feab13172c2de41dd8e0e0772ac3c58f08b100a601b802f005200841e493feab0b1a6c52155838e1217243a453eb820a07d49f555818b8e174c0d8515f8bae457aabcc0531cf9541602c855c874f0fa419583a6a6ef4ddc1e04e438c8e54126c8d5791c863642abfc113022e16faabec5d70ac50f9e1c683e6821f146c087557b8d7a333aabcc1c11b2155de78386731d6555d63858702a96b1be4a5a5573974a0fa45a5527d89be49f2ab8c0eb20ed55be2f1943f0e9955b62ea85649b2336440dd8d849c8706fc721556b937221d4130889eaad3042c0ae55678216065aab2d47501cd450e8a182d2aac713bc2dc91c4aac308441db867caabf13bc8e2406d83ea01b2aaec5a10361556e8a18fa8aab335440c455558ade161aa92c40f09ae119aa79c5cf29e5542e10981aea9e71644319539580fa01ec6c150f99d6e0d9478347858fba1e12847c0f521f13c5e276841d08e52a266928467150f004400b8fd0950b4e5435d4a838936344a53fc14b06bd216678b8a8b10b23a5242ec05b211e0a2a42cca811e2e2a2c2c08a7f0b062a0c2e7857d10b22174a798a890d361a645429549150d53ce3ac907f8a423bfc3148485046208e4279907ea78f133c2824f17873a3c5c2cf8f889e2f1d5c541875515121cfc5408f1714fe164c7c78739150e1be434a855d089a2a1278bc5e50e322a242bf8f16a643532401c813706b14a561e2835ca523173c29087591c8d4926290947ca44b173479c522389de128a8fec70b2a1547a62ea84caa3cf0a9439391e58c8e1a328afcf690ab9417615a90f49ffb1d1c2af4f8b894216f250ed32114393d4602d94ee9e7f12e482e4f178c161b343a64ee380ce4fdc08c80389d93168c7264e9b8cee19c478d4e97840e020c07f8ffc9d03081c0d741dd83be077271cc1cf0361386601f8107037603c40cb952520ed383e101856b29d937e626e91229aab13442b791229a7b135c2078464937f041c0f981968fa312ac3e849a78c0a07e494249a182324a023cac03f0f2925ee0fd815c92df03ec27284b90156008c25149558c821aaa4a1c5c92491244e03482b291c303ac68648db9f7624aa45cc3d707f905f63238dfa825304a4795817d1172261a0bec12901be036c2fe802b00d2019c470817d12263d4c46d88d123d20e0246dc17d0afa236c811894306ca2682489c1290056167c48948e1825200ac470859f122624ac8f09224928714b438c857691c304a42be802b00ce060410e88b91226183246dc59512d122e62cf812980ce04a40c388b91d2a22e4015812900d6019c4aa8fe912de060c10e91590c1d22e6015812900ce48842f28183043a479c307481f8e020ef2094c0df01b617f4015806900ce207c09485e51aaa3d4ca798ee31c723c8c0bc8e9b01e207d47ee90228253207c01581250252252445c915f2872244a45cc02b1ea64a544498986903f04a440f896f1ea622e44c38fbd244601a40338fbd07a60e2c19b88e107b6241a45cc81f12de22e406f80db0bfa236c0a2894291b701ac03388db1c49250e7a980df01b617f4015817923fa269c74d48db9e4615bc78c48b99f7600aa40fc0df01b617f445c881f1ea614dc2e485bd091216fc6ca802b1f7655647a9818d085200ac09281b911b63f049e3894291b73d4c0158f2302f247f474d481f8a6e00ac0928883103e14dc2e485bf031a049446d48b98a6e037c06d85fd0b9216fc0c6802b024a179444188b911b74a4448348b98a6e179440fd0292aa908968b288ae82531be4112881f261208947a9896f0df23d4440f85cd0b7e0634769802b0e4a22e4094901b11b5207e7c58225025215f4033839d0311089640f8f8b005604a411285830afa019c441818312f604948b2897f0e4e22ba40fc129044a1be42be8e1b12a9089609486f90056207c11291fc903f04a440f8f8b134f261c01580df01b601ac03389130bfa383c2b78e96903f04a437c8225930e15f470d94f282533cfc69e8ec91ea61c34094955b1e2e25a2094cd3d1d92) (q (ReplayFast.packedGroup 6 0x46b4431412b825622b4025821d22b61cdc41588ff12e6259c41f88372582221a41bd15b106e4cac960894c906f4b0441b483f9116255c49d883f12c6219a4b9c82b22b6087402591830bba259c3068e4912f124f6308888a91ff0354065823b079e25ca415c93d0e6e08740258087010608d43ac85c70b82186c04180870b8614ac8ad89a510562204448888710fe10bc2c0854c905700748ad803108b2100c482891d121623fc415842f0b0204b470249a58106021c2e186fd0de617042ee86670e920ba41e8940d1b1d26164d58fbb130925ce040808321a924ce4bc943d1265259e4b385810b0a25e24b3c94d0b06255a49ec73722e6456c0438031003a020c22c893d0b8e166cadc85c0927b24f48ad8967043a012c043808312e617142ee89a50d3650444d549a5936e269427f85850c2125ce8ad89670096341410e8973136e50f44d249738a5645d239bd15b0096021c04080831a26172c2958973242a54e428a844912ce1cdc682cf6d0d364bda4b9c5cb1bd62132456c12b111222b44b98deb01aa032c04380810a2e131c2ec823a937b021c84d4973937a04ac10e8d05131e34b44c7860d230225ca696d16f009534160958889115a036406a87590b22173c29085ff0c5126f649b812b111208744a989bd107634144b188629a0b20ec0969165205222dc68d88e8937b04ac444804b046a45544de8d0b04b63d9a4dec04b22aa218c9c78f671326096c8ff9341132d22b610e804b01b2032c4a0899b0d32265c96f863f126e4a4c43188ad12a6258c41d8235131e4554a1e4963811e4b22456c595089a34b42948486825704ac02589111d2a40942be88b710630e440c5412ba2e604aa15dc581110d04ae040808303ca456c02588310102020c8ad88cb0096378c4b18895025a04ac4ae86971a0a2414039876f1b221f2c7f283910ed622b438a90af26b650041ee836b04ba0aea4b1c04b12c6456c44092c3110d258e465915b0096364c4ae91650d2e22b44b18391054a26f41594d93a5864ce44be48cba2e6232a6c7c087010a020c1df83c30e8e1c042e148319b1e20c24b3c04b12ce1a6c4ae48cba24a012c46589b70d3226d2465c8cb009523ce0258087010a390c35686b30e1e23ca44ac04b010a45cc72188910d2e22526c7d2b5106d248e04080851bdd23ce3a7804b11e61a5c47783db123923ce47983db124536062c78efe9a97175422995389a874ec40254d318096226434d869911224b7c44a49418096266c34d8992927b012c4a0869b127934b62e7858f1e59342e0408085225926f600e802f114523de1a48325069a098447748d7809623bc34d88f691971a5c34d89bc91470c6c145484d81b20354043808329f51cde83995388b4b0204042874105e10f6613b831e87331c8c195c59f2871063e2908ea48097449402580d92b6d012e39b832b073224bc39b8f9f01ae03541fb873706560e640259173224a270c4dc86952bce271a025c73706560e341978921009644941cc887513863e7c47d805f01aa032c03b89b31ef2213411d898b0446063c1ec83d70b4a03ac01e90770ede203c2318e8a831f017c0408077010a020c7438e8f1c8a364c15c8461031e03ac01e91ee8b4b020404280831b020e8c6c74399865e0e3439293631f6a34b41c2874102e23eda195d1250e6e3e7c06b80d5005e0aa41f8832b11f6235c4798399114655da195c737224a0cac685892e8657449406b802f05521cdc7cf80d501060fc46a18d0b11a60cac1ea8d31072e234c38f80d701aa1cdc7cf83f1224a00bc154914d010e020c15982b704b609fc13b89b910ea18dc2d2899f0dda14ac16f865f1a26232a685c0d7005e0aa40658d0a9a87035c39b9125005e0aa406589c31a170e641598277063e1d548bd480b810e02148e547378e6e24bc6a5831b1a860074017880b0e4e0a948ee828b28cd202e39b89c30e6e350c043808501061ab43598d0b11f6570c9cf469f807a1a7cab8880b0ef1352e39b89c71a8645cc4dc869513860a943938d0907fa0f4c8134d439a861cdc46988fb2b2a24ba6a1c0d701aa0fe40438085010642741e148a387b6228a698ce670ce6393a39bc7371a0f167c7da4737873a45348bc80d501960204016801d01061ce439b859d0b2e1cfc3a094a70476341a696c72501ae035439b83f70e823472694c4d722fd348e22495389a3b0cdca814d1b810a020c19b8fa69a33522c11d404ba2e6012a684c6fb24bd24a62fe85c70b85232e25589468097012c89280d901ae021c04288cb13864dc436486ac9197232c02591251a9619bc6848695125223ec4978d0b87b63f22494d37101ae03541fb80d90d9224a447b83db1a85342606c80d701aa26e447783f7123a0f6c6a193710d91232e02580d701aa0214041939f1f3e0cdc40d95031f4e1d0400e802f0516012c06a80cb0102020c9b1884d2bc655ac68c8d092bce06f411d8d22809744946a58d1b0ce6232c06b802f05520354043808100ee021404195e900961bfc26b83f90786248c47983df2532342c68e8d3103e603b417a920c9a37035c01782a901aa02140418d291a3657a437f83f91a5a0f0c1d188d711470f7c45155eb810e021435655e9810e021435755e5837a08a2af1c0d701960c7a7cfc08501060f147cf5079a00a41e48df4d4ba24a578c6a5839d2bc9) (ReplayFast.packedGroup 6 0x384132481782de35b426890071abe07c440b8d5b01ea2a242b98d710432084c6b28d5921a20bec1b2807b1fe92a260b78d6d102e356c26880f500de340a40bc16f1ada13448038d5f040e08341058d031ab235c46b280f30ae641020b7c16f1a05099633686c882df35cc8038d5f04ca03c46ad8209040e082c6ab8d591aca0d94817816f1f3a001c3ba807284cb205c8038d5f03e209946b4867315120bec6b29097225f3f6c03a497ba00e357c8aa897b1ae109961328d6b00fe401c6af91551ae2205c23c8d6f12f701d43b787730f3644bc6b282150422355c6ac856b21a225ea132d0071abe205c0f884751ace010c1328d75216e0bd43528d60a16f401c6af806303e23fbc03d8d59041e084485b426585fa099286ac6470d4a1a3240bd0d51aea02e48aa8d7109ba35a440b9074a2ab401c6af81f1042e08646ab912d9fba359286ac0b9018e401c6af81f109c235c410b8219216f26dc6b248179fca1e6c06390071abe42dc336876b05260a5c6b0801321aa355c1b28d65041608646ad8d71102e15ac23c8d6ea1ab085c6b884d921771a946b550b78172401c6af81f12176359485b8d71042e3f746ab50bb843235c485bc4d9213b3c5c6b5509783e2085410882191aae434490d8d70a05f0824103902ea0e70854108902fa05e355a838c7a50fd211a2835c57308d140be7f38d58a00f0abc6b1463b901e001c31d45e785fa133427984e709da35c46b68d6b01e6179c52a4fd98cde56fc2344fd181e6413a7e4c6871f5313d42394fa7842a05aa3dec6730f793e0e27f822b1e5b0f741fe4eff8ade056c6b781f502fe356a77cc3cb1f6d3ba607e8e169d1f133c745c409091d0a66100806106ca3a1c3c590070f86004c14c4e87801a003c7744e8585e60c0c1828d5f1aca090c1b287a185321e848de4e679fb241da727cd6b1e2e35a2722c4d31f05381610c8def8d4a24a649485fe9bcb005400b815d0f420a4a3f3c7e50fce3e747e9815d00260a4a6f1c07d05ee1e2a698cde31a6205ce0b98d629bc705dc6b14d9385ea41c46b04d4389d6480a698c16502ce1cda696c41b216d348e1e48cbe9a1b119c682c6731ae52e860208d0c967303cc83b437786ee358a3eac2f9057a1f5435d4a57a85a35a246bc0630f223f443f8801709210996338826511ad179e2f3850684cb000c007826494ab01fc2678070937b01d468149b7a0d6355a4dac9b502e6356a4dac1f3214635624d5d1d11ad1269602586cd1ada0c1440c43af875e0f3c7d4499b85d642ea4cbc55f1c36210a4c9c6071d0926166c88de4927b1a1c78b893c92fb4afc60b497992f22d241f48ba292f30f7c1ed8b3692e755cc1ef83db1671259e52a8a5707d229a24b1c96307b621441ef94b292c72e6c2c28953968e0fa45d04867878e219a4a6cbf3142204b457349418b9a536249ec68709ea11cc21086ae927717642614253806e094c3338458926f101c8534933903a32d247fc4d1249523de0828ff491e7075c477409581d60252477c05102a923a602c815491bf129c9e348d785fa01c2206c1fb1f3a3fb43db815d081a065a465c0f3212e141a45bc211024522b68178504912b06ac92c48918e46222e35e91e491033fe41b7886b802a1192433cfa704220eea430c2310c55217e118862c90a30f6c1ef8b349047047c0d747778eaa499225dc3b121e50aeea30835a825712ec2d8955e809745cc02588cb10d6224409582bb0eee218442f88511102513c411886710df174c11a948090c31ddc15d804b119621ac44a938f04c20d1c374865f085249244b347779122012c465886b0d2e02143bb8e4310dd1dde465886b0576218406a80cb005a22542ca8261068e0d3437481250cbe10a4924877690c3232c043909b009621ac4488081003a020c2eb8145280e07941e48235111621844568fbb11c921867dd8860915b232c43591611129222e445886722c223b215dcf9f0576232a448c31b119521ae465831b10d6007401788ad0516224448e804b116e409446248b787220acc15289b5010a020c20183fd268208741e9857d273e062c09288f6915b04ac7cf891d11de0f6c989897c87b3035c06583d90565222695182b29103012c096933890ff0c9480988378caa1bb23bbc23b0e6f062c3bb81828257232c0958f9f057745cc479412b810e0204016801d010604ac0928737106e055443f85cd03d6170c1e486fd1112012c45682bb2052237c2c088e485770aec44048ad8096350c44c95310d3610a433288909113007401681550b9a460c06c80d5290217f243fc12b024a222495188890256049443f834c910f174ca40487f906e222400e802d02560554685886304c245cc4c9483782560494025915b111220dc4c98697132e0d24191834d116e20fe12d883b87220a941594837a2b604ac0928889254620ae226866a8e6f04ac025802d003a1cdc415815522b625044cd86992a92265a415c73702560874092804b010e0214041823503b605140ec882b0b8614ac38083c1106e20fc691883a907f40a446b483b8096259c10e898512663eec77c8956906f012c4b388991a6221fc44584ff12791cde095812500961cdc11a81db028a2134415d1551126254a39bc12b024a0354065802d003a05548ab915b137a222439b823b0eb2173c737902911d11cde41d8937043a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0038d5f00e20ddc1818d670325001e681837d1f3a1dd43d18fd3000e02e41bb40078f5e41dc003829086fb0df4062837686fb00246ab810302b50dde0048d5702060ddc1838303060a0c046ba8d5f1aca35846b98671236a3f4c3d1876286ef00246ab87af0206009c016807101ce03a407e8d031ab607d40ad8ff51f3a000c3ba907686df401c6af41939a1a35d2031c3650521002601a80631aea064c340800900c635d41888d5f061a358412187af06de3414149436f8012018c6ba83111abe04646ac83131aca0c346b083a304861ebc72741938012018c6ba83111abe0c346b083131aca04646ac866d1f91018e0048301060635846af80630f82064c336876a8327018c3e080090606357c1808d61048626ac00480e5006a11ca031c1191ab200241828d65060235841d183031abe090c3d78ba0801300b41b780091dd2356a004c1931aea01c46b381191ab207cc2938d6906fa35ac004866d1e2d00261bb8d5f00c604646ac807b0f5e00b4013807106de039c074878f100e149c6b481931aea00246b286bb134a35ca293c1931aea00b4013807106de039c1bb8d5f0f5e03a41fdd27d1a050df61be8d69032635d426d8489005a009c038836f01ce03a40048d6506ee357c08c8d59023a1ebc081803508e619b41fd89291ae10df60c98d7506ee357c33b89b4832700b4013807106de039c07480091aca0ddc6af80630232356403d811d02361ebc01a8cc31bde35ac702837d0a4e1c0c35183f91ac20d841218fcf0f821f0c3f187ed0f160b0c0c988d686fb01c4004837d1ac938166618071023604740048d651bde35ac3368389136a35a26f7c6a106fa1c0a4dac02d004e01c41b780e701d20ddc6af87af09ae1d7c68143fb80c601ec0ff87bf01920d847f683fb073e46fa46bc6471c090df61be83f886df235c1bb8d5f0232356408e8817045635b46ba84e709d213946b48d710b8a35ac33b85a31a0603c46ad81751ade15a41b78c7891af00246b288d71ac60dcc4da48d7823235641bb8d5f099a01ec0f1c7af00c61e2c3b989bc80130ddc6af80630232356403d87af03fa002411581e3099a13d427b84f10f2235a46b88d6b0fe2168c82241e3801208ac08c8d5903fa0ddc6af807b023a046c3d780711986078c33683891ad23f246b08def0d4a35c46b584dd0b46235a7e4c7af04860e8c3b58e4f8f822e863f182c283c700b4013807101ce002411581191ab20ddc6af80350a4e2e840f18d6a974300d40048ba11f5235a411581191ab201ec3d781fd06ee357c031802d004e01c407385270f221fc42078071092239162d085fe9743002411581191ab201ec3d781fd06ee357c0318035005a009c03880e70a4e1e443f88d71174235ac2d18e058922103c3404ba19ab2078e03186a503c63582293c5271ae21374340cfa91ad1149e0388fa91ad213446b686c90a4e17f2115c027005a01c4074881701ce13ac6b64009804e00b40388d75001203a440b80e71ada13a434040099aea08ac00486818e9635c2004c681006a444c6b483771abe19dc03181191ab201ec3d781fd0f161dcc80480088d03137c26d8e4e845735d41bb8d5f00c60464013802d00e208ac26684e109aa35c46b68f710bf908ae6ba8d5903fa01ec3d780c91fda1edc3a58d712b1607f40818027005a01c407385ff0bfa168430082390336356c1ed822a86ef0ddc34046899a061d9c3378d728d03047408d803319860aa45d08d690d021a243814ba19986047408d8033055219fc6ba866d023235643d7845b1c0a3f2472281ff1ae213bc5d08d6a9f93137c40b8d6d09ca13a46b58d71081e168c89e84669c8b330c33f8d031aea137c336807b0ecd3816681802d004e01c407380e91986047408d8033055219fc6ba84df0cda04646ac807b0f5e1d9c016802703fe07cc6b890ef1ab50026233800920ee340a5d0cd6905520aac3368d5d1742340a686c0351f911ebe80387ae8cff19fca9047af9abe0bd46b082fb1aca39141db8d0d05fa35d403887af1ae2381429f85fe8f5f357c17a8d6105fa35d43528d6b05f6359472283b71ab20e7c0168d0d1a06009c8878d5b018e040c2d191bf0f561ebc3b987f109220024a424e459abe01c417d8d6505ea3a446b04d0d9abe0bec6b282f300e20fdc17e8d7509e235ac27a8d69081e13dc6b882f51ac20bec6b280c702060e7c1db8d59237e1eac8048d0c9b270bf46ba807109d6364a3e4c1731ab5179e33882fd05261f243fd85e68f430bf42b986770f41359e26a84df09b635b46b48d6b010e20624bdc307202d0dbe359845b0d1d09961b7846482df3f4c8da407182de35b440b807109a635c48aa8d0280e3340c0b78d6d102e401c6af807100f6000c0068d59041e08446ab8d6524b61d8a038c97b1ab605bc6b6881704ca401c6af81f122aa01c46b882fb0c0e01d43ba87b715130ff4115497b82de35b440b8265200e357c0f882070416340c6ac8d6500f60bec038481781e6340a132cd0304ca401c6af82fb051e3594897907284cb19b41328d6f12f6000c85b426584ca35a40f884771ace010c827807f213909968038d5f102e355c10a8d6505f605bc6b682091ab603d468184d10ebe19dc6ba816f1ada205c6ab82091ab603d41078d5900f607c48038d5f00c608546b282fb042e35c472286cb01c6) (ReplayFast.packedGroup 6 0x43da004c0071aae02e40748d031aca08048038008852f186c2844243848e34b20f1c5830b0a2f9a003c00700e234c40b5419b894a123a05cc0b91ae505ce59c816fa45a1dba05cc36f0172012c03886710ce635d46b48161860e433205ccd0302c2019c034806b1aae02e46af8d6902de05cc46383651aca358c1588d5d047e010483b876f0fbe3f940f182931aea031c8a0906b1ae105ce0b08d0300d2357c03380b906c205cc6ae82b11ac505be681816100d601a46af8067017234240b783610e4e0e1c1588d5d02e70a540208e6682df05840b9806b00d21a3c6818d6900ce355c8a08d7109ba05bc83541739a0601a46af80670172359417d819a82c30dbc14b8d75009601c40b0878701ce35840b9876b1fca0dda0b0c2fd0096340c03880e5099a05843af8d69103213cc2768d6d1ae235ac3668a550bce07fc10282431ab235946b083b721d208fc6ae41619a06058405c42978096340c03880c9060e35b4073881709ea13c46b48d6b20ca1fa43bc89bc85231344869422b84a20dec15441e39fca1f7c8e88017214d066e6ab8201136d058607887c88173012c40b8d6d00e205cc40c8d6901e2356c6ab80b90ade35bc0bf8d628173355c02588171ada01c40b988191ad202e405a80b702c235c484180691abe19cc6f287e708cd05866ab804b102e35b40388173103235a405c816f02c241ac03486731abd05be3f287e91f3a1de40b7921c82e7340c0788d5b02e6355c1818d5f060a35941b283071aea19c41808d610ed63f943b787c51f3a02d40ad816f800a01ca0b0c07101d2205c6b6804b12f635d440c80e71ad21394853840f1ad505660fc9134819304044bd40099fba357a003c035000e35a40648d590012133426e84d709a235c46b58d6d0b72128c28a91f6801305840cd8d71045605648038d5f000e35a40048d570f5e05bc6ad81f5062105be016802702de35d40cd953d1ae105be0b0819b1ae2001c6b490071abe08ac3d783fa82c305648038d5f000e35a40048d570f5e05840f18d750cee0a641828d6482c303940ac90071abe066c6b880071ad200246ab8103016a205c6b68291060e0c040b08d751ac21e8c33b816e83c705648038d5f0012355c3d7810306260c346b28d6104020d9483e4159a00e357c0cd8d71000e35a40048d5700e215bc6b78159102e08ac6b680e50c2e0a4418383010bee35d46b08677236a1a4c31d4159800e35a40048d570ade35bc8038d5f033635c40648d590206009c01681e303ea05646ad861b0a4e340c2848d751ad619dc207829719f635b440a87e51f3a3bfc6b1429781ca427a0f1c2971aca0c14344900703c6357a14bc0071ad200246ab90071abe0d9414b8d7506fa34143d790070f7e357a14bc297200e357c0038d690f5e19dc3df8689833635c40648d59004e00b4038807f1ad613bc2dc9564852f066c6b880c91ab201c4072829700fe35ac340c5b90bfd0a5e8038d5f0012355c03087af0f161f0c14b8d75061a3f3c6b04297800e35a43d78677052d18ee0648d59000e35a42d085b9250635aa293c4f7213d142627795c886ef1dbc4de422b804e00b403880e9102e039c2748d6c83370dbc1bb8d5b000e35a41158d750cee00246ab87af033603c4681419b840615cc0cd4377845635d41bb83050e9635921bbc0071ad208ac6ba86770012355c1018573019235643d7802706ee205c6b68e971ad61f9c802422b8012355c10180071ad215cc3d78103060e08ac7fc837d80fa01fc85d8d6086ef00246ab8203000e35a42b987af062334140cdcd25150e11aa064c19b1aea03246af80091aae07ec03d80071ad21ebc0818027005a01c4183822b0622039c0808d6d09a2537c7fa8d7106c20d948a08d648623066c6ba80091aae07ec03d80071ad201843d784cd09e213dc3c88d6b1ae21fa4207857308c9066e18880e5000e35a40648d5f0cee00246ab81fb020601c418083051ac235941218e8507460d943d0856f201e0df46b88d6f0f82205c7f18d6d0a12066a188c0071ad203246af86770012355c0818027005a01c41bb852701d2205c18880e71ada0d9427484e51aca35c46b590db20f1149e0038d6909be03246af80091aae07ec03d80610f5e1e3c7e991d10c76340a1bec0071ad2137c0048d5703f61ebc03d80c91abe19dc3df4377800e35a426f80c91abe19dc0048d5703f601ec3d783610f7e0c460038d690012355c0818027005a01c4074881701ce35b427484e51ae233b46b540c9800e35a40048d570206009c016803300e20ddc06480e9102e35b4181906d12f6420c15484e51aea35c41b08d6b1ae619bc67640c9831a0ddc1be80091aae07ec03d80071ad21ebc06486891ae9032603d80091aae07ec3d78061031a0ddc1be80c91f3a040c019831105520d840ad437d800e35a40048027005a00cc03884cd09be13746ba8d7106220aa4073833b024614fca3a4377831a001c6b48009004e00b4038837706220df426684d101ce04046b6437d8012001c0c68377062208ac33680091aae07ec03d80071ad21ebc3b38d0286ef190c9c4868b0dfa048a003c36f0012355c00383651aca0c141b0807107f10a460048d57004e00b4038912b0202359483683651abd064e897815c800f001c2798d710012355c266820309ce35b440b81030f5e13b46b5807f1fe9)) (q (ReplayFast.packedGroup 6 0x4ca601f9484a63b448c02195be9b5301f403c8da8a0df45fc8378d3ca62f174428d84c725f303e491c52d185962552964c5690ad6389a91cc4c72472130a83fc7470e82166c83f52bf856a4bea94ac4f123894a36164864f2a4d4a0e29b927d8b224bfc92852718936333a932c447090d497e14e82b2a4bb0cec84647bd8b2a1ef292dc2c90c9e0962925c5951375491e38b93caa463084c0d9522f89e2128a916c1912035486e15a9598a42300d40118154a4070ad47214ab58d8e333a4fbd2030f69278e55a89e3025a2cba4f2c9e513ed483613582790071480e7fd909c93cb0f6c1f489e4a3e70f6c3a886e5075147be1ea90f0a3d71bfc19d9416a29f088c8a751e58d4e1c0a17dc2fb05ee3aba8edccb1251a29321b8c37107e547460dd9298a39f0f6c80c51cb82363e9a8dfd2471d0218aa6b5cd6b0b8546f608f81b4a36b0fa481151ad87d23eba8c1c139029200e285bc1f3216d38660f98e18a303010c6b14d438432350a031c2fb00c523fe07a88fe892f125ca85517f89ae47ca747c4a71d1d405e2ca9016902f148c40b517b89a2448a14ac101052945e62ea946ea2df0e5c9085157ab5256ba8aac03d2ae144f62cd959ca26b0c14a544f3f89ca3cfa6fcc5691bf126fe0dd89be804b00c40124e798b9239e2692c1d71a4934c60e58d30a25f01e49ca41b7841e06da07dc0fb2b7917ee27785faa25b0f24a8951219f7a5392881c33b299d43fe391868ca1ef174ca8750eb8bae4c5a862c01f2189009600e8024a10f174484350db8bb250d2869c3392781434635486af09ea49c2866c0f71a1d42ee07b922e849b015c12650b781da579284ec1fb2ad10dfe1bf82668f1f0184100878ea12f019c041820f1ee1424610890d6a1071be492e46c38d8611c49ac507d8eb24daa3bdc77b24ad41e62c08c429c1314bc68b8e090b4d41ce30585a709f2122449d506b9de20eb2832c7070e91413e24390e30909412e1ca934aa08b0f3c79c50418a6e47b2817c59f0eed405e0a4844f0ac140468d8911f0abd403e21f855ca01b164470d5007824a510a802c3db26253fe635a86ce9fdf16741ce873a9fdb08440d9486d8b3a1dda1b5c36b10263d8a235c70910d90a3e3ac85d126dd070e09681c282bf03ac01e90770ede1e6c3ef807900be080c26e921d0ae63fbc00a815f051e11aa7eec38f2642051c7db4fd7811e0b7a7e9c3c90b9a069ca03434182360d027e7c6411f9311243324f838d5e1aa418686c88f831ad43e04eff8baa1572778c07d20213a2e16882589d0b0fcc78543a39d5e0e8c7594e678a8a1bb2732cfbd1d2a393e30283fe9c73296c54d937115311e1602484350f0a024a719d5c70cb9381631a86e11bef45b43554def8a121bf45414de586ea1a326c9c5d703de07941e4951a9aeb14d4357467f854a1a1433f8e33068101be268806e9ae707d41144d718db21d226b7c6ff06760ce4a0b4d6d889219aa6b5c1af036a084c2de44db89b63a2a6b4c0f7015d359e26e86050ad21194ae285868873196403991eb0871359627284a29ac7269c80694849ac3423c7eb90d88f2b041c3ca47d789b21f5a6afc1eb00a207a26aec05700a607b2694c07f1a51356e06580d504750aee1cb85cf0296157c38085390a760aea6acc3c70596576c93b931c9aaf044c0d84d318226081c0d84d2581ee343602880aa9a0b14fc29e82749a071c2ca64870299f7415c5a14ced8d5e0bc427891c6998717cc4a04c97806e0b4c186923e97430b2c1e382f0950f1d647bb486d8eb221b2141c14d0505295eabd8e430c46476a52ad54527663a248c89402937b059c19b92d0936f1af40be49b58d8244824d5c4552461269639f84ca92f70cbc1c7814706b524a61e781e891af3c3c77883a31cc9231e8798d5085330f2c13b83e685070a0c14c4817847218c240acab3155213fc5454807810e13bc87547ed8a2a3e323f3cc790bca32523e4cc7b192d1f1e35a93de8f8b1be438083848f831a54367424380d2090a3dfc70b2a851ef6223956c8f5f113483185608f471e5c098463b879218ea3d0c323266637ca1b6c36d0ad63eba3b5c10b20951d9e2c093288ec710a4997475fa7ae5662349c1351c411a26a4b81808c773b4ca4a94ff27f5179e10c85fc8a4f0b2c357450989361aba247c0cd27fa03fc7a884c687f71cfc26184c906fb03ec054437b840e4be49008113279d0d161e4870906890dde63e874c86eb1bfc37b838286df0c4c8814311822638e217ec73f2a010bd61089514852b0c1c36d831e818f03d46fb40c380aa53ba05cc6c909e21aba038c0810792028ca894009892a333a003c36f1ac6002417a8d6105f6359417e8d75017203346c98d6d000e355c68180711ab6031c06180e90562357402090510eea1de43db87fb052a45048488d711ab2181c80090b31f06473a14ac0091ae6340c05c80e905623574828876f1fca0bec6b280c701a6330c1b0837506e20a543de866d14ad01c607e80b880130c4400480c5000e355c05c80e901a2340c03881011ace35b46ba84d3200e35c46af914122590c4600480c5000e355c05c80e91a060d8480387c71abd0a6619892948013002414c80071aae02e407480d11a0601c403e807b017a000c0068d611ab241dc1db876f0f3643fc0ad4299800e355c05c80fd1ab607d40748d0300be) (q (ReplayFast.packedGroup 6 0x25d605382f092d33a3439749658d9a12ba4afc125043a02240f24959a34245da38ec52d0e39252621792d292570f1ca8049258dfe0cdc8a086aa8133006c54181ad1db6126c1db8d750d5a44a428f80992429247e16593b70a4d2466a7c890781f20c7a468c8cd076e2a0a466c49b0a121ab43239114915f3b6c93d86fd115d230627b85fc915f172c24d85092ac21702454c01b23fa3e2c01c48a587923d1244dc5350e05225e11e90b88a6b006c29a4893826e223600d9486910f172c3a44877803609b4a30864d289d212600d808111de00e47b4883388863bfa09dc01b029a04ea2ccc75926991406203843487370a14a6641298a023f8206fc70124a103762e48f9681b70f2490440cd8b42128a035c5a1032d01a613f8df280cf3d0c76786731e6900ae0f490a103c9006e06e83910035009e7978e2c803701a401580dd00ce009c00d80cd01b6037c0358397244e4a5c226839b02aa40cc7b5406b81be036c034802b01ba0e74035896512b225a434d812880d703741cb839d00ce16540c1812500d6459c424406b824a01ac241855b0aae166444b93a3138916668b2889b0d3622321cdc067004e006c4b4859f073605540c14129a2ce25a206dc0cd00d200ac449812912d21c5406e802700360e5c0aa8e2901b504a606e83970b2a01ac242852102510336066886f10ed0336066806901ba16641ce89688b33019c2ca81450306037e10e84030b310336034802b01be03340358067244e20cc38a89650e5e1a6c34c89592a8e257a441c5951b26386a419c595028a50cc0c1823512e901a62cc936d106601a4443887781ba0e5c094406981ba0e5c034802b106604a406e839d00ce166c11a8183024a4ad4424d165113501a6034922101b901a601587150b32260c424897f07be01ac034916d0d1d21260158715230d20ce0158849106603741cb92ad110521264248e750055215605a9076909300ac449884901ba0e5c956889a904b3f6c84e40db81b6033403580671a32060a015c02b0b3603740358855104a22bc44988d1114a233424193d10d3623041cb844d10ee4acc45448a580d6522a449c39d01b9215645780dd10aa00ac2cd8067046a060c0a288a90a5a4f62015c8af005603741ce8fbb11a121561ce88d0844b050c90040dd91260374112802b10aa3eec4a4485581b603340338595228606240a2823a844b166403480670b36062410e88a510aa241c48c859b2286049411249198b36450c0a58882920f2154449894890ab019c2cd8189046a01ac483891910aa54d248cc06b00ce387c71185691c49241e0358ce9090921562cc821d07fe01a4035856f0ad634dc75b8f1919d23c54079921681bb224c42a806712d216540c4821d130e21542cc80dd120e2342449c5991126019c092936d0301244e0fc82289127166442a889300ce4db40c448938afa224c4c3859b138200aa483c06900ce22966ff838081bb166406e80db06c20f7c1fc88a492031c041ac48a580ce229470e856f1e1521568f18854914b01ac03480671149215642a80db019a019c2cf94e30ef5229687c8e2690ab377c094459990aa24942cc891f01ba0334480825b063e09ec93f89188b332154492859901ba0334035806900ce3424480831f2a8e09dc48c890712564bd49bd88a4920f51dc094485590aa247c034806b245524062cc891290ab241c480859900d23d6434b82b31232096c18d8ee510a93d662cc890700d601a474d4ee585b20ad44aa4907920216640348067120e0f4c1c088a528e601ac36d84849c8f173c723490792021b6c36c934e920324ac2cc8ddf2aad236e2268d468b33166446d89068b332404a8985991d2a24aa71ec5731c7938ae7978e2a8b331b2c06f80dd00d601a4a3b8599123e1b2435a8f4f1dca19cc7ac490192020e744954901aa2615f4483806b0b022404a8a869b0906113448c5515a7a2241aa89c907124a01ac46d85210b3612127a9c3c5150d236e01585e51ea6236a6c0c5cf1b01543e38091fd2a170b441e0541980b25062a80c2cb1dbe0efc37f8337043242c46fd54698a6e3dba8a1c067030d41a635486af061a450a39ac44d0b261cd439f9068a72b175c2b252a58dee3aaa3d7c5950f5d2a56a348a950b022a3a514ca330bd228a2581c083254922065819395161d099639e87430c510046440801104c9362603c807f1b11400e03d9002a9f716d427794e8a0e341c40ae54e581aa3e7c1fb446989be11a2a6fc3c7077553665ff85e91811533e2c794b38b9e1592a40cf690ac53cf6203900a9e5f3cf42b9856b1e5d3cf6798856f1e794e262379388a017019426f900aa8df06cc0914be98a622fa2870c08721c23f72a27c70323fb14fc8fe5443846a174c49451fd8a7a00e2870c42323f93a76105823a9d3301140df90e09d073a7474c86771d0550f6319820d0c5150d63209417956a3e0aa08c52108f9503629384f11bf5500e7b68cb1192215fc63953fb9952179464453cf81a6033c2fe53c78c9e0b243554007a0ee455401f8006a3130f2c8c453c1835a4ec629f8122a4e7021493950b580f642d29cfc56b2139208e10883b510454e562f48b04a71f19343279182a2671c248994f29826a079274dcf291d363b029acc49f26b14dbe1f993f31fe14dae5588ab30d2a2aba9acc5c70be21702997c20902d5) (ReplayFast.packedGroup 6 0x121a441c1130369206e2f4915082730dfc40d813906ff0e3c34b869b110632347dd8cac8457012c150829d045600e421f837f090528fe27b830701cd220e441872700960a94a2f83911e8a0acc6f28f3522da3e1418f80cf020228fc38485950e6e121c2ab824c947f0e3c34d8a3f19062c6c9598c64947f0e3c34d8a3f18aa4ae45854a3f871e1a6c39594031c91220e152838f0d360e444418a3f269e28ba441c727054a0e447a2804b28be0acc8b68de5249e0c7c7c280cf17a605144414bd397a60e3a5eacc0f1f762ff25e9c72b0d36500c74a48c7846a0622444c39100963d141598d2d0072099c241438f91120e3c644804b118e2c8415d8bd2963f193435448c7871e2c7c40b8889118e291460a8c9d191217a48a88bd50722012c9598c6b27721be437b953f22d210fc8af829d056653e4135831e963f22246448b1f17a74ad46354b1f91120e3c9b4872b0722166c4638a45009626ec8c58d95175a10fc8af829d0566096c1358fd71559290e09f803891131a649b48c87118e290c34c8c13071e012c2cd839126de326c2f4915117a64ec458f92b318d24ee437c9251111245a29dcc3910b36012c4de93b705420a746ff8487089e10fc6c9915f24a14ede9c29266a7630aec95a8c68a6df0e441c7859b0d32012c9b7858118d20aec8c58d95163e2226092843f22be0a74444536f87220e3c2cd869900964dbc58f82bb18d214b42a781252402062c5e9821d25314dbe34c92b318d24ee48c551af8a6217a48d7413982724dba9c7c43f22bd4da61c7936926df517c152872700960e447a282b322da379418f8817a8ea205a6f2c7271bc94da6463838f0273517c152872700960e442cd82b302723d1479a916d24a6062c7c28de5860a0c1c6f24f45867654ca09cc7090a6e462c09c824c918f231c1c78f4519120e3c11a83910b36062c0928145258631aa7a2c699190e1a647a252ed881e402a7a2c2350722166c0c58125028a4b0c63448c7871e206e1c88235054a1c9c025945f0b36062c0c482b3028204d40b38f45221e00e4813951d0d1a092418992ed08e2206440d80e70c56069ca3a438f871e31fc4638ca926d2318434c8ca7054a0e4482091ed1926512ca5a5369871e5152153c2a72a3932ce0d293b0871f32cc1c7534f8e4e4cdc9f486b307a63792659c69919664d32583cfbb160d32ce1c882a51966231c9a794b51d2a15f42c285831c3631429a7c8c725db0a94025945f056643cc182913520720c7c9278f2922d932ce1c888c719661a6497683d3266e321a976c33701b6553c64d818d2076321a659d34b07a60ff499b8bf8918f231c6598ca90d32329c1c88c0b270a4d2a659c8c725da4d3c65987110e62160c644534f87224d2c1e99368a5db1a649a68391118e517c9a583ef07da1c9c19b82a5070e012c0b282b30c8e45b4a8e92fd1f0a206497687090b2a1c0c39b8557090d405e37e859522ee405c0c381650a69283614e826d056527fe13e897a918f27fc6548699194e0a9439386470d1a1b143638bcb0096231c9a749ffa6de27fc50683db266e28aa9b7d36f1f762efa9b7cfbb25362fe29b4d33719114d3e58b901304b6519a463c32f071a0e1c4638382a69b3eec643438f9f763222138c3cb065e507c1c7827106ad4c861e3954aa5e71284293428386620a0c76f81a319d14b6627c904ca52f0fa4a9d52098e364822939c715279548261ff821d241149162c887590b9e18b2913c7590a3648862e88632a41b12843545209a88a18b28fec3cf014e17640f550f187d23ebc2ee90f1031a250a8f5c23503d1478e2e887bea3931b1436380e69f0f1b148e484ed199d3c4e0b2946e8577164415d4f11862a0c640734db981a23e1a6dacdb91e2212a42538db49e233c442568db69b7336e478f84ab1e25469e01082d2a343177c30750f78daa47d2806c18b030e08b40b54975879e25d2090c21127f100ae2eb90f7201a05142c88235272a18cc3168055097e0484015401b8036543a8cfc01b2901464600d92729607006c58151878036513a8c1c01b23f9438600d90e0a2ef006c9c7424d803609328b6c01b2419457e00d9182a0ff006c83f514380364dba868c01b21a144b600d91eaa123006c8484fdd80363f72895c01b2b4144a600d93688577006c15d4d6f803635ba682c01b1a09201e00d8806a22b006c8d3510f80364912681c01b1a0526d600d89b480e3006c0384fff80363ffa061c01b018534b600d8d2c9ea3006c7a840c9803603221b7c01b06dd43be00d95e0a1d7006caef50d7803652b285cc01b2bb93a2600d8e88a143006c8af509380364ffa839c01b2b453a5e00d8e96a067006c9904fdb803654f252ac01b14a93e5e00d912c9f17006c96c4f718036535a7b4c01b29dd3d6600d94be9ea7006ca644f45803653127a1c01b25e53cd600d94609e5f006c9f94f1980364fda78ac01b21d53c2e00d91909d9f006c8cf478780361e1a746c01b21dd38a600d90d69c4f006c8874d1f8036347a11bc01b046d34be00d8d2e9c47006c8944e1f803644aa70ec01b212509c600d827084eb006c13a40e78036039a6ffc01b1ee100e600d80389b27006c7b44d758e163d4a69bc331072e248268cd36d1c4133a629a8dfa8cfb19f42e049c58b0a3d9a4c3cd17085241ca4c1c18d056a35324bfc2611c65)))) (q (q (ReplayFast.packedGroup 6 0x512e09c8b6b0d362d9aa10cf6d0d364b32a0fc21121614ffe2ca8486a51f1a3c947868d08ea524a8afcd93201f16542af8595201e457a9fcd30b26dd4fde0d18038a7e7067c16780e6a7d316045b853d9890a121c2378458978306ac5e053c183564f042e0870129fd4f060d585c287370f2c1cd53819f762d0a97bd3a3162d4b3697b93808fcf1f9c2f192cca7731a5c4b953b7867e4f029d8c84306b14036227843f1ea50d760a2859523da14ec80641e78be644a20a6c14d04fa09b49d8414d879a079c1af814d1ea504ee09d835ca7630f3409d8f5306b14da61cb9368a71f4e3c38a9391977e1cc29c7cb4725fa2d029b4c14b0b2a062c0c3820904753d2e0a58f4aa69b2b047dd8abca5bb3eec52d52d9970a3eec5b95135a8e62c92896c70f0e6215f424350eb9c9e3a52865d3691fd1393e8f083df1c9d418e7dd8b769c034a749324cb38b8e35aa63cd1830352344a612d10f0d192a46069831e9447027c2634889823a0e12361c05300ae07ba2bccf8b03dd04e68758579027237cc13f86c30d32288c4448afc9447432c3618699027237cc13f8579256a2c22361c1391be609fc361857925ba2bfa463d079161515e64638a230d321b0c09c86411a8e4a4c4448c53089230942bc8c630b360e440258a5502ca0624a95913507da3e122bcc5790bca45f2463ca2321961c3c09c8d47085237cc12d93b30d32012c52a912d152215f42bc8581253e32041c88165118e28b2548ce0102ca345c2a98c79024a04b46598a2c944704e46a384290c824a4c361804b21964d34548839114aa11240b28c272842166c0c48231046a418c96c8a22a69b04e46f9825b0d86012c9a68e950afa160452a839102ca062411a929f145d4d3609c8df304b61b0c7b68f66a68309fc1f352eb84de00e2932d3b3050200e28e9cd9323a546ce6ff84809037034407285288d8704e440d87590a42411c0258d6f14760c7452a872723fe1b0c15282b12366039a8fdc3cd2979474e8af953ea36705a41c350eb8272012c52a80352a92113479590ce9037206c09c804b14aa0e440b281351e56061a40dd0cb0272190440d8e950afa413c0719062903704e40258a551a8e0e440b2847b10360622615c5851855438e56883db15bd432e09c88898096295400f93b31ade1c1c8cc8727054a477423b8888a0c7012c827848501a64ec281fc04b1e163a2433250178d7e4712791cfa90dbd3a760b383ef0701329e5d8858317652efe0f18bf70b022faa553c21121952a9622990632b19206ea95831d1d39147e322915e8a1f147c28780e68457034c071823a827304e4115881b147714843ac859b090a121c87184f50dbd1c4620d8267090115e62c1858518a508ae55385791816405c3888709103604e41c88595028a4f9c8f683170316061c22786f90a7608aca5a93b729511c465538579181628ec80b8709103604e402583910b2a0c5c9328c390e220cdc5df8ca7053a386c2fa8f23154a061c0b281670456493c2278486954b30e46988d251dbe36f40478aa49e4716541c887090312062c0b281490455386e2ca8fe9271e3652653c2b30636096c7eb8aa4977f012c2ee9391177e324a388cbcb07b63ef42ee93911d02324a2bcd01700960e442bc8711194e0514791857d1c364e5437c8539089e4edc14e8f589e47405c6538391154e165482085f526163c8a653c579194e2a9c9a0937f23a52efe4a18e791fd236540d58f170942493c8d947118af20e4480b8aa702721c440a28e950afa160c7f48bbf0bea4c2c1ed8f0d062e52a40c547118af22a9c74a858323a64a6c5df45798722405c6538711154e16545fc85830af1405e5539457154e329c9759340994f2a9c40d934d194d303621f8f589783460c2e24aa78272206c5e08391062e1a5c0258e950afa303481f8c810b02318c9dc8fad16323ef48fd83d30d662a9c64a8f5d0912405c3544aa79fd214dc2e48d950292519421f90eb154d4ee6640804b0bba17a464a89431cf206ac78b924f090940fe19b85830b0a314c732937f07a628b406d954f23da31e40c6852b207d499628b9264a7633c5c86845798bca4b04305821d09f206242bc8484978304e41c883170d2e206c74a857d181a2f04640858118c61c249d88bcd22a217742f48e8119292f061c8857d02720c5c34b881b0b0616145e08c5307b61c247d88a2d276305149f393b123d93036606858317f54ec60c3818b089e1be4380853b045652a41c14e819fd2250c2e4957f0f523a040c4536fa722324a2b1c55f08f6158a9b4c5370b924d966b581130b854d3e02a81eea50754fc2b185c90be9493e289852501cd446e2de87430e0539268d984809bcb0fb41f780e699370e0c1c383ed1aa1290e0a98a42991b1754221cc8d0abe1574221915e991b175429c8d9322be11542b24c898426170a637c9f90bd227ea634c75926c92f4ea82855e964b1d64025851b20fa44ac913457988b6055c2bc481b82720e3e152872711150dfe88d82de857708640734139871e1a6c09c8697183232341bf804b17a631bc15d8b2510362f646348ca127721bdc2f4930d1eba321e359954c98d30e442cd85cf0096462c29b8d95087e457c14e82b304b6518a40dc6970d363234941881b19412f4e1c786970d3604e4646852d0b020dfc395859b0a9a45d42148bad0a2a) (q (ReplayFast.packedGroup 6 0x19347358c4f193a354c58b846f090610a432f86e12a912c5e6a98cb92616198493f881c93671c2c58b903311a626cc47d91b513152c5e01a8ead036a31f42fa8c831cda35046e3817b02e203ac01e8e931c5a445c8f090b292cf258c13e826d237a34fc8de896304fa09b401a864d1cd61c2c480896304da09fc13e91bd12ce327458b92cd2291327632684a1193a54ec354830d2a612c5e385890112c609b413f827d237a259c12d9149162e11bc2418429228e198258bcfc30d36517c9f48e4f162d46f64b18967120209f413f826d0e1615f438791492066012c39651498e1e00d4326872d1d5a176c8a394cb1ed210747638480a28f54f4a904ead8c9a00c42509183193a1ca483449679202258c13f827d04da096c4f28f2b12ce34fe8198d5b2a5d259e4b380350c9a34fc735d4cb1ed2371620e84829a7f25e469f89732772265269fc46f27b2120c27c8429209a198432f869b0dce55142a68c26993b191c250956496ab1abca8286a892c70d5c19995a112c6313c1ab86ff0df61c041af81472a65258e480839b2b3a0d5c37f86fb06421c041af8147024a55dcac880b1237a258c5aa8ca92842459a5aac3f31d5a39ac6e28d3f008e017c03980eb0ede1e6c5aa8c9d0e1e3ef43a784e10d7242d25aad5a32586154c8a4909d085e451c5aa55a39ed653224b1c9631d2956761ab835f028e15f4ace55a185660c5ca7b8e430551567637f86fb0e023a546279533aa6656463859069010e5636250941aab0b19ac7b49068aaef1c2ca8a9068990731f42fa8e6d1c06371c0df8a31262628e2480c14b14fe09b42ca83590dfe1bec380870b1202320c83455738b8e4cc2ab8d47b0e9d55b64bc8c4f246e25ca4c2c98513c955ae37e95e91b254ee64bc93b9189d52be29a86bd295d55a65ca91e118350c0e181831e81bf037c1ac55658d5e2ad4169556181ca2a42996c3311ea6325c99654cba9961aa26b5c4a11ad5555e07080cf063d55360d88ff0aa974e642a7532d8dfe50ac7a94c4ba80631cc65b932d18950dee1bd92db0311552663e8750aa8b30f42c28c26aa870cc41dd83bd059e428c1bd8188aa833d5c3e4553d8f921a6c9fc553b8c9a50ac357950f083a105c40d847eaa6b3e64af4553398fa5482a98c2d32a1d32ce2508cb2aa4f0aac1c05521a8f61d42a8ec0e71bfe11c42424f998c9a53bc7cc86c8a85712643574f49a85616fa782c46f0836120a773cd650c4611f264ecc6b2292327265cccb9194a491c6584e7798963d2465b8e3f885e31ca3cfcf411c7e3b9c73b879f1e094dbe29493d8a6171a5434d8a4b172a328c9168bda9eaf3d5c3f3869526153d5e3f3869526dd3d266398d1719493b862378421295d38de78b8417093a14a423e4dd9893244426a9ca47193e2f5c9168b9082bf3b846a98dd91c6e3d240af8f568327042c0c95487a1ce1aba641d487010e105c7a98c82920324042b0551b8baa1322a8ac0870932506a78ed5150ce219cc78e55159d6e19bc76155138d4a1264aeb550f81721aaaa82c30d05a55406a778f81017219347cc54ef8d561ab404385349c4b3edca7743659e1a38941b28ebea9df55040c354e5866a05aa87cc70b1f3e0cc48c350278e4e409a688d0f91a2131ee64585e9193d1f2663d87c89907290c1ac47c9990617a43e454e381fe14a2920c7232481535e8a28e7d28ea18aaa08d4d717d94a462e787590a424a44a08943d1f89535e2c08bf8a99b08dc6af51d1a39e47448144e679cce1cb2863c35706b61d040a387ed218e421aa64cb4113ce2cbc5b18191075150a612d91a2a7db4fb439753b1885212d29c9cca90e6539462c88aa4984317749c94129885a04a2464c8c908a6574c143919e8f071e0c9d84c1f983e30821cdc3971ca20e6caf14be9a8522fa2015c741079200aa744c14f027a3a22a62d1f51ed252e29fac303055147ee07a93eaa3971c2c8fd515b88a619aa3e8c0eb0fa1224e198889285073e7c1414a0d871a283274cc0ef1d313a1e05f8e8684a7091c129406f81e201ba70dd15b1c3522962e688a4923f0f1c48f5179860a3e1224bc5cb092d362603d8d8886f30de48e550ef8a7245e21b6c71906d933b667686aa891f02742474439808210e2694c0651a511036085840c9fb3137c7ec50b9810243ba3e8c0490fa13a1e05e8e86818f07e406342538042094a4cbd51b132d363e6c790b8a127172cac84ee3a7ea3b8a50ed3f52125286650e8585143152fe21e87eca97b109c37c8690a95b106ca54c05908b1524e1ef8f0ea917035ca72548784fa01641af4be997d22f9aa0dc3971ea6506a9b4c59528de03f49b45481889e10fc5218d932a7d51de14f82b284b30a7c12c547399523a52a37c3970315506e8198033111911262cd85150891394613f8e51072e0d6c09b8a54a0c7418c5c44e518dfe0ccc19a8f0b28350bae1758e50a7d3305434b8c189f4f0624a2b8fa691270e5c1e28893240132b6214947c948b291434c958484b30b1c12c44498892121a654cca927d22d92654c58528dd2c5e654869719592916524869714892c1e5838b16a6cf166c0c54af795ee4d9c57c4af78b0a2bdaa37c58316c1519e09c8b8f0d2e2e4a9b3c58526cd51865c4858316ed517e09c944b0b0a2e22a2bc18b02220622a05c04b0df2502c6c9545586462ceaa27c29f22bd) (ReplayFast.packedGroup 6 0x105c0af86190902193401b881b2a6118669c4893e82bf011c0af85530c32053404280d709ea449cabd8fa88c33011c0af8553006e108430c831b299518660af804722de11bc15b4553810e10740a645498aa615242a645a5992e50aa291cf8301ca54c2213c0d101a61b2220fc5350d46035c7cc415f82be011c49f86ff0df61c048b7870b20d1104e32694ca87f71924a5e43d9860e0c7a15bc30715221b220afc04722de021c0a6841701bf0a5424040b199f60fa482b8b9c808f1c2c58b80471f3e34dc44980b1056e037c20a83fb1eee011c7cf8893016248fc06f8047066213d40af94ff0bf9057e0238f9f1126037c20f82b7016256240238d37056e02c47cf889301be1c2c58b8331006a099c34184f502be107caa680e10d921ddca57415f882a48041ec8fcb08f2131206fc2b70162011c7cf8893006a0cc406f85d102be55340b5853d0b7a104c213923f228246441dd442784720622209c0b101be174415b80471f3e224c01a833102be553429e85bd0e1618643a4415f808e3e7c44980df0162480469b8fcb297d037e15b80b1008e3e7c44980371a6e0cc458b83d929fe2f040af80de87b300d4198954d0b9614f42de85fd09ee48fa0afc047240215f415b80b1024a3e7c44980371f5a0cc458b94ff178248fc32686b302be1be438684270852154c626874c82bf011c7cf88931a6e193415b8fad162e00dc19894ff178248042be81250e161c0c29589671d2a153c633815f0bc6317a15bc0b1162e5452058c0471f3e224c198870b0162377c15b8b17008e3e6c0588ddf07b21ca42cd8f9f112600d469b83310e1621dc06f954c87b3011c058859b1f3e224c69b83310e1619247828483090a105c2918365852a1a3a058c0471a6e259c0238f9f11260cc438580b1056f107c77040b18162011c7cf889306621c2c15b87292376106c24086db163d0ade02380b11f361af49ab40b1808e34dc4b380471a6e509c0238f9f11260cc4058870b0e521c42058c0471a6e259c0238f9f1126192469b83d90162128414a86a88163011c7cf8893162e0f642d0846f284a3eb469b9201024a3e6c202833127b212042be81710852105c05883650cda555c15594590d1e0eec186831f01d24f3c15b43658aa6512c5b642b786ca0adc20984910fde40243b9846700ea3442291c6850d51057e9cd8bf28163011c7d68d37284a48040928f9f112611bc24084291f3600dc58b864907b243e438693d90afa1cb40b880b10662555c15594590d1e0eec186831f279e057c2a98c6718e613fc61443d9808e3e7c4498d37006a0cc4aab954c81bf550c1058fa6808f037c49086ff2526011a13bc59f2875011e06f804727b62484199827712c5011e06f82770e160f644908047150e478c58b85a50a46506a023c0df04ee2484199804712c50d6620e846d1f05011e06f892104ee29fc8c4812507b2166c4918b1728360d641f9866d271211bcaea95131b6634d47538f071e12011c4704359864225e41ac93b910150d665cd8c4f271211bc359848308520d642c0905719f637b45ce43d981be0c6c58b80df07b2248ca0d89210a4710f437f87012a2a109c236846f1f050f6606f831b162e037c491941b2312049413b8a7f12421bfc380875b0f7e176c25086a907b23e0c07184f70f0617121ecc6a90d661b142378319084e4dbc214857d2ae20d662a98b9a81bf1e7c06f835914750d7e2cd852127b10d663cf80df06af1af42cc40df8f3e037c58b951522d62404a0d826d0c9a2d5206fcb170e16037c13f835f06ae04dc38086fb0dfe0cccac240df8f3e377c06f8b1707b225e43cf85230a8a0d64025941b006e2e4a2a2cbd7196e305ca4d8cb48a470fcc58b80b107b225e406f8d5306b22eb45228db3011e2ab49538aaa86b3459c5c692a7171d037e3cf80df07e62c5c1ec870b0b364f64291830304da34fc1ac8125026e15145c9804b118a524c48e45458c8e15147128e2d08524c8c2a84545976a287c62d922d16cd0f661ec8b170f3e037c6ef888304b609b42a28b93010a00b406b95349727506c8c18035196515162a2930b175a3174217865f0c6e29265248bd9194248b45c94c5dab4e31ca2a2c6610cba265437086e9103a1cb42a28c9c91070f644d983568a8b15142178883135220748b38b5a91071c3c40e871f16bd202e627897317361c3c31b8e67232d037e2c880de87b31e7c64180df1f1e2c5c38593d90a460c0c13688831d5a1164a0d84831016437c1ec48838f3e320c58b80df27b2148c1818d3f06b204dc092826d04b63e3c323870b1106389471684291ed2198432f86e70dd215441f98b9b2992317462f8bbb245a289262ec69b1e12397c7de85a318b938b637c8483071253dcacc4b9b97360f6c1ef8b2e9c4b1c0c78285409a7f0d4ca3782311c490c0e18182b299734e642a84c9da2ce532206fc14b01bd320e2cd879e962f09f488e49b38666258a4b3d3db0b3e1ddcaab92570ef608ac07f904e92c74fd4159490186be0d5c0a387010df61bfcabb479f8f3e4f6c2cf87390eee1bec37b955706ae495c1368db92a611e7e480896304fa09b41f9951516aa1bf437f864d0c8e0d6481981372126220c04280d501ae012c6ad914d29de405415481890f3e3cac63e490192c64d74480827f04fa09b412d83f312ce313c4d98d3f006a))) (q (ReplayFast.packedGroup 6 0x270c4a389b91292271a2a4ce770a9249fc49945498cc21524ad68c5c806309f484a8459006217e250fcd650dbd26ce22780dc92cf1aac356864d0945254eaec8051174124fe5068038927b522c8c1879e8247420c0918fed0701248e7638d7109023c5c354437584fa09b415584bb06aa04dca8a880b2996522c1ba44bb9ef23edc3a38851101605947a2864307021bdc25d8211210224064da86aa919b37941de489587de2252209d09508b23d442094687865e0e1c824868690a3021c06585172471202e29a85a500711e7e980951f0b7d0e6e1cd95e88eef53bc0428535241a00e2396c1390e5d1c467fe8fb68d0f0cbc1c18f9b206d192613689ff283600e41aa8165231d11f66ff847c8c5f0a8c314c1391f8517e613691831ad63cd219ac335063d15560b281868a4713dc7c144218d6a1b421fcc37d09850e6e37e953686bf126c1368b5513fe0cbc385887723060594a948edb2ab62332166d1ef059a3d8a1adcca70b0216145de434fa7d21a6c34c8c12866721444a942cd856a06346f7411d878204746ab42bf888e47a2151c3970039094e05394be82a7023c16d41438e8218ba09fc3bb07f204761dd82110781011e3ad823703d500be08082bf282a0c7a00ec01d04fe47fc1ad401d808e1d1c0a9802f023a41fc00e8deb06be28ea08ec0470e8e00bc1e283f307960f344b3842104a6145c752831d2472021c278811d0286112c21e932d09360a8c155813f209e17d42be8e9518fa3b2c7a08f310ce655a2151c02f008e3a943a381530e160b3409b8541295d094e01780470e8204741e683cb12ce1d1c0a983c504a60d54136827d069e43a419987290736132c84a82a287370c7436f86ab0d5a53bc289839b0dfa19340b183030945132e14a813f0901094e1668963056604dc0a38f6104a653bc14a893d09010476023811d005d108602383cd0796259c01783c52ada04761e583c5023a09b4a3b439b862e1e1c36d8fff0d590d6e9d9896286a3165c8424333a29a356c0c043038352048a166c9b306b50a8e3858d2d06b5050e28b84cb063a40b4054802112c504fe78b8fa9006e1084a65411da9ee390a017c047078a0f3409f859b0546061c3d4818b04621d1c0a98143073600bc1e58741066609b413e90c9044a425408e85151f262a0c31484950bfd0a8e023813f066a050c01783cb00b204dc34288e0827f011c1e583cd027e0d541668047078a0f341e5839b12ce050c3a3813f2ada0d3c13e826d06aa0fcc3bb413f808e0f141e58143005e0ccc02c81370d0a04fa0a9c14b0b2a062c0c382092021050e1cd802f008e0f141e583cd0e8e1d040a1859b02a60cd4181835504fa062c0c382310f524534a8e80e5054643a41ec868f082a11d422c86291bde17fa19ac59b0e8e1d04acd4143808e0cd41aa83cd0796050c166c7110315050e02383cd059a0f141e583350f3e0e6c13e802f082e116424d826d1ea21c2c1a7864706aa1d0492083430afa050c1a88db921ce24021a8c5f507e606043d4811d0c921c0c63e870d2a7a1cb219ac047005e0f2c1e28303056603440678f85053e0c2419a835b29ca060219ac0cb00b204dc8dc910f0d5d0b360a59368844b3d44342852282a700bc21f9125201a5204136835b28ee290a017c04707960f340178ddf12cd04fe15b86ab061243a4159402f808e0f141e58225005e0d541a7826d027e1c2c2cd81870e52155432690ce805f0894199804706a2089409f83cb078a1d1c3a0870b0e52166c09b8147218e054c01780370c9e55847c18703285a0adc25185b508fe1aac42f82cd1bfd0896023813f0bf20f2c1e2870b066a08922fcc3cb078a0d54112c647224a0acc15183092aae37fc3558687090104fe2fc8047044a04fc1e6870b06660d3c394946f030e356c1158db91c2e50b407f847c8bf3011c2fc8747044a04fc1e283f307960f34199826d04fa0d3cab687778eee1c440c047778e5215f438583430f5205d42aa86fd083e1ddc2fa864918fa1f247ab919c8c93380c7498e6d1fe635022aad5310e0603848d84333808e0f2c1e28332827f0894394814b027e011c1a883cb078a1c2c09b814702a600dc32795610e0611cc7ca847f056e47e489d413f808e0d4411283c507961c2c09f8729026e051c0a980370c9e55843818f831f2a126c239864882a7107c405413f86a21c2c0a9813f0aaa1ca438186858c9e107a112c0470d0a0f141e5870b044a0cd61a7833492031aac35981432ae10cd632390e92aae53e447086ab1f0a04040c0848123620e22112c0470d0a0f2c1e6835b066a1c4411248e1a9f20c7a342c04707960d541a89477078a191c892870b056653dc35586af026e051c34291bb00710cce199835a9107531c92b43338dfe0ccc405d4f92a611e7e3238ab5290d1e0e3c183e907be2e623c1cb2d07b62cfa3bbc1630f523d22388cdb91f091a269df831f0202132a20fc535083e0214a774225aaae05ac0c0415f887a126428a893a8287313c5cd92b50161011e0af80470ba6050c11a868882bf011c112815e8c33069c2e6853d0942170a2a9c0e5261d057e023815f0aa657ac0a6455382be18642a946838b3e421230cc023006a00dca77831b29ed154e0af923f02be011c30c855308421aa2336c6710cde3b12324c48109ca44ea30cc15f0c9a1aa4023916f008e) (q (ReplayFast.packedGroup 6 0x176050805c845f0f242e980cf045e067c8a281ea899705049a744c58be2127c73c44bb985e160c61d447d853a3a2a236c6410d5e405c4aa4451a5b60ef2213c6fd1d1255f220fc5d7003e053ca5d441388a211047cb441185a23dc21fdc5d30792069c30c94191e32006c661914287cf0644589439b893647e42e585271f0613dc071867c872f0f1c1658cec871b576402a8ba0870f08c411c89b486f7062c997818686ef126c8fc8f83084e13ac91c4375a3921dda1afc74903de08d43ad43558b8e16fa19ac9551dee0b4c07291c485d7033ca1142e5859233b2156cd6924aa18ca151c053233509fe78b827e8533219c0d8427f9f521ab213ecbd1177615fc5e142779aba501a136c4112015099e02982ea844b2a4c54d857f155106b69748c6c829b1bf4354414798b21c7c3908c8e826f32ac5238223182d01a65208a250afe28c200ec70b003a01a47cf83c506620a8c1c68727054a4dec7db83e7022209b4696888d21c2099c1fd4069803a0e5c151832f0e4e0a949bd902713fe3d140b3948b07ee443c189868c803b007403482a28063164c7da401d803a0f14151838d1f6e0cc47cf80310e1604dc0a391c1029a48fc24c86bf0dae45c40e7809d1199051e151801d026e00c46ba83c507ce09f41368f9f112648fc35f8147112a460c2fe8eda828f04dc018801d1f3e224c91f86bf0546051c1f79128828f0f141f3838d24b24b6ca934137803a0cc4a0e801d05460f1414c83e704fa3e7c01888932a2a193491f8f83084e13ac054843d09890476165811c82471a54368401d803a048c151838d053200c41ba81ad0062048c151829907ce1d1c09b814710a2202c01b893e835b00c409182a3071a0a64758826d04fa0aac25d412380620a8c14c862f024604940a58137028e1a14af485a528361d1ca7c83352ac23e04344842923f206b413b8cb90449048e151838d053200c47db8eb10e8e09b4091849b16aa1bf437b953706bd048e151838d1d6209f4136832f02461bf437b841f04fe3c4a091c2a3071a3ac4018832f053257a44e385a51e6a0594091427f82d222dc1564277944a28c44e08a40844b315c62f93a718cd06b65dd8bc313822f42018c031003b0e5c00e40dfa932413a00ecf79003900c601880df072e007444a8f9b04fa09b49008f9f035a04dc3bb86bf225106b61cb801d00623e6c13e8f9f04da037c8c18331078a1c2c13b82250e4a4e8443b864d035a363c1f793630e7e3d22112c277044a037c1cb8031240204947cd827f04b60cc44908f9f0c5e224c1aa82b505c90d56250864d0d5d09de1cb80311f3609f47cf826d01be48042e38893026e193425088a90be23e0a06fc39701be09da150c6b30ea509de317839700620cc44909201078a04741678125044a007413b8c7d29221d343a886b307a649640c692db2a520a84354857d0912552c2d58c5e84ef18bc1cb801d00623e6c13f82250662248490083c5023a0b3c15a812504b63e7c13b84291126166c40b82a11bca0fbc236847c85cb09dc625893324fe251a150c331078a480408e837b24b109de2a88c45148e0b745574225872e3eb4018c3970062037e00e80698e4a09da018c62f072e00740348747268208942e385c9006204944a383e704b625b44ca804b04fa0cbc38580df026e21da06fc62f072e007414c80690e8e4d0411285c70b9200c4092894707ce096c4b689950096132c13e826d0dee5634a654069806204943178225072e007414c832f0e1601a40a582e501be096c136827d06aa132c780839b230617e49b290c52afe127c2f3838481bf1c2c0188397003a0cbc14c8069044a052c17294ad0d0e0c24150838506ee1bf43578f1701bd0dde088870b26ca25ec91d42a185420a744bd893c85cb0e5c00e822500621be4a9b936509420b9413683551fb90b960188397044a052c00e829900d21be49b284a129523c5c37b82b301bf0c2406f86aa80630e5c1128f4b003a3ac413e827f04da3edc3a3803105ca0ddc15083870dfa57a48c14387870e1ea400e8eb104fa3edc3a3832f2a6e55d42df85f90c9a085c88991b308250dde1cb822505ca0e1c00e8eb104fa09b47db874706ee54dc0b285f8870f0074758827d04da3edc3a3832f070e0e14150893c85cb0e5c00e8eb1044a09f41368fb70e8e1be437b95370bf20b940b2952685cb1d1c49e82e52ba1104e3d481691e910dde8c1948b296908961cb801d1a0e08940928711072e007414c80690c5e1c2c2a4837704b609b413e83550996104c09b8a3b0a6a176c49144cb8dce15121bbc62f072e007414c8549044a0ddc4ff8137141a14d401c94f729961aac20b84ca86ef0e5c00e83e70c5e0a6403487110a920894092854513fe04dc29a94f9066a31f46258f5b12d908961cb801d05320cbc317870b1f6e3ac4136827d148608942a483770dfa14d40b2908d0302081c0d94377a99653e416986ab0d661afc25191bb0e1a28ec1bb454991f624bc4c59005133d08963888397003a0a640348fb71d6209f4521826d04b618bc33085450a9215f42aa8649044a1a141ac848294871d049b1471182960e5c00e8eb104da09f4ab585950e21271e14e82a12a6125b66478c71189251046574947991631b44e08caa8dcf154449986370cba24cc5d686951c7d154632f86e70c6e1544638466192da) (ReplayFast.packedGroup 6 0x3002497c31b14d122de25d8fc30ca223341f388810d2e1cac9dc88b7125e24cc49e8697245a399464a493d978a49cc5e649338b362c92497c6970936426c3bb82cd176e4ae45e647778a1e1dda45bc697174a48b4602849b21362fbc9b988b691033f0c34b869b11022492466c3e71f86220438a869b097627944668a03141e0b3451b9311145d233634b88cd125e24cc72182b5127a3d8c63791e0927b282c9398a08926728d45009297147924be7958b24919b1a5c24d957b2136288473a8a2c9103194434d84bb11022d3459d83db16ee4ad499b944b171222a6223947e910312ec34d8697110222a424d88cd0e3e4dfc1998b7b26262dc238fcb2506ae1c7c2be932b16d123365958b4b168a0d5c0c88b4720762d0a454c6972af6426c5b493730636298a440c9f313e20d5c45443e789763f0c34d8697124a23341f3888115ca2b4c58983d526262c2a440c3e7226a24bc44091e0925f2b2c56f929715b90f9e34b869b07ce126c2e585172af6426c2618afd085241e45844925958e2b141ab934c919b27444ef89cf139a27741ea835713aa4cdc4ec4895867e45b21f3cae515a60b341f391ee91270f1c1658ba10cfe02040528f2f143a154c2ed48618642231a42cc2cb027d143e6f5851b0eb2174424d850f05da131a373c2d11439125e34d86971491035632385cb0fc61b9c24d8497156a333c28482c9007203548e48f4314452136397871527251f8e2e5884d0131143e2e5849b110e1bcc37885bd1a2647e410986c1136a143c511477789364c5a38fc44709c51b9e052844b23351b1e359817c8133126c293891f0dfa026225dc65109751a1e165817d0d8e04fa2a8c5e5144d12ee00e84ba89c7163c2a844bb8d0e1c7c271869b112a3dac25d8777187912ee12f86870dce1c7c2718697112a216425d8f6a8eef160c618471f8dce1a1c12f825b09c61a6c38f90af16b91b9e3438ab915ae1b9c1ef88cc8dcf1a1c271869b0d2e2bcc1ab8af08d0f1a1c3bb87e304be096c8d1869b1ece1b9c42cc25b2af63d9c2be90af068e0d3437481250cbe10a46548fe9239a3b9a3f1c25f04b648dc85788928eef097c34387e304b6468c42487768fc70d5c12f825b1ece15f42cc86bf0a42413a343c8590d0e138c34d92370fc6409456347e386ae4094562468789c6097c34387e304b642bc43b47e384b61a5c3f1869b06ae2d3443087768fc742bc5a547899ece1b9e85794608d0f138c34b869b15ca2b8c1ab88588bdb0c94a2a44e3a852097e6f986e704be138c61c8fbb1859138e00e825f1be61b9c5778df30dce097c5f08a1309c618a45ac44e3a2ca0f7c092812d184630b48c593131869097e00e862904be138c2f686871be61b9c7dd8b85064624ca3b2c77100e51a1e6f986e704be2c1a2f6cdf30dce138c12f8c7f14564d0c5b944e39be61b9c12f848b97f211ae7dd8c0a84bf18a412f445d867a1a1a12fc93d1be61b9c4928e95127e251c235825f064624ba12fcdf30dce3a548e889532566049c7e188c3117e2e3ca25829914c2023c20183fd05b60b7c0fb821f07c20904161825f0f9e1f8c3b287890916117427e86b70bda138a4a9c979166e0db6191836c88d73f0c0258e950d96409483f846a928f40945b9493fa04a2b0a49ecdf30dce24944ed86e71be627bc1918a2b12673a54497c3df06d924964928139125d24966f986e7124a2b82497cdf30dce4f445fc492596920c8c5fc891d1d2a45942be941106da04947f492510b9e25e4601852b0dfa14e42b2844f0bd2169c98691d309121acc16886b09247122415a86ae88d72dcc5c7858108d62d9a490d24f090d2346384853721a6386a463d3851be11cd632390d68dcf18a437347118b42188a373c6e70e223f0c39a90250d36418a39ac69b17a91c4637387351f86007444a88c707be1c44466caed266e2baa463c01d0e222b5a44acb571f762d4a39acfc30dce216444a8e95204a42bc32c935b0e2a1a5c45b957b0d7a12245df84af0e6a13e49aa48b7863629e244ac6e71f86216444a8e43056a22a418d9349115f4b7452f48a993da3eec4f448958d2e224e5c3888d9f762dd243bd381168d216600e934d1017409456f8fbb15b51b9e373801d10163f0c34d8af30d362d7450a8859184e21862e7870f0e6921669598c30901700747e18df30eee202c2e7869b0e1e1cd45a689f323a22cec14c8a6510a30984424c34d068e04943748833a86e533a405c69b158e409457247778d361c3c3bb869b1d2a202c5f88817a04a512a405c42f25124cec2a389f3246a195632a90ae8eef2bfc21788c68e6b0c8c9d1852b106e42ba373c6e71f851c7e34b8357003a2bc45ad871186364d6c42c46e7809614842cc86b30d7e44a43878e950e9a15f42ee88608daf0f4c9e5468981c20c2c480467b8c6e1ad433d46799eb615a433c46878c9e3a2a12cc64b04b1035600f80d486a30e741a8467f8c9a50aa33ec5391065198695287348c93007433f4579a7e215e2319c0511091123e2ec848e84b30cf412c40d581aa31e21d9c3b3124915262a488a88133026446888ae8c5f07ec80145f981ca50d22f3c113237d176e07c90b885330b2caec838d12a6007c01180dd0b4a1bfc14c8ede8b4b149ca0684a28aab0b2c6fd88672392543a2a8cd952521152604180870b81151611a94d7197d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2141198f8b045a05fe2898a12828f0ddc151805700a643a4452825b056a051c16c89ce828f43a416783770546015c029805b010a051c1d7817f045a24820a3c3770546015c02990e9059e229402d825b028d0ebe17e81e5033e493c18e8a12828f548c04282b51f1608b42898921090215f422d862308e20b640a3939718fa15d46da8a8086ef09240428d471e160ddcabc90e9059e530492743779a8e09240428377082643a21bbc0850492351c7859081075e0ddc35f82671c4e3ca21bbc6df0e7e04d413b434b8d4a287a151c249003a0a2a087c10f17160a8c5c88a2d06950a8e1bb8a6705462e5c24d957b172a18dc55a865f0852145c623437785462e5c0878b8b093655ec5ca88d30132313c3348b78821f126c1518b972af62e543ac850f021e1ddc7bd8a6708522b247e78ed117210a8e36582a313ea0ddc440896d169d0e6e440887685472e5c151837797162ae41a5d26316f10a8e24d85cb11a60ddc32385090696092456285bd0de61be4380853f230634b4151437783721ddc1bb86fd158a3b6a1bbc5cb07360dda562c1b90eee2e5c55c8ac486970d2c5a78893189e2cf400e8ac9239e43d40c68191056a37bc5c1434b94ce4b7c5c88ab505be022428a8f8d085200742238ac916da04b41a54ad39dbe1bfc2934ac78dd24afc702496d967a313c4b685dd2a4125b600e8ac90b9a473c87a818d056a16fca3d86fd1bed22061e485cd0936220493d93c10de61bf4309896c8bf344442fc90e6945b1acc5164ab584c22ad2562c5dd28f61d3255cc6b30d6a49c45ca4ab5803a2b22557caab28f21232556c59726121be439c4aab899e129c82c43b5876a4302435c79b0fbe15cc26e886b24392a4602190772b7603c473f4027a592009a53fd1bb09451f160738e1704161f1253cc4eb0d9129a6019801f0515298e75b84dd1d7d19a638b9020884f113421386648aa3178c2a846458c8a09cc3344693846a1a4a444c8890e05143628a85d10b1e391ca1e850d0bfd2926a348d572a7d291690890ce8f5f10a428fc25b0cd5111675587af088a147a51ec6412a1d28d62978986945f114c6a34a2d8c8247e2511c4ed21a12886392919923fe18fc38282a523ba440c20a9264942b53e4a80411d8c9a4bcc08e43178942148c2a4402ba86600aca838316942726d436f4a0f98e204b45254a0d952604b44e54a038e4e390c184888a940350cc17249ff866e37c476f83ed13fe0c642aa49ff8c9a068c29a916d01422e824f9c191203127c6a48875093ab0ce44ea49ed8bae053ca0c957c93cb125449d49b3829e113cabe450d81a6125428692388acb053c4d944558cfa3d6422a814f0ac9277e5948695164d277619b8df093b72c749438b0093b347642ae49d584d64a321fcc5d507f2546a4e8c5971f1d273e53e8aa315522a6c98983d307b629bc81d833707924f824e6cc2b183d0df624d8c4723362d54010837c938f14542e884c30fda122404485a7184207224cac6b3199d25ee24d8c470a163e0c37e8a831db6084c215447d866e11f24a3d1c90d550dbea7786af09e20dba163c31f1f0a567a014c2c700510b9e2e7915e85cb175c0a283cf27ce41048f6844f087e1bf429d8d9305ce0b9220fc0a1083d112e052844b0fd924961358f5122da02047c94545981a428218bc58f27ce0514227854483d30c5c18d81e8862f07a428b8316918303f4581443d893210f449d431783d20b3446087591bd631a418b86b30d7e502488a48c1859a50cc4604075a0b601d2460ce95003a249238fc5d901464ac20f4c8c122d60b340f483cf046a225471081350a6a145438f493f8bb2028c95741e991821454a41857d11820b3411a92210e8222548a985d92962251c0f48535090a13cc48c893e83d304d445b8183036e07a238fc3cf23ea52e4a62849b0e3d25b67c986a90d5e02748c8495383460f024a3c49b0be217cc7c9809d01ce505c37e8535034a2a0a49fd4a50bfd148e29186a8927b126401c493388f63c92497c1a329dd249657b8ca926b62a5243bc3c911021bf443b45498b9a4a742a448cd8a323efa460c2cd1f861a6ca198f6d290522de0d1813503d10d6623783589137364c44d48afa47e1aac1688038912b0504a2448818936525243bc5d9093647e493d93c1118121263038cf485cf1694a5d82e70d5e1aac27894e8901740a480390188037069c2e68ed31abe006a373c6e71f2d1e2624d90ca8e3f09ac17242cd803a0b3224bcda10cee3732221cf330cee3b321f3c5d50b2a110a166c2cd204a125a166cfc30ca20f9c34d82cd0d2e012c25d892513e6519c38f834f14c91c7e34d865104c24dcc3c488492895125e7e183e7059a1a5c34d804b09762b945a68c1926b629ec1a7c3c70596224c1a7868687cf0b3425d83e70d7a26dc7218c69056a125c8128fc30d2e1a6c4929185115d125e1f386bd059a26dc25d8c6910ee202c9ad8a73260a29da1f3c2cd1f861a5c34d84bb07ce409428b892513e21c7c5c392b916d2111c9ff43e78d2e012c25d8b4b15c60c5c9ad8a79078e0b2c4498859069f19fc44a42cd916e0f9c4408fc30d3612ec46682cd0c8e40945d3922d07d2301c82e8508859b22dc4408fc30d2e1a6c25d8651069e2f641668496916f0f9c44084bb119a22dc35e864706ae47e4812935b125e48b41f48bf5266e) (ReplayFast.packedGroup 6 0x24060808ebb1d7e134c07480791202384c0308203101e1e443f988090a06129425684a91d6a3ae431185a10bde15ac490c4771d79240606980d1019624047748e7a920301e40808ebb1d7e2404063805f1a552406074876f21f634aa46bcdf511a73ae4460c1b9037a39340899228914b4a04726489383f207dc75f8d431d6521de8aa8d2a88a7126c8fc86ad0dfa0b142298a829057260c0f6481d834e0b2c45247ed803a2bea3bbc3d510151c368c194c300711af6392949e8d3f085c2154669892a426477b44538bb252e470e85bc868307dc40741c9a4ee0d020e1c6690d7a1a7c50781c31496230463841c38d3e292c35e8c7108a61ddc5ed8cb5038600745938a0f251210a440e85150fda02240e481c7043a063449586308387007459386bd0d3e283c60d8a4b195e088c63884530eee2f6c7d8916503860f4c5ca818d23ad1af641586bd0baa114c3bb8bdb0e1a234c449470d8eee2f6c19b84530d7a270c04c8df119460f4c43b46bd88a6306c34f8a4b0eee2f6c35e8caf04463ec48c683d30e191af6229831b0b9e1a7c3bb8bdb0532234c35e864129f1234e12d8453138632d400e8b2728c614e429d916c88a71a7c5258ab108a631c400e8b27141e4dcc65a88c1a5121ebc94f482b93861112229c01d164e2ac460d869f1496114c65a948d2705114e4158c490baa007459389c308a64eec460825b050249a48cf48c19056456c624482b803a2ac434f8a4b1fae096ca46882b19692296495927891171904a0948819f9e53aa34fc77717b622041e983c918360f7c5ca8337077a06344458ca30d3e16a42f48c8e91170f4c3bb8bdb1836036c1ef8b9491030ff460d4877991e17a44f8480ba5fe4bc47104777a06a306a394d299043a202a386c9dd17291b667a1893f29891af61658a3c8d3f14c464746878bc64b2c643874c8cd30074593428390b237c418982828c8703c47ef4611a24a4722013c0271c550a6e2dc922284a30a6c128813e8b63277c59142c180fa0b02292c0f120864152291c6cd0a09143e2d085f488db2834529445783ca199a22ac5230b790f0e0a78d92875f3bdc311924c872f0864714438d84b60dde7b2872e8683190422b8707078e02641658dfb0a4e376450e8f2f2b9e3b7c43386871ede1cd2181c62905990ba63209277059619ac1cb85090719095e1e989dc84970ff472c82d8848f15a42b98e3a83cf0e744e84169878e0b2c898414782c6079c21281690946351c6f980e309e2016c2368ea504ae43a417081471e323b8c11582b11aae06020b4cdf302d2079c8fb8425010e38046f98169084a021c12582470f52210c0f3831d056208ec0c0424b9be605a42d981e723ee1094043933124c9086e37b86ff2a5a54a20b4c6410cce1904212808702d21d043a3824b060501a650c806882d3058c17486d9084a13c4ad295830e0e477c0f3824b0d66199402d8f190852099c043926522520ac40b4952b04362e6c82780b10afa310a10dc21b209e167c0bd8dfd068105a60b48209022226146f383fd06ed0d061a0837707b627e493189fc86ef281c9318a0a86830ff45038a11266e282a174c42505d10c0e2df853f24c90ba63208d470d56016c78c90e8849700740b186df0d4219942dc85b11be641943528417010e44ac332805b04960ba413392651e520f42125cf2f0785079e0b180870eb21b7c82384f10d42199433391c500b6079c2e385b911824b1a0f3c1e706aa09bc8c141638a42058a123c1a924c9058e6a38df304b613948e283770c82021c36586511d5614943088163048e1c949d98f5104960444089955329f243a4927821b02f2007418183af0272235c1ad430388f624cc69d8dbb02721a7a125c6f90c8235bc22a81690605091e6a38df300b61c1c04386411ade14943819187048e092490f81671201058e04384e50c8237cc6a391c5082e016c0b183410a1e351c6f9805b0c82092a1a0cd051a05092e1a08f2f04950d06383826f230d092e12583408a1f351c0b18df30c82016c20b80870e0e143ca5592ea8c23016c8a2934504e61522287cd4709ca47146f9826f1ea2143c9db90e88a1f1b6c4aa41638c82351c6f98377055609bc23a922b08f613948e280871ea2143ca7c924f02c6086c321872902f24212287c1a908ab53e492744139daa15ac70a4377810e19041bb842b29f234ba1bbcd47041a085c23d8376875f09f480989da86ef190490c952b11050d2e07a8a8885eb019403f84d70f1504f617a804b0272191c721957b0d7a0d2c445868b049e107409e81e914ad04f629b89b30a8a00e42a48477027a4a0a1a5c70d05ea0d2c39842fd84b608ca17ad19d0afa191caf486bd2af6390c17a82fc869715f409c8e432af607a417ec2fd1e2a093c44586f923d90bf62eb814f17a63fa437c8a5685eb175c22a80210066093c61286f91f8108ce09c91a283cb051c28b871f1f9e0a8a0a3c3770546016c01181470eb21484ad28232828f0ddc151805b27ce0ddc151805700a643a445282cf00460f2402d825b010a051c3aa834b2af6433c2be823309f2493c0cf82f503ca49641de821d06421bfc35486b30c220d1c58793df160908ce7918480828f0ddc151805700a643a416783c900b602140a382330e7e0bf46ae8207249e44b2119d0e9059e0ddc151805700a602141d790e9059e)) (q (ReplayFast.packedGroup 6 0x3cb429248ada17a34aa291cec11a56017c8fb82131d7242f402584d101961fdc17a82f301ce13dc7618523058212942548eaf2232366243bc45b09011fd606584a5095a156e6868d988aaf1dcc80f435386a6494a238c4bf096e366421d8eb887133fac69e4193803a23a20a5c5950326121446d85950326121c0a2814b1d8216540c98ebb0196111c2ab855b087e343c6cc8d2b01de45543bc87fb07123c5c7d48eb91d8612a429143899a5645543ba87db0096403c75e854319ca11c486983891d7e180c2c684bb25ee2e121c4d0311105064e0c98eb50fea3ae420483890a86032c0a28d0d1b32012425584350fba1de443b47f58fea165475e47f58712064c2be8d950c4615662be848283270e2406585590aae11d475e8eb7087e3b043fa828909ca14a445688b9032625044a181ab1d01064e0f88d2b0536393410682171cf6384c078819291731b2c0258eb70196039c4da82f31d863c7426f8a84915b15bc2b4869f1c251fd6695838908ea3adc2ac8ebd0ab6155c2a18eb90fea3afc2fa8c8908551fd620785691ace10ec73d8d251b311a7e34f8ebe8f0b427472645898ade10ee83d9154886744dc7094389894a10cc0bd83891cf510ce0a285d5094a150c0658ce51d7a111c75a95391dfe365437c86fd0e02142c219942d1a564a3c021858902da3e8c8568e7b1d7e52d430294850ee21dd43dd87db08760b342c645899a56010c75e8e13210606247bf8d311d7e39342b5909d0f3a1e943dd88010b1210ea219cebd088e3ad46ca850b1dfe051425285431d6e101c3c28e13210615bc3fa8ebf10d61f643fe84330b130b342c447f59efe06223c2c16d1cf6359c7d08ebe8b6b17d475f43898a8615646958eb501e2010c23c90771d6e1dc43dd8500861b0c34757426784ce0aca1bcc30709e2385a113c0ef115a024a0d8c1751c25046e26a84d31d863f6c75f40f9895a1e1207bc4a90a05032e495811b1d7e03f473d81011d76181c26980e901ee140c3fa877d0196024c01e8d2a819703e46fa80fd1cf6032c06781b9037a16d207bc1011d7612b407b8eb481f3040475d811b1d7e03f473d860709a603a402281c111723ad407b9451012503de06581011d76034c25284a9238a3ae2065c5a101f206c472680cb1b3206f44c140cb82360e2438085a10362250c2e28e4d01f206e406580f71cf606ec6fa811500a223bc2508f52836324ac1c480f90372047c06781af07723abc03e88231d660bec08d8ebf040a34ac0808ebb02363afc269803d1fa103e64c180f91b32040475d811b1d7e134c1c480e90c0e07e41138eb306f2384c45c8eb511a606c42f748d382363afc2b9856b12423ada45cc4ad28a24402113c11b1d7e07e40808ebb0c0e03e46cc80e90452046c75f81f902023aec303807909a603a43d887b90ff6140c3a584a91d863ae435282fb1202203c0328eb6836320243dc82288237040475d88d302363ad46958a910ee21df40d89101125506c6495811b1d6a04044698d2b15221dbc3f582271cf60e2475d80cf037a24cc7268eb9023e06c4246c5a10919089e0dc811b1d6a040475d8d2b1a9e24aa08dcd2b11a639ec0808ebb019e046c70981f5044e3af430488b90eea1de43db87fb250a235c75c892b1267070449948d782023aec267896c865f3864726422791a6089c73d411b91a639ec08d818b044f11dc75b80f9044d046e1c480cf023605ac1978339066e0de475988d31cf605c48dc8ebd11ae06e447490cb28e9235e0fb810122163aea469c0cb01a6034474648b9a0aa34aa1c4c389125520162678eb88713032c069880501a20e247468e7a871334ac01e83891d7a20140808ebb0c1252143b887750ef21df43db87fb216e393446b8eb511a6129425488b891a7040475d80e9019e484c04985031bea133c46948d79a560e2475e803d290a1de43fd87710efa040475d8609100a033c25691011556484c46b4933918237d23f7c1bd0b4216d66ab8e4c8713201407c80d307123adc113909f1cf5089e6cc8d2b007a040475d84d10afa03a44c2877f0f561ed43f787f722aa1dbc2da8eb5044e140c85b84a50952237e72688b9aac63ae2113c07902023aec268806501d218047d285a111be12a475c85b91c9a06f40f98227033222e440748df81d2033c909809322fe235a2dad1550ee21eec3b787df007a12b48bd92131f7214021c4c92b01a63b0423b8eb502023aec07484ad1a56270c2918ec307123c5c75c88df0d963e02291c4d50a450e2675a81011d7612b4044880501d233941c485b51d72133c2818601279d16d62da94fb1f1a3e92402c80502023aec75f86071305201675f89331d6e03e46cc8805130703f473d480580f201940808ebb09a603a40fc880513061e2a402cd2b03f2273c35981011d76134c07480d3130a1fdc4028503094a12a42568eb91d6a471435285a105f642224e7cec31a5603f473d806502023aec4e786b9138640024e7ce7b00f2040475d80c70ede21da4c1c77310ed24ce4958ebf126634ac07e898293871fdc4c2c77322a9260e4c18eb902023aec26980e919ca39ec8aa87750ef21edc3fd85030a0e129425686231d6a1ae478b84771d860e2475e85bb134e06f4726498382023aec269896d0fee1dcc07c88771b3125b60808ebb01d2140c254892a92672404495c0f91b31) (q (ReplayFast.packedGroup 6 0xf941b0839f07e23aca027c1fb007a03ac0b89155094a12a43b787791d721e9c3fd95670b42471494a84cd1d861b342834005800200140768090800b00040028ebd018a384c0dc86011a56353c75d86251cf6013c6b940c5800a058a04ac229009f155c3da4005800a384c0278d2b01273934000860122aa1dd43db90b702da39ea027c0051c2604440dc80cb041e072c0e88e7b03b212b42558ebb1d723ffc69591811d7e16e47e382cf2752447a002c57d000a15ac75f8001009206e4300804f01261e043db8d73012308d473d404f82ae12b475d861f0311001600080490372013c3f28781000a024c75b84a509563ae431185a1012239340fd876a812306e48db81cb1d7e39ec8c08d2a809f06e400086011f3a1edc84e8d731c9a072c73d4005880e01243008d551bf2119475d8ebf018a137c30f8ec31cf6024416a8294800300040028eb5009e02540dc814b094a12e46cc81d9809206666958171a2aa03ac22f414b8002013c04a814b1cf6076c0ec84e5019614a46728ec682973b04000804f09ca032c29481711b3202540028eb5029604940cc8eb7080e34ac8aa876f0fbe429c0f0c6db1d8506666cc821d09ca032c29481b908f2188c75e90851a5616842e6915523021dbc75f87a7236e39340f581f303320f340cb832d069205ee57b89da82e302540008ce5098207847634095809e000406580950972343204acd2b1b32000402784e5000a032c0b88033003e00d40898e4d0566007404a85291a8e228a04ad1550ee21df407580051d6a0124252809501260b540de828b1cf64b7c0bd90ce82e3052c15980c7803a494a027c04f018e058e0b88ebc818f001475a8d2b008601bc0638d990196013c69580051d6a3ae4204876f0eea1fac3db8163042e08241078ebf1cf639344d387d7037212946864163818e36640a5804f02c60004002857d0906139c0638d991a563ad40dc81d71cf646042fe8ebe82c7044400e88ee818f3b04025804f000a15f42418d2b1d6a3ae400087d122aa12ac3b787eb02da39ec0de84db1c9a3b0c10783071031013e7098eb9018e013c75e40c7800a3ad400084791a563adc26b931d000211e475b8573018e3afa07bc4e900863adc0258061019603c40fa806d203e1f343b78f1d0f4e203c6a182f31d66039c1eb821321ba3932063c00109d211e475b84d7000a3ad469580431d821024065806f0ede1f7c3f595251e3a1b6c0cd8528809f384c000857d009e15ac75f84e920620622027c57d1c263ae40028eb5019634ac021804f00de1dbc3cd909d1c9a33fc0c4406f80e634aa027c0051d6a010c0dc87d11b32075c0e78e7b1c9a2094a4240058002052c02c847b08ea3af46958eb7000a384c2b7804f1d7210ec69e8d990fca03ec7ce81cf0f09013e6958eb71d7a384c2b784711d82032c20b84e508b214a40b188b904160622002c0011d82012c02c814b0196044400284b7082e139429a852908b2058c3448d50800b00040b68e7b08ea3adc695847b1d7a3ae4027820f018e06e4002806e818f083c07d8d99087615a4037c42b1d7d013e75c814b000205b473d84751d6e34ac23d8ebd1c9a013c07d8d99087606f42b480691d7e341c441404f800205b473d84751d6e3ae4695847b1d7a06e434f80058ad20e244d34001809e121475d8001009e3af43048e7b000a031c75f40019d7601bc0b68e130002133c75c8087023500060028ebf00de013c75e80010ade3adc063c4f32061000603780cb01ee3adc00081fb018d03de0028ebf041a3aec06584f31d8234ac02580f301ce0bcc89b80c79c9a072c67f4001809e3af475d8001018e1dbc59c8d2a818f1f7c3cd8465002a0572037cebb1cf603d40028ebf018e3ad40278d2b00de12346cc9155032606243bc82170ff6230475c84cf01ed123607a80cb1a1a102e25284bd1d72133c886406f9a563aec73d80051d7e031c75a81b9032601bc6cc419381ea00f48aa87710eea1df43db809321ca42dc25288de80df06e4695804f1d7a3aec0e78e4d03e6442a002c04f1d7a3aec03781b91a5600140c98e7a800b00141eec16d1c25064e0fc910a800b01bc0dc8ebb09a6013c75e8603040615ac69581930f360f740ae8e7b000a358a037cebb09a6013c75e860300de39ec0b68e1307ba064c69543dd8ad6080c3cd8803273e17bc72685a11a61064e079907480df013c03780c71d6a052c0888192869703d403a42bb9a561dccadd40c78852013c243406f843a0622027cebb0afa05ec0b88e7b1a56384c0378eb708ee3ad476095bb0ede1fac15d8ebf018e013c72642bbab761de43fd87750f6e03d430384d31ae641640dc87f4818f13cc8fb82131d7212342fb404fab761dc43dd876f0f36012c0218eb703ea017c07a8ce500f6042c84e8fe70e420aec063880f09aa133c7618eb9074a10741a58761047a00e402b81411d3e1fd4027434b881615d215dd5bb0ede1e6c7f387750f6e010c0fa80cb05e60f74759834b0c0e3afc27982ba87bb032c1ee82fb00da06e40de8d9905c64f32037c17b1cf605c470981f51a563aec07a806f0ae615c475f887700b2148c72688ad0efe1eac2928d99037a559c87285a68a4b34ac02f817b1cf605c470981f51d7603d403785731d7e21dc02c85231c9a01ec26888ad0f160acc82a876f0f363f9c0fa902d0372) (ReplayFast.packedGroup 6 0x42a43c383050745052e0008df503e6423c75d80f10f2a3ad414485a11c31045e2d08288822308740008184818f0d5423986f90d1901d6a3e8ebb1a5603cc0008df5007e1804065847720ee3b043b787750ef2012c3cd87b70ff601d404984cd09aa039c1838ec28127012c06585070d9a058476140759d7a18040008df500b23afc3158e0f0412384a02cc0011bea085c10682131c2639ec72681bb1ae500b606595bb01e601243bc8eb90ff6021c78b8507005a3b02024d5bb20b62aaa021c4f30d0100b636691c91d8500160c58001819600040028193005a3ad40248eb700b2384c08880431d761fd40498d2b00ea052c6cc84d3099e02049e688ef1d7e3ae40b6841d04e2220a049cd9502da18ac10b8fc4808700b475a80931a56010c03740938ee21eec0248eb7005a3ad40c980050002032c28a85211a563434760873b008636640498405083a11bc75c84ab188210da049cec100960164709811119ca024c38086fb049a0aca049c0491d6e032c00280010a2a34346cc8ec100961dd43db877309ce0164709860102da39ec85b8e4d0f52024c85191130e4e326a049c0591c26000484b82f30222083cac080050f52032c0c9816d1cf634ac28a8d0d1b3203ac03c805f1d7e18b40fc87410f160b3c27093a90776507c7614059805a3ad40c98ebd000a000430080cb00b2044c7268d2b0086024c75d806f0ede1dd43cd87b7273e3afc28a861f1a1a39ec85b8d98812734ac02c80491d6e00b475a8ce5029613541d28ec280b3055c02c8193031101660168eb50326001400080cb19ca016475f8621041a187c30a8ebb0fea34ac03a814b1b3213549e68d0d1d86478c177919111e62764319405980b239340c98ebd000218042b5939f0f4a3e7440087750b0e150c695802d1d6a001400080cb2b76455475d8d990c4e4f3468691e311dd0166030802d1d6a064c75e80591d7e15ac10180931a56031c75d84d30295031e00286dd005a064c6988d951a5600041cf85a100923adc0658ce509ce2c0c0638155078a1872063c2f30002180402880571b323a7c03c915501d61dbc3ff87cb09c20b5c1868ec28127064c0ab818880b3055c0c9800504264a046ab8eb90b4206240168eb50002180430f8ebb155e34aa027c0432909012601681931d7a001400086010092150c2e7855d022e013c709856f2aaa1ff43ef879b10d634f484e8ebf114a3ae2027c001009200b40c98d950a863ad40028601019605b496d8e7b1c9a34ac02180f120ee1dc43ba87bb0f6e140485b84a50ab501260248001009e145475d404983263af40168eb5000a032c6868d9900b23ae425580491c2634ac3e8915508761dbc2b487eb02da3afc8bf8e7b042e1fba024c0591d72135c06580051a1a36640168eb50956012420381931d7a0004300856f224641bc3f087e50b421eec7ce87db086e42742c58e4d059a044c6ab8e9d0369016606580051a1a36640278ebb08b6064c75e80010c02024c709856f00b2298c30f8e7b018e565c72640c793ee42da049c1931d7a00b475a80051a5645543b787df1bf23afc4d0809280b300140c98ebd005a3ad400086010ade448c3f28f9d0fb642742c58e4d04be044c063404f805a3ad4268814b1a5500b60c98ebd000a000430080cb005a3adc03281cf1d7603ec6cc8079009e3ae426b8d2b22aa03ac21d876f0eea15a42b787b71d7e384c274861f042e39ec44190b71c9a020c42180e71bca0bcc1a08eb2809f064c0e78ebb1a56105c25b8087000a03ec6cc802d1d6e016475e91550ede1dd43cd87b70fb6013c2a184591be6074408881131c2639342b7909c83a309d40aa404f83263af400280010c0255542c38e130ad204440b68ebf2502013a0e7c02d03264562027ce4d216e39ea01ec4ef2446471c2528d9901de140a016cd2b005a11d475d402d809e366401e802d082a00043008075094a12a475c808709da188c0e788cb0d96074476186cd1d81074620a80cb07b245b415941cf8196134c26a8ebf1d8617cc8e4847280eb45543bc87fb0eea1edc07580050002180428184d3099e3afc75c9281010e393485b811b1cf5013e00280fb1d7634ac0798075039d00b600280010c02032c0168d991a1a03ec0278eba839f001407d8ebb01963434000860101e60312027cd2b01e6102a016c1111c26044c72681fb00f6018401681931d7a000430080cb19ca11d46958ec11d7603ac8aa804f0ede06f43cd8e7b273e3afc10684f3074a039c76182f320cd064e2cd80008297001400086010fea56ec82d9058812b0aec3da400582963ad40028d9903ae39ec0e78e4d03e600040dc86011a5603c404a414b800a36640eb8e7b039e39340f981b90002052c695860101e208a43da87731336414474f414b9a5600146cc81d71cf6073c72681f3000218040dc8ebb01ea4422062c4a5097a20142814005800206e430080051d6a34ac0628e7b02963aec0b1c0eb22aa064c3ba8ebf0f6e244a0a5c14b1c9a031473d8d2b000a3ad4000816308f63af20b1c08301d606e430091550eea1edc11489a703ee3afc70f8eb28297031473d8d2b0002180485b89850f6903160028eb5037200040e58e4d07ba07ec062861f0c4a3afc75e939f0f3a3f8cab385a10b460a2475c40c59a56180475d804f1d8102460fd879b0f4e203c7f390dd05e6)))) (q (q (ReplayFast.packedGroup 6 0x10d400b814b2462073473d860923f5052e179839f059e0b0c75740eb80d63afc0088d9929c22682035c0451d76122401ecd2b01e600f2022c0111b3212240658ce50972011475f806b03724954695803d01e239ec176861d19fd01ae03585bb19ca032c0088d99008a3afc75e80eb1282081c07d8e7b1a56460475a40eb80d616cc0008fe9019600446cc84b909ca3af46fa80eb0156495407d9345003e3ad412f81af0a9628941e392ef1e7244ea075cce5019600446cc80451d7e12240e68e7b1a5603c401e406b99ca032c0088d99008a3afc25c84e51d7a00046fa896f238e188c25181cd1d6a3adc2028e7b0a96359a022c4b90b72084c14d896f006a008c32681d31f8e02b46fd86132029004675e80011bea022402280111cf603b40e081cf00163afc0358e4d0b720a2475a854b01d6384c9f5860123ed03ae2dc89a1036e0f2465f91f680d7004473d81cf1d7e00046fa81c100163af408381f30222085c0b0879721b2052c75a87b305123f8c03540119d7a021c0008df51a5603ac8aa80111c9a06fc3ca81b50016045c75a4011891206a475f85b91efe12240d48ebf0b7234ac75e81d71d6e13bc0758ebb001606e44d08f910022384a0ebc48903523afc695800103ae39340ec800b037226840c341d98c3e47da0ebc41d000237d40df81fc802315bc26880011bea032c672860103ae3afc2dc88070c42185491882f3002208043a483b11d65075e2b7810509a2080c43590710fe61ff428392e10b15073e24481a99a5603ac01e41718972099a0b6c4f30c4612940008df50bfe0164109820d04321ecc3d887b91c9a39ec759877d0ff606ec0b68ff71d763abc352850309aa3b0a01ecebd1d7200046fa8d2b007e00f475d860309a641dc465876f0eea1f6c0d48171090d06a63ef86031d7213b42788eb71d8615a436684690cea1cbc2c541719d7a00f475d86031a56134c0008df5007e41dc3bc87fb0a0612948e285a102c734ac75e8ebb000237d401f90770ede1e6c7078e13018e1de43fd860309a612140498ec0818f00046fa8209041e0cbc73d403d9d7a00046fa8d2b007e00f406390770ede1e6c7078e1309ca032c29480010316021c0658e170d823b0c3a58e271d65031e0008df5007e032c25284b91b3205c40dc81c1037e39ec67f8e4c807b145430084e50bba3af404380011bea34ac01f80cb20ee1dbc3ba87df0f36200c3ed8e0f1c2600f475a854b1bf2163475b8623083a3c5c2d08ec10c8e04e48518e4d018e38648e482311cf500f63008ebd1a560a242d085dd010e00046fa803f01963b0423a8eb714c615a47ec85ef1d8608148568eb2802b11d475b400b82c60b5469581d90566016c0008df5007a041c7268083020a384c0058103002a3aec0778045019605c48aa84a509521dcc75c84171ed20a6c1248ebf1d5e134c0e78e7b06f245e47618eb3040a0b020b1c5b71a5500f601e8485000237d402281d902c634ac8aa87711faa04bc1a181310a861dbc3d385b705aa05c42528417010e13b431182b310ba198c2d080011bea032ca7c80e703e249948e181a91c99058e0008df5008a3aec75c84a9033100f675d80ef000237d40228d2b007a3ae485f90e4807b34ac2be81d91d7603bc0008df5008a022423b8eb7000e05c43b787710ef21e6c3d38fd50ff604c40b18e7b03ae00f475f921d036100f600080ef011211dc75b80070ef21fec2688417010e186c01e91f703e9075e23b8eb70afa13fc0eb860c82c73aec0008df503b210a40e781631d7e18048fb8d17137e39320eccebb1d6a353c69540f984ba49fa00acebb01de00046fa804503b23af40ed8eb50a96440407c877f002a1e8a0edc6cb1d7600046fa804503b63ae425484cf044d076e0ec8ebd0d963aec0008df5008a076c75f860309a607820edc1d91d7a3aec0ed8e7b0c12058c69541db83b6105469581fd810e00046fa804522aa05c42528623053607d62d081b51c99076e0ec8ebd0d963aec07780011bea01140448eb709a2089c25284a91d72021c20b81db1cf607d414d955f1c9a168469581b5000d07d675d8eb709a23af43658ebf0c0607864658d2a83b713440008df5008a089c2548eb9094a03bc30488ff0ff21edc11490b703f2393414d8ebe83b31b2c75d80ef000237d40228d2b1a9e3ad48aa81710ede1de425284a90f4e1fec75c808708ee3adc26885070c02075c75f91f72abe39342d089bf036a39ea0ebd00110d606c473d41d1a52a0cd20e7c0011bea07043038162836b00046fa81bf020e1dbc3d381b5032d06560008df51c9a06fc69580eb007e017c083807b1d6a353c3ca8ebb1d7a11e475b84070b6e4554760876f0fbe1e9c3ae90a7047a06d476181950d420e7c15c94f905a63aba0dac1ff03fa3afc75984ef1c4d061669581851d6e00046fa80cb01e2064c3b787750fbe1edc0da81b9038236644b792550b723afc4358e13041e1ea48518fff05960f1c9d441b589ca032c23d8eb5036a14a4760893703c106d63008617045207e475f419380024ca46fa4185800237d4695803f01e226bc75b8d2b01e200046fa803f1c9a07cc0dd8489045211ec83b8e191d6a1dbc3b98f5f0fbe1e6c0b0909d2246384c10b8a62829700046fa81bb1d7a052c695416d800237d425284b9242636620b0c0cb1ffe13940008df50f56) (ReplayFast.packedGroup 6 0x3b0402580c91e3901be0008df5019611e42738ebd1d82383c0258e1301ce01b60038eb9041e3b24063405f9f3a1dd40c9401580da01bc7268083002a083c69580071d72001426c81f9000237d4065805f007e03c483b876f0eea1f7c3f581590f6e0bcc11480e709ce3adc2078d3d0bbe124200ac005000237d47098d2b007e03c483b876f10d60052037c005000e3ae40008df50b4601d2036c0011bea06e40e080fb1b3101ae02f8fcd290901660dc80c51a1d013e695801180be03c47e6804e800b004410e80048087041c726401180223afa016c0011bea07040054011805a001c75c80111d6e103c26b8065000237d4065847b1d7634ac76080f5007e41dc02588ad0ede1eac3ef879b08ce3c747118eb303ee378c75791910426085c7268e13020e06ec854806d1ec6056a016c0071d72004475b84d700ca01fc0008df501963ad401684e91a563b0407887cd203e012c78e876f1126203c17980e70426085c7268e13037603da016c0110901005e02580cb0d9a28fc7614011800e3ae423b8eb5081211e475d84cf094e34ac0b795ba800f00046fa8011002e39ec0168d990382002c23c802d1b32005c73d80011bea070400580071d6a01340088185094a0662016c02d09723aec00b8e7b00863afc30384d301ea1294035404380b23adc00b8e7b005a12e475d80f5000237d40218e4d1a5638642d0905302d9010e109804280b300046fa80171cf6025472681bb03e6041c03d806f00b200b425c8ebb094a001c75a8087019602a417980e7043202d475940a989a2101c03280f5009a203c3c590611fc21e4c3ec9009025e10dc07c8290812b016403782130d0101be01684b91d76134400b8e7b01ea129475f860700d7140c1a58d2a80b300b425c8ebb09a2005c73d80f5094a00046fa84ef09263afc03781f90c0e08a428181b903761fcc726886b25b6384a016c0171cf6001c75a806b1d7603d401684cd09da13bc2788eb71d7e3b0c69587cd06961ad4800402d805a005c73d80011bea016475b8623236e168472680759c3234aa02ccd2b00d63aec0038eb5005a177400b8e7b000237d424495bb0ede1f7c3d3917b00b218048fb8e4d020e07cc0dd8f5d032d01660358ebb000e3ad4add87750f6e1344032802d002e39ec07a8087000237d4065805901ce0bcc03a86811c9901d603d81f30376190a016c0171cf601ac75d80f5000e3ad40008df501963afc26981f90c0e01bc11481b9037602ac0578e4d1a56008cadd834b094640043b787df005a3adc43582911c264a9c3d48257214500b675d80071d6a01d401682110356083c7598381066501be00380951d6901ae00b8e7b002211e40c24017800237d40038eb5009a0044065806b1b3201bc27284b90c4a11e42948eb71d82005c07080eb1d8602a449b40eb810e26d2054d5bf1a55005e008806f09ca11e475b80071d6a021c0008df50196201c74b8e171d7e298c7268e130ae6041c00b921c80df001c75a808701963aec695805f01e656ec3b7806f1d6e13b405480e7100e2c0c1058ebf1c9a3acc26990b5016b0bfc17d86a51d8502a604380111d7601bc75b84ed02ea384c0038eb51a5656ec3b980e11d7634ac079805f0196389c759820102361e1c6f18eae80df00440d884d1002201bc0038eb51a5656ec3b7879b0ee603cc02f80cb243a3afc30d91f7100e3934179807b03f61e2a037c0011bea04140d8406b8002001c6fa806b1c9a06fc69580870b6e0b540ca406b800e3ad400880011bea05d47098105052e3afc035806f1d6e298c01e406f88f20042035c01102ea384c14b8ebf040600046fa810500c201e40038eb5009a032c75d80ef00d6134c75b84ed16060bcc7e6806e80d7134401ed21d0ae6005e3d287e92245001e00880011bea005c6cc84771d6e00f475d800b01de07040df8e7b1c9a34ac003876f02ea384c43582971d7d00f623d8010802f105c00884bd00aa005c2ca8458802f015406584bd015645149d780c3002e471c2e6803c802f005c00884771d82015406584bd015613bc2788ebf253a3c7434787e6807b004406584bd228a4ebc06180011bea34ac01f847b1d7603cc83b876f00aa02ac8e3929d034a02a200bc01100aa032c25e9145082e5274ac34011802e3afc0088d99091200f408840178022366400b84b9097a121a00bc4ef000237d400b8e4d020e00446cc8ebd019601ac75a80eb015e02b40dc80231a5643643ca84a30f2602d42d0910481d700046fa806b1d6a13bc00b8e4d0022366406582d501d6008c02984a31a563a7c2d08e191cf6201c17982c51d5e090415e87cf0ee656ec088c1711d7503ae0358eb5000237d400b8e4d020e00446cc8ebd019602ac0dc90d90f2603ac73d81df015103ae0008df51d7a005c726810721b21e5c0f98d611d76058410b811081530f3c0dc94fb09de39340438001019633944948749100e083431082c51d5e3fdc7598e231e92259a035c4ef002e00446cc8001019633948a2812b1a1e0f3c4948749041a18842fe4045803e0cfc76f80a8802f00446cc8087019601ac75f84ef0b72084c073801703724a040d9801f023e02a41828df0802f011475d8ebd002236640358ebf09de16e48e38eb5000237d42a5804d0426032c04380e701d6384c08290d90f261e643e587df0fba355475b8623094a)) (q (ReplayFast.packedGroup 6 0x3bc2088c7410e7e0b1a082c2612705013e02782e881f7044459a80fb1ed62f442cf839d06663a1207dc11b01f6236c5e540fb820a03ec5e84105820a2f3c08d801d15a20444476869b059a07a4ac782e514d9046e1ad8bd102362f2c07dc105179e044407d41058222046c5e5902f17a20b34082811f246e2f3208fc13d06b504168178bd10222041208dc111166a00743d08ad0822304446838bd0822304e49e88bbc821f175446441059ed62cd207dc39d27b62f3419983f30d2a3c3a07cc3db183903de24b8ddc81e7096c1308d6d193d024e0498a6681df294c549846d251103ae4f1834c819715cc98e40c7a9ea199a062c5cf260d02de3208fc90c8245cc05b85990cca14840a386bf252a389c2e392c7063a388a05bd57b147502d653783db14f902be2e592f9242902a678e8e9a812b1d2437a83ba81272ad45c84091821e2e0a041d1c902f901d638c85e50a5a15fc9608fb927aa1d343a881f701ea135417f88f70aed01be2c789bb0a1901b62dd8f6e80bf09ec174405984b63f5a027c6410a4e09cc14395db094200e2021cb0b00864ad457f40439616010c7dd8b1a8087010c44c88db1642013c172802a809f097c17e84ba809314747df40439d2a15f47e18139154a07a4590403f8bb20f3c053882b12e900f604386ae805b00dc011828a802f57342d840158ba24bba003c007151e2fac1fe83d307be0f6c5b289dd1765001e5f5801d15f2001c5b2935b0f423182003c957002a2ecc19b80170e0a1c940168c65003a0e4c57c83fd07a6412c1c18c63000e318432088891be6090c6a3402da6e2005e3148c66802b0054809825b04c237cc6304015803a2be2003cbeb0d2a38cc1308a8f000e2d94a4d8bb300170cdc46340078d2a38cc13080072b2a2eca003ca8f118e1bfc9eb8dfa800b17442e9825e8003032c0008df5000e3ae40028e7b001634ac01f802d1d6a11d420a8ebb1d8203cc02590770ee23f5400b84a5095236648a290cd0372077c02a90bb1c9a041c098854308b200549d78ebf0e1a00f200ac02d1d6a002c23a8ebb000e3ae400b84a91b32015425280051cf642ec7268d2b01e600542d18162807b001473d8017094a00b475a800b08ea3aec0038eb909523664866841500aa34ac0008df5007e03cc83b87711faa06e485d8e4d020e04c42a1845903ba1de43fd8ec10096133c00a8ebd01960834279862101ce024c7d182f30afe10ca00bcd2b000237d401f800b005a3ad423a8ebb01e641dc3bc87fb000e3ae42678ec1002a3af40028e7b0a0614143018ebf041a005a016c0011bea34ac01f8765000237d400a8ebd0a9634ac0038eb9081200fc76084391d3e001473d80cb0f763f5421a84a5095636649a281b9039a010c86c40159a56002c0038eb908f211dc75d803d1d69002e69580011bea00fc00580071d72570475b400b800a39ec00a82091d6e00b475e85691d7e013c005842b1d75002e75b802d1d7a00540028e7b001634ac0008df5007e08242b3856d000e3ae420784d700ca01fc079804920ee15fc3b787710fbe3f54a92805902d6040c3ae805f0265016675b8015000a39ec0058d2b000e3ae40008df5007e03cc83b876f0ee21df43f584d700b23ad4207816500da36640cd90cc80db001473d801504123adc0038eb9000237d474c84a91c9a55748bf404f9d6e00b475e85691d7e002c0028e7b000e3ae426b86010c3e3aec6958049800a39ec0038eb9000237d401f80f3009241dc75a87790ff6140c25284a9219a3662016c0051cf605d400a400b800a39ec00a81751a5606e40028e7b1d6e3af42b48ebf005a08d40028e7b002a0824005842b1b323aec02a80591d6900b675b8ebd0ad23afc01680051cf600541048007009e46c4851806d0b9a170a036cebd0ad216d202fc63d064e1bb2027c0051cf600541048eb71d7a15a475f802d1a5600046fa803f0372001c75c840f00ca01fc0b2804f0016366404081cd1c9a041c2158ebb08fe03cc20c9077112e00e2005c0051cf60054104800a809f3adc75e85691d7e06e40028e7b002a08240278d99001710ac005404f800a39ec75b8ebd0ad23afc00381cd2186170c7bf8484805b0014ada8e7a802b384c75b80071d7200046fa8d2b007e00540278d3c802b34ac00a8e131d6e15cc2b78ebf1d7a00046fa803f000e3ae475b840f09ae00b40b98eba80b3001c75c803dab761dbc3f58e8e805b001473d861b041a10aa00ac0011bea384c08280071d723adc26b80051cf6005475d802d1d6a00f475f820d0c3e10aa027c7e50fd23e743bc885529d900b670980151d763adc0168d991a56001c75c847b0b123af2016ce13002a3aec4cd82b2802b12940038eb9000a39ec06584a9094e366475a8055219a451485d81b91c9a00540798d2a802b07ec0008df5020a3adc0028e7b000e3ae400a879d1ff63f8c17a819705e6168c75f820d1a3e13dc76182f905c63aba00ac0011bea04140038eb91d6e135c03280051cf601fc90e8ebf041a34ac01f907701221dba002c005005a3ad2002c0071d72001400a8ebb0c0e0124695402d802a00b46cc80051d76181c07a81f9019622b43da87f700b208a200ac0071d7201fc00a8eb5000a13640fc804f1a5602dc17980011bea005475a804d000e3ae400284d900be41dc3b7806f1d6e1f344358e1300da) (q (ReplayFast.packedGroup 6 0x2fc03d8915131a046c07d423d82de08843aa80a1034608e60b685268467256c962899082df08843aa807700f601f40b9816f045324540eccf5501f505ce04d80a1014e20740cf81a30596020c0ee816d142905be110949d23ee1d5479f81cd01360284053807d02de0b8c81c81d90a92188c0db84a3039e03942788647043605441548ed72a823a0c3038f0282df1d5401a864d02de128424e84231f8e08a43aa86a502de1934967859f02e508a607087550e0a53bca8787230c9217820ecc09b014e07649e381a1093e18447c042279eaa23d2110c1d50e0a3df2104cd9f1bb619dc6e542058e3623aa090c12101cd080e4ce820180f601fc2d68531131107fe03d807f131a07f62d78976836317342e4882e81ef054403c807d01ee07f46cb8d9b0d4a19bc6d140f782a206c403c807d1b5e1a9407b41fd80f219c43398dcf0d4a36a20d8c07f00f243f46ce419b803a22720b8c2cb123e2b4ca0f86ac827b1bf429d85370a7207742d2819b0071004e009813d271d058600e8ad8827b004c0f482cd03c204f453b891705c904f67dd801327de07a416681e114e6242c1729390802707a416681e103fa004c1e49517027a05841728a5a82c304f40f482cd03fa004c1e4951705ca07847dd8a5e827b0b340fe801302c207840b8813d03fe2a74298801d0e2a06c408f41719f7604f20b0c3c92a2e05c209ec71503fa07840ff813d1dfa2a6209ec2cd03c204f491b8a96802707f40f482cd03c2004c0b08a6b11ca0b920b0c01303fa07a416681e102c2296c45982e482c3078438a901d06d5004e0fe82cd03c205847dd801307aa07fc8209313153907fe0fe81e9059a0f3ca8b82e48027004c0fec1e9109a07f44e68e9483fb1a6c34b81fd0ece3eec00341fd83fa07fc5d8959516c107fe0fe872b085e07fca028ca90b0a500c7b19203190107fe217835b280907f60fe8767085e1cac0ff94050b0a500c4db8c8083ff078454a940483fb07840038fbb18a631544db8a8c83f71a6c08141f986620a0a0fac62903d105c62b28619034e05c40f8cf2f0781078631481f503c207e400e81f122c22ada0f8c1f50e1e07c49ad90f107d2047c9e58adc83f32cac9ad801d159507d60f08fc30272007474a81f501f6160c7278b3083eb3a5494c91510c0a458408f41e18e1e078439682cc83c300740f8802503ea3f0c09c86970d3607e413081e103f604f48578b8683f71f245c491e1181d07860f881fb027a3eec0f041fba6b622320fccfc30d361a5c0f8811f008604f47dd8b0883eb0f2429b8619034e18ec4f68f2e83e3007439581f102f63a520f8c62926b651ca0f0d35b16ed036611982cc81ab035408f40d7810a021c06b80d92295077e50b8be5044630fa0eec03703b3193c0ec41db810a073a0ecc2c9039d075e043893c839f1aac91786ae837f0c6c3ad41bb84721474a7941af871a37ca086c429024a52ca081c01d02f9035681480fa815f175c307860b043a15f40f7939501124ec2046c69b038501ae80980fa8027004c5c58661170a02345c4806b0b2a079ca1c839d170e1be47c4873f1db2465a046c01306a22e2a035c69503ce2e1a009c01311b62e12009c01317121a6c9f64013917a11145c282cd027a48dc5c340118bca1c6430086cb015e13fc93186b50d6e1ae48be91af0ea246d430783eb07b608846a280d5002206341d081bd0c5e040c69c852b0a66122424885c50fe224343c840118bca02bc27f86010e32498c35b86b922fa1d448da860f07d608846a286cb0d6a03542bf857d235e06e41cf80131a7212d40e384890852004479e8409024a23dc2bd8d15092214ac3d487f10ac217144a787908027179405784ff0c021c6493186b70d7245f43a891b50c1e0fac1108d450d961ad406a81b9073e0234047806b002634543d48d20820715ec13686ec80271e3c7fa87d30026043415e83ac81ab12940dc839f227e4f3c06a85fd09de13cc08181bd096a004479e8d488207040c0d787a91ce64bb473841af9c6a4bb471741038ade3fd47388103035d03562528213042e0354705806111ee3fd40e38013021a023c83540d5837206ec0de862f1bc234346be40afa70e06fc05792bd03ae1b2c300924b12f610a4a188bee815f4af40e78723037e449432381b9073e18040ec849b01aa1424184837d0d2211d405741d9839e4e9c68391b51689075e8d78c04839f06fc9c38fbb0386179438c81cf257a46bc60441cf9e7649c20e0d019037640a20dfc1bf073e179438c87511a0e1e0a0dfcfbb128a4e1c8da91af03862d7c61b807511a230a20dac723075d06ce2fc8df283630c8c376865522cd06a62f18752809f45cc027419b879e107a0ccc3c9116d065e327847c832b0ceca884115822a0d4a0c9c64b054d043e6a5810e830b09ac12c417d80862ca20bac211076900263628008825313ec0944173893238da0b8c085082105be326835882db191c342416387b62b1a0b0cfbb01f50566ad58df282971b1c9724131878e216208fc14b16362b7c0988b19023e483c560411f823e341c58e414b823e40bc58e41338e461d549a88890826304c456f91e7204a2b02098c6b315be047c58e92e515820e4c1fe83d32696438a097c3931441047e08f8ac1204a2b7a095c2dd12464d1a08fc1390e5e1c4c582411ba3e60ea47aa85eb048a) (ReplayFast.packedGroup 6 0x36948dd85fb039a3bbc0298ea30166028c02a8d650cd605b44d1886504c2047a059c07d0e0a0cdc392807f1dd646ec03b81970071014e03e807f1dd601e46d28053028205b4059898c817700a4382816f0e4a0e4c05d416f8052000c1cd80f7079205bc81288ba82df48947a3885b1a8a21c207bc0290792245407b890f073623f49128d45124d03de478891481770cdc1e4807700f601fc03c85cd2aa2069c1f783ed1cc236141e0849f1a3e0b443538d5f230d00a605d87250052000c03f807d01ee0f4c1c98eeb061205bc1c140f780f601fc07b819d872a398207bc07f00fa03dc98183931dd503de03f83951e1102ee014800300f601fc03c807d07e602ec07b88a107be39a47798dc303a6075479c8301120d03de11e80bb80f603da014c07b005202ec07bc8d52036229a05dc01d005203dc2ee80bb10f6081443c40bb81ee00a41f991f700f649d445083df017500a600e802902f3235493a887c8053000c014830907fa0f4c35e816f84aa53da05dc39d1cbd00a607b91f700f601f405d802911aa01ec03e83f3114e0fa472a40bb81ee47dc03d807d02de02ec1f988a107be39520b7c5dd00f601f447583db0e2e1c6c38c8e5507e608641fb830f1ca6392c1b98e871c0d03de03e80f702de05e446a81a507e622841ef8ef482f305bc03e80f7033a1c644758179034b0e4c777417980fa05e20cec23d121105e61f988a707d23bd20b7c16f01f61794471416f82de01ec03e83aa82db264c77640f7800605b435386a5061243fc1848f1701ed05b635380030d4a05b20b7c1a503b105b606186a7028253e48d34141897239f2061d353123102ee03e807b00530e4c72940038282000c0618d8900f201fc03e8dab005202ec6e190f3212102ee03f80c300f2000c05d8dd702de088205dc00300f201fc06180291b122a9c6e180bb036e35ec0b78dd302da15ac2cf8dd0828302ec0148003018605bc03c807f01ca36240db8d7b1ba64c046e1814109ea090c6e4414180fe01e411340c382de00a405d80030e0a01e406180e501c613c427683f702f205040db90c124861a9c38187250e4608a40a88f61045a0822061c16f005202ec00180c302f244bc03c807d00ee2a9c6d3824d12ea3c440ce8232849b01f403c912f036e35dc6d686231b52090e2b9816c846712648b64179800644bc014903900f2000c03e8db102de36b43a58da6818705bc01480bb000601e435280c30e4a1c8c1f981511e2e3d840a08209036e05e2061c02901761a9438280c31d220504860924323c905060b7800300f601e498c40c382de00a43528003079e01ec03c80c30bb2546498c83cf247e4f1c0018077040e06749198141007105e61168228818705bc01480bb00061c1431184a314fe00d40bc81b729e208a412180c3122908b60b680790e96373c2b98d7e845301e46e38dc11af215cc4bb85e312e105e60b78029000601ec03c8d8b1b1a1d2c6c383711b0905be05d85f4805305bc014819f045a47f2014c00302de0f3c2ec802923fa07b403d807902f23612014c00300520edc1199488805300a41148307264108a60b7807703461b620b7c16f00fe01e4001807d059636aa0bac3df117505be16580bb000644bc0cf823302de05d42a98228846701e403e83951b4908a63828a7f0e4a52220b7c07705964c8489784f102dd089e6eb82218e96374a0d0c3931b6d05be0cf8f108177207405d800302de068403b849b08a603248b841a58bca05b20b7c49b1b1102ee2e6904500060f3c03d807900fa09640b780bb1b0654646c381a51a8a09c20d2c3db11e9030e1ed80fa8177030c9e780d301a2069400180770442528425085cd208a0f3c38285790282152416493c71f0202ec1784221879e000c2e6807700fe01e403e85bb1b560b248c181410af105b648483db11c5030e00180c30b7601e403f839d1b6d030e03b80030b9a4114061802303420f3c0a0816d04421aac35482c5093e15e2110c3cf00f201f4323815104420bc413f8da91b620aac33b8d968443191c0a885cd079e01fc03c82c50d4e15e42de8dd709e637243378dd482db01fc03c807d0c2205b46d586a308a905b624f8f80818706940d0816d018600e416493c729f21844a8740c3834a05b40d0803706ea0c5a05dc7230499000e05383cf00f601fc00187552b26489405d9277018624e475089348187030c03d807f044226346938006844301fc03c88f124d62542061c07b0466268a05dc3cf0006489412181d8800701ec03e82210006090c1144003879e02ec110809b0142089c00140b38bd225da001c0a71272026c05083cf037202cc001807700f601f476f8ad303ba49dc16586ff066e0cfc19880c3134653bc1df8e57281a22ec1b7811f085e0c4c6a88e4122ca4fac703422780ee01ec03e8edf15a60b2c37f833f1e7e53bc72d83bf06de388c72086071cb9088605d8221014e1734133826d124e01ec03e881d044d09b6053807b00fa207412c826d00f601f427f8f5511b109c61ed88d884db0b8c72d42679e7e0baca7e425980f601f446a8d4d0493007443e42459a8a23f2110c81d03b324540b7c07b00fa076205dc2210eaa05bc05d81a1034a026c050816d0d521abc16491910a9108f603d807d1ea902ee16a823d0176090e03d807d11e2243c08dcf5511cd02ee05980bb017a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc45388bf3234a05820a5c14102ba052c5f78141120a04ba0a5c13317e21ad40b68bf30e2e052a0b7c3c925dd05b6314814082bb18a45f9415187921b9a0a5cfef000e05443a6414182822d0400e87a115b105060a08bf317da04cc5f8869b22ce2d020a0c14107322fba0a0cbe702662fc45f686950c6e0e742cf86791e4904ce0a58bf302662fbc38b8141000e078c398414b863600749b88b410296096c56c8a7104c237cc5f641518bca2f9a0a5d0af15b105067f78bf3016e2fb4099923717dd04ce1ab800702662fcc31481e3281d04a65c1811ba15e2c52088c3c9034e3f4c2e68d5c80bb001402e844b04bd0176265805c821f096c0144075834609da001c00300e903de0018128818f000c7ef40c380063f82060c003227102fe00187688033000c00c40bd8006203a05dca9b192202f46458641080608747e48df31866096c7eb80bb20260d3416f8a31190a2f0c09280891a4502f654d8403043a04141308a3120260d3416f8bc3024a02241e48cbf079232444c580bd0bb20ff41e98403043a066444a8535115e1b9c35986d309f210f205ecc851536324461984ff017a322c36986b30d6a070c00e91e7289a2c3205ecc851866324454d80bb89fe1b4c6f986b304b63b92059d599038501fe09e957c80fb04e40f4407b81fa1e1a03bc30b010a3b3caac405f90c24a8201fc7af25110056092803e801f0f240d386190c82031c22b81f0801b2bd44f0808f14a5000e0018629002a003c0068df304b63d1c03d92e50d664b44857807e801b3d1c0068003002a003c38a872f0d32054434d807b029621a2007c07b001e230c02f8f4710a5003e00691ab00050036001800d119e003c4618013246e0d5c0a8400f801a233c00180b711763eec458400d8006005400680c1017a1c547b5872f0afa0f7c97291e10d661774007867100ee50041b48d471dee15ac0ae87a51012463410e86050bde01f42d082890c5501f600e811e801f000c7b5800f001a030405e80bf0d7620447fd87c305260da42b5815c80ef000c38a872f246e19c4a00807680f702cc03d807d1eaa0052059c015204a228204cc70106420d2409290ef13563cba03cc2e904b60d341a381250642043c027c04f1ab101de00e888e802b000c3148249114e00543d0891a802b000c4538715002a3bf44934015802a02dc48d801d10fa01e4453935b00ed01e63148002802b000c00a89811236078403bc31b10ad005600180151236014e3148012802b09240018915002a20a403b8427138a240a014c13906ed005600181b9002a245405b83031235005600180150b06242200ac0031ed61ccc09c88a68007007400a805300520d440f3892702a21ad4001890f27be2422001c015003a014c0148597000601ec03c93b51fd101fe00e884e802b000c00a8f4700fe34cc432407f9fde00a2001c003002a3d1c4104053800601ec03c8829013221f200ac0b3002a014c0ff4015a93a014c03d807d00fe243c4c88015078e046a00ac05300521d5c3828749002a173c49a926d12a101fe05d80c300f601fc03c81c50b5612c410e85dd01bb13e431840c380f601fc03e8d270b5e03741e580c31a9a221206ec0290eae1c143a480150b9e24c2061c3c711c502ee0298003107201ec03f85af106902ce029800300f601fc0598ea1107102ce699805300f601fc750890e813338344814053800602cc30080531052026449380bb0fc6235400889088177014c04c8927048a02ca04cc00300a620a405980bb00521c1403d80790eaa560c443890311fa49b448d8df3050a383443e4053816634cc059800300ee01fc03c8053013220b40618d391089030e0018077013220b4027884100521c1403f80790eaa39bc93581b081770f2c1e381791a66014a059c0290e0a02cc48a87570b8e39bc3df8178816700a4001807701660f1c04c804f017624e44d1883d00f601fc03c84b3038e10a4217812501ba001a05dc5c725dd02ce0148003047a209c07d87570b8e1efc43d807b00f2383446e81c7024a37a2029c00300f601f44138f55105100a6101892d0006212c03d8079038e34cc09289b1231625ac706819a8007000c0148f4710e500a6014881d0006014a02ac58f0a89014e029899c8053000c01488f880a7000c10040298006007493a889c80073fbc1ce8003017603dc0148053116a3e3c8428151241e2662029c8f100f601fc0fe40298b2e000c05d80f70052014c0ba807f07be4b2c455405387be22d2014c003017603dc014898d262625da014c02912a24c4c4a5402980f601fc69388b526fa25c2001c0bb00521c14392833700a60154061800323760502001c07f00f20684029802902da02cc167800307921c140ea87491e7204420b6c07b00fe0674061870500520cdc39291bb00aa02ec02981418d4e15049d040c38052014c001807b00fe01e400f81a302da1bf41ca8e611b0a1a940a080c282db068c0ca40558052014c16883370e4a1c1403b80551ee200d444d405582da01549e4416d8052175c05980bb0bea014c1e4807f00f207b41db83931b6e36f46d986a50e9636fa059c029017602cc1c9807b00fe01e47308db7033e0c42059c02900a60b4419b872501761c1403b91bb0d4e4e84a5583c30a81014e0148003017600741c9833707920f040d187250e0a01fc03c807d1dd6) (ReplayFast.packedGroup 6 0x2b72080c167020205720b3cc0926fe32620aec03102ba4dfc003812d266a3ed20aecc0302ba04d694f87af267504069b9810502c200c460440f18c52341c65240ed872628e2074caa3019700748b08b148193007458a897f154501be1b082cd00de097c12d9025003a42bc570406f803a0d84166902517f211ac1b09025059a2fe473a8141123a1644646806f0e8202544bc87892626300a04ac64f00660b4419e81c90a124c6a037d02506c20b345fc8e750282025460a913301920f1c03740c9a04a0d841668ae117460f444bc8fc305aa0212060c64f006600849e388af07a102562e88361204a0b345fc8ae11cea050448e851b0eb24594092953f0b2206eca79918b0dfa41f4a1e89b50d5213bc852408d94c22d241e4808d003a2b0c04a83d3077a0efc19082b508060d244af82da812b0ff45a4408d94c2023400e8ac2811b3f0c0d38b7d031a0f240dc86cb0e1e22fc46283fd08063a541e983e307c208742be808d056a0b4416d808901da0254a2585850a5e3dcc06340958bae15140a781ee811b0eec1df8321067e067c20183491d2a0874092857d0e6d021634c90f510265002039c70f0e9e404c7b191e109c209043ea406392f23a541fe8ae117f20db45a440418d2a023201ececf0d55000600080850de200f2017d2cd03590006378800101a6038c5118709005e010400080e301a603943a187070de21bbc3a2873d1f0e0304064950f063e025417182e10596018c2408073098e425412f8fc7294d01ce24080c9012a1d0c38387450e12127424a8e49212a52ec12f406381c6034c07286f100c500be020857d000200bc07180d301ca1bc406480730852018c24040c98de256ca039c73d01821bbc7c38705012a01cc63e8d008183038c069817e80e71c14384939700e5025637886ef0dea1bcc24f911a80e715348ab40418002038c06980e50de201042428063819207a2020c0e301a61bc4511402f81c6034c07285110b36547406f826480031bc4000913d0b3641cc470802f0002166c83987430de21bbc37a87450e7a0c54788823110be421c10b82130312060c15782b104be01740f5813524b6446401c945d2a1d00be000859b20e644f43a186f50e8a1cf4382802f1e2208c442f85dd042e53fc0c4839128f6313c3a8402f8de22382000c0012252010403191290e0a00bc65885e5192100be3828c7d0e0e3c443858709005e047c0038c1119562aa481283fd04c22e2c9b983d31482036c0bc402f8e0e1c1401785e5191500be3828f1122521bd4017839119f21a540e193610202389c0d8402f8dde1bd437986f10bba1c1463e911b0e861d1439e948900e6025401783010d4a3e140d88cd9055e0ac486a81e280e71c2c3828c4f07fa2b9c0398b4e80c7018c74a87090e0e46ac96640638e0e014c9fd404180021c2438380630bfa01040d040638002018a039d35b14f9018e38287430dea1d1439e85fd19820104a448cfd189e02547f88787214603a4664921719d60abc67b4041872233da000c7430dde1bd438286f301c200041c889bd02ce33e41c2813904321e7c63e8cf68003033c07087430de6000415782b100c6389c6a88219042216fc065821904220f4c383870519ae33246608d0119d6338466880f120aa010411f810b0ede1dc485980c10f361e9c3b6836306ce4274299807300260fcc134839f21520d22031c7070e1206840db806280e720dc1fe8c1680c71c1c37a87450e0a51ec0318217041a53fc1098c4f197a33546638ccd19ce337c0789055021601043b780c1255642cc3cd863906c6441c84e40638dea1d143828cfd198233ac6708c4f008208fc1de807321461dbc6648fe500c506de38487430e0a1c2c37985dd019616fc4a081ab03e2313c1fe8161036e30420f8cedb04bd032e383870503f9000606780e10e861c1c38286f30002082c7468b030b7e07f40f84001819600040ff81f18e0e1bd43a2870519de33dca7f81f083ff1c1c37a87450e0a06c46778333077a06ac0fecc7d00264fe20d8c84919a5000667c8cbb19a633bc07890550ede1e6c0d882170426220c0c08cc5199615f423c847b024a485c84e8cf319e200042b88407055633742a78438836333bc38386f50e8a1c1467b81b1041e0ef40f841b18312331423c886b19e5032e06780e11aa208647d381b108f211ec65d8cc519ee33cc67884dd019506c610c82110e0a1c243858cbb19a6331467b8ccb19ea03c482a86070ede1dd408f80070f3610347f3909d03724acc0d84101aaae578c37886ef02020324a6a831e83e3313c009897883db03f411d41e38e0a070c38387170e16005c9b581e30ce21ad466d8261196d078e671826103c507a67ff86a883c71c1c3828c1725c62e420b7c5d302dd028624489948137026c05089dd066e379476f940d034614d20f0c52f0bc6261a0ecc2571f61075609291ea83a73b749e541cd850237ca04ec5d9013a4ff40f541c9867a542a0d0c01328a60682027c1c9009d06de5ff894d138106c69568a40834b2f5c1308ad483434b34398419d86fe0d320b6c4571101019e2b48e3c804f009c0ba816d00cd066e1059488832f1544514414787e6051ca6e417980d6047a0bac17502f218a40e141799a0e05d65fd902516e905b6336844282c305740b68bf282bb341c0a0414b8282341c0a58bed0266)) (q (ReplayFast.packedGroup 6 0x537c09f85530626259a074c34f281a37eca7c86c881970c5409840a3a04a007c683801f01e2032c5bd801f01d22dfc0f380a316c503a60658b7b1eb617945b740cb803e0e74005859d12c221b47c785dd17023d6c5bf40b39fde007a051c00316dd01fe683801f80fe002c05180e9003e0b5402c80ca803f0004074801f014601fc00580ed247a03cc6018b7d19260f7c05940f3a93a03b6074807f0016016454f40e9800201fc00f80a30016004c91e80e9246e0d5c55040e9801601fc00f80a30026472c0748357246e2c42074d1610002007c051807f0016004c8e5950916664d6c56740a38c52007a03fc01f0c5201fc5c09025180d01fe051801f027201fc34d80cb96fa4094601407f803a007c03f8add1be6043c09a407f9be6007c81280cb293a043c03f40cb803a18a455f40c993660152059d33718ed028e7e1801e80ff37cc12d8fcf00b60ad43d082d914b9017e3208df31f9206cc6a3826f03a1007e051801f0636329200fc05f193e007458a800b0146267c3658c09204a2e0c05980c90692049400f919703861d7c4ff82b525f62f2200fc0a300be327c00f8c37133e002c214842f00fe317a064c01d1812028c58a8321064a231c5e440b38166017c64f8c09204a2e0c12d883b008102ce0598b83003a046a059c01d162a404c5e480a3133e002c4ff831b0147007458a801f186e017c64f800b154609841a386e90cbe10a421793e718bd01e6130902a80e310a4271405fa93a007c02d82b511162a8a02dc641222210940e740598c8205b200fc059003e2f2460483db0016017c551880b00b5017e00f80cb1791007e00f8ca5133e002c7e78c9f06362a8c00e8b1504c204a41a386e90cbe10a402388cd009d007e00f80599f9e327a027c3c9066e37941dd93f32a9d011e28589e4803f007458a801f154603cca73804f0d96267c0058c090eb60ff428a815f07a624fc0a8401f803e007458a80410016011c4ba82b104b6302480990af07fa2f249ee8b82808f007c020804705962f22023c6cb0016002416280470d661a946f694b929462e0c23a8727054a1782023c01d162a002c8f38b83235a1ddca6c401f8016007c87b80c8803f007c5e480e9003e2f240058763003a016458a401f8016007c02f8047014e2a8c21491f100b7007458a404780be01c4027800b07921b2c2ec899f22e201e48ca805b059e039c0cf804680f3126402786cb133e002c068807905a2193c19e93ab2a1d01e61e4875b1eea4fdc7d5407189f20a2436787c10d66333c0e1405f801643dc551805b05a21b4435986b5247e070c00486d5009e267c00589a51f7e01c46f28b83003a4d6c58a405b8da2008635986b50165007e00583c90bb2017c010801f0e3e1b0c0518d5d00b613e4247819f09921b3c7ff86b30d6a0b3c059405f80160f24328899f00be0a8c33f8f2f0782068c9eb94ee80bf267c00582cb0cfe3cbc3688edf0d6624ba02cc0152051013e00091c1001703b40ae800b17064094097400b81da057451c8133009e30dc0058c5f26764a7c99e842904b619ac64f400b82ba03b40978a390266013c8e88bc9186e002c64f8079154601646f9400b82ba03b40978a39026647445e4810500162a8a027c0ed02ba267c51c8133025e013c02f85910cfa3234728803306720a7464f8105154645b492d405f81da057451c8133025e317c8e88bc902ce327c082805f1545059e224804e82bb3fbc0274133803a013c0768fef162903060608c8c825f013c0768fef181103b6314812f01da04cc09ac7a1168904ce076812f02ba40944f5813516c504be00e8add0c52409455f40c180022a1c913838701810406951825e81e340bc5c0404f809e40bc027810118023024078801d15ba282495c88db0265040600e81011932047c519812f02bb236c078412f800e4acc63a410182024dfc51c410181e2236c3878101025e3cdc50d412fa57218a49938fb0820300744eb82230c52463455f40f18c5203b603782cd16f9013e02780ed01e22f1c603929b146d03c602780f101da2e7c504801117e903c6076804f01e227ec0808a39025e0fcc1ed81970bea0e74786412f809e03b407881011a0e28e2080c04f01da03c44fd83db266e289a078c22301e2409494c8d07166503c6111902525322ccc3148bc881db007408f804f01f630048e88a32809f013c08090251801013e076810101e2013c00e812f26862b72097c3232686301c950814103ce30149c38bf4820303b40278b7b26fe2d12078c0ed009e00740808add181203c45a2410182020f7c0978fb1193104be00e806f26861e8408f4101a6fe2dea078c7a100dd03b602789eb204a2822027c3370c52013c51c872501e203b41c292db14860ef2078c3d3009e0ff4504404f800203c431483370202013c604891114ea05741e983ed07de3b7c0b48f6f003e00d439a92a71809013e3148101066e013c64c8a9d0e4a059c00080f1009e18a40808a9d131e0cdc1e983ed07de3b7c0b48f6f003e00d439a92a71929013e31480f102020cdc0bc812f1a36013a0aec33723aa4b6c0ae412f9546218c0bf83d3254e04bc550417f8e4a0cdc9b183930e8211441c24179844607645518a9f0e4a0ffc1e983932096499c550828d0e2e1a5433d415d8e4a05720b3d1d525b605761c9838482030074080811f26fe) (q (ReplayFast.packedGroup 6 0x4bf402c404380aa3f3c12f825b22e6190400e80b71a8e10a452a844100b24ad402180ad039e0ad400e941314a102b600e85c7266217740ac91e11579010e387801d0e5e351c21480430bf2036c24484af0d9a02c41fa4055803a04f4a4e805502963f0c09c90251575017e8b9949d00bd01560568133027a527402a917301a23f0c02fc1391a8e295402f81a3067e0f241178ff081a33f3c09e40ad82661c3c09e81410c82054435994db1dee47e414d872d027a45cca6d864123f237cc9328955039a52746a383fb21ce034405682351e51054609e9409028307349d98548827b00143f6801d000a4dd202ac86f000a01543f68133803a4bf408f4055a93a18a402a411b945604b462840eba15e404c07540d9927e10f40a840998166503429394e9078e149c165813280e7191caf480d101c20b144a340558c823f2404c4053846a4d9a009c51504a6004c49291f4802703644ba40058c5201cc00985370a721bf40fa8005059a076c09e40138c52046c00281f500a6097c0398013136601540ee84c519863c4208dc00503ea014c685825e80a7096c029804b2bd218d432e4053800a09ac13c807300a618a402ac0550025030608d815e80e707d400282d50ca21cac3148013059a05240a08fc30d361a5c0608bad16ba2f8c323859b00e62eac40e81711bf6188c94a848280e70f7c039414183ea18a400282cd028205c440e83cf01da1bfca0691c50c461c3c2ac8730828318a40b4814112b20b34002801302920304387902910fe151c39841418c520b340028013029219440a088171f8505a631482cd000a004c0a48169165e4bd45dc4169885e25a431482cd000a004c0a4869b174e409459d41658baa54e48cf4147872205940c081870b3633fc1158db90f8a497206cc0a70a2a3e4ca6286a5278d01f62de800a800b18a403e814701b2469413080050bda0d1a0b3c943001503660a380d880fb18a40a380d91f861a6c03e8a64828f0c0c314886f0025036e56b9035159903667e180c18e5607ea024c3c91a3a0124023804e80fb40949ad8a7a80a7096c06c4005860600141e4807d00a6174c0b0813f0c520074395870f0182036c77e817c81b71944ac78261215e512a060d02514b101f60158052800b0c0c03e80c1000a014a060c3c9003a1cac02982351f8604e434d813f02fa166c99c8125292e060a03ec0c100fa50a2060c651003a096c1e485430e562174a1481390d36004c2e9813f046a51f40be9579069a049465f40999be645cc007814680b32ba44e9812b149d003e00780588037305c0b38099003631b40b78a4702d2030204cc16f01b5006e0b780db0b9e1644060875900362e441ef92088037006c63d816d003605e4060816f148e0e4419b85910132173c3ac82ad02fe0f4c1f783ff240a292410e8d9082ff4d8451d40c1803605e465b902507fa2e441e9833702fd02660b7801b02f20d0c4dc8099018232dc81283fd17220f4c0bfd36118f63d6c0e1416d82f205b40bf416f8036322c63d87190ea2006c64581790792002c1e9816f07be174c09f8b91196e4eb43e381c282ff322c38c801b18f61d420b4d33b026f10a4924401b8036291c09b8403043a0074591816902fe31b499d929f22ca4a2c214825b172215f41c8883b148a4d9a0bfc01d164604dc0b489b90a6e171c2c88bd322ca2e441c8834d04b6497c1734169803605a209bc01b01b704dc201401b9916305c38c819702fe2f5c00d83d307be036c5c8401b8792069c4dc87510bba49e47698701077a0c2c9ac82370035065e6458c17195605bc811417f873e305c0bcc97d07f905be65583d312fa0f7c5c8833701b605bcaa740f381e605420bac5e3287e4f2a0b7d42f001505b61e983df13ba2e42060c591018105a65238125025a462c6364167803a2c8a0acc15917fa059c18d8a7282cf059c0ac8bfd02d24dc45a1416982222fe400e935b15b505660b3811117f205a434a815882d3059c2108159873205d2088cfcf02ce007456d8169140e37cc12d811117ee05bc0b6411197be007456d8169140e37cc12d8167205e2ff40bc864109fe05641a68b9d024a0f241a386e50222002c9f18687015e05820bcd27702db404c5ce41699be6096c00e8adb02ce4a7c0b090af00622d0a0b3cbff02d22fe40b38fc2802b404c814825b002905a65ff801d15b63f0c09c87a11685059e09c869b0d2e004c5fe835702e900060008f7c82bf000439a415d80020d7a0a4c001247904fe0008f00826b0004696413380024dda098c0012a1104be00090d2825300048e0411b800242aa087c001074903ce000841a81e300043a440b380021c0a03bc0770b2646a437c8739073a01de03b88a9088e50cc3de814901660fe424485d50b2a1574295924b001628bc0fe85a681671754223953907ce22a403b924b088e19140fe85d50b2a157437e852b00160b24a2d86ae8147519408f4077888e4f9c2ea84472a720e442ca87bd22ee0524646855d01460a744ea94b521064f341fc82bf092a42b403b86aa8147111c28c8486811b172c005407f80020f240468f01171d007e78d82471e4d002e00580a317ea02cc6009263003e40bc0518c070d661ad460292df0369002e00e807f01e2028c56e801f0b3e028c5fa8719168a002c1ce8f8f155a30145f492d681e3028c60140ed8596) (ReplayFast.packedGroup 6 0x3420f6c31b042e07bc2f2860e8153006c31b807709f2012c0f68545003618dc32f80a9012507b600d865f02ca12d40068261038b0904201403183220d44018807708f60bac1ce8aad03da495a0dec05b049e157a0c8c521089a06447f7801b008240940e74191889a11ec22781910b9e11d4025915f1f6a070c054c29d07220acc054826b052906462908fef00360104068414389ca033206ec68725961c5c244957b038503161fe824700fe0314006827f05b60ad41e98403043a0f6c1ef818702f20cdc1dd87410e8e3842062c27f018a05f49b6828e818b091c03f80c5031a09fc2e8806f050606440c380dd00420ad416d81bd0805037697286d302f213e419b83fd08060f4c10e81430779031613f81c502fa0314201821d03fe037436941ff82fa1acc35a81c304ea333a062c0c5206a061a062c27f080608740ff825302e2091406287410129094e12987ac838b09fc037828f0a3608740e280891f26122413a85af03b50a0e046827504f509fe037937f023d09f608f81db02f64b02005c5bf001509ee2e0800a84ef170c00542758936002a139c49f001506ae0d5800a84e31284005426d8be2002a0d3c1a7001509a629e800a84cf14fc00542518b9a002a127c5c9001504ee1e6813a8137093c12840818102026a041d1250105016668d805884670f2411940f7886203da132cfb50ef5094614e8250823b0f1c08e425781ca505a123c247063605f2123c265048e061c12b86b300420ad41d391e702f1095e132824704ae061a132d49d0036097e0e180410841096681a819684af065c1ed874f0e32076a12ad1e70385094e2f481da848f1b1c0cb81db048e1e32126d31303b5092693181da848f0f4c1ed92e5030e27740bc42458b223232121d035015909060d082230281019e0338243048238c2121c66f048d019e0338e310ad63d3a120c4130ad619c47a640bf9f3a02fa11fc3250646040211ec15903d207748a781e28477390c0e14165837209840dd4087a68a0a62022c3c7012a021c05284bd00720594089804484670cfc4a941c787a60cdc1e083fd031a02bc10681c68463527400d422fa57a076a086c261069a04348154005800a56c200dc0050035008600280208123001404841a5800a0692112c00504490036002800c845b0014a6940bb800a02ea0efc00503bd03e600280f88127001404940ef800a03ba05ac005016908a6002846c838700140e14227800a4aa2110c0052b950866002827c842f00148ed4213800a38e2108c00510290836002894c841300146274205800a5342101c0052739080600293bc83ff001444f41fd800a211a0fdc005135907d6002898a83e3001462b41ef800a32420f4c00516f1078e0028bc283bb001464241db800a2c320ecc005175107460028c10839f001460e41cd800a2d7a0ddc005151506e60028af4836f001461941b5800a2f920d9c005187d06c60028a16835f001452041ad800a29320d0c0051395065e0028ae6830f001456a4179800a2b220b8c005160105be002869c82db00145a74169800a2db20aec005152505460028ab2829700145544141800a29f209ec00510e904e60028cb0826700145c5412b800a2eba08dc00514dd04460028bdc8203001459e40ed800a2eea075c00511f5036e0028a6681a300145cb40af800a2842056c005140902160028a9a80ff0014529406f800a2782031c0051461017e00289f4805f00145124029800a31ca009c145015d0016014801300ee18a4017825f04b6017c002806f13de29847eb8b5880bf00bc02f825f04f60014031806f0c524b62031c02f00be097c13c826b00260c6c2e780d722bd017e03b801280bb4a74005405b8a6e002a02ac337016500be009802f00870f3ca8b8a00805f00a4002802f091600a4002802f1f8604e402190251709010e00280291f8604e474a8fbb1c9e2dca017c02b002500a646d8013805252743148029005e0f3c0d085d3046a454c2cd804304f2004c02a881d01da06640b88f2f19d213c48e28dc4808700a401781a1046a0f3c02e801322a6174c18d804300aa20745d0817301da4e944944055803a001403140138d26004a017c02f00a9016618d89fe80ab0014014949d12ba0b54021872b17da015418d8c6b0c522d9c037832307be3f0c2e983cf069202140928bb5288605cc0ae4055805252740028bed0e1e1cb40038005005252748758b668053015402c80551be6096c0218f6700b604e40148ca880b701fc02a40299f8601546f9825b0052010c7e7805f015a016c15a82d91be6096c09c87a1253e2722056c0ad00be01540e693b3207e00a402195730bba37cc12d81390e1e4a7c95a875102220f7c4f440ad80be01546f9825b0272010c00e80ea80bf01547e78d47027245cc01480b700be0fec0a085dd0e1e4ad43a89057022101fe0d78042805301548b986410e1e02dc02180591be63f3c6a3825b085200a452c8b510e5e04ac80989e7165e0fec02f402980aa37cc12d8029008501663d0804280ab001402a8bed0c5240945b34055805e01542e980ad0c52001402c807e815b18a400280ad166e40d45a440ad800a016681294111ed5015631481a0805f3a5402180050b02046c0218101000a1cac01780430a2a32b49444043827a5274314801d0086047c02a8fcf04be096c3208d470852)))) (q (q (ReplayFast.packedGroup 6 0x9840cb83fd204a0f4c2018179002e08749a582a5013605dc1c540c98792004c064824b032d0326009920b068e049437480c9036a0364419805c819340ac214842f299e017205dc6ff01ce02ec1dc86ae8177016401283c90ba6002c00d81c901761c04190833101920174297812903aa4e2a073c059004a0f242e9800b0036122407381c901761c0419083310242032402e41218a5e0484094c1b902ca0d1a090c42f2716458c25940e78912002c0c680e71a4e0172073c01d031a12242e9800b0026006c2d693150a5651940ed40b980720b44a7786af09e2033204dc3c90ba602ec0d1819f2a06002c09f805901ce026c36182a329de0eec3578313017242c427880c10846033204dc01d0792048404d845c82430f24a818121004615142e983c9027e002c05d81a301ce067c0c6950300ba1eb42ee862b1a4e122409441218ba60f2409f8059001602ec0d180e7033e540c009801b02420984015805d01b240ac21781b48243005c090862b028604a612b8dfe8243562c722401782fa070c00b842081cf0f24a81801b00b21bf431a86470c9a193c29a81c30d862f4c09d805d02e6036411080170cb502ee1e485d3001604fc00e83c9077a0f4c02c931301760562059c2610499020600e8196802701640a080130ba60f2409f81510016021498993df07a60f7c35a80db275a070a02acdf30035004e02c80130eb6052c00586cb00aa0cdc040957b0e4e191c24493c30165020619b83610bc601641e481c3248e0f4c1de818d1f66084a02ac05900aa0502009c0590282052c00585e30026478406d401380b2052c00986b324c60212009c0590252004c27c86df0421004e19b812900160d1402e852f00b206ec0a0813d010212243568ef70d520b4400d80130c9a03640f2813b00fd02068c9814a802701640098055a04a036a009c05902960f2402a80810bc6004a02ac059003605440ae842f0f82070c393864700aa14ac112854c81b301642a1800b0a5e01d40dd938b204a45d409280db0afa0e441128235031501d603a80e704c2002c1fe802507a601d4815834d0a9603640f08515042d043e31a86e10d0d039e13090af039a0376217902a80eb0f2419b83fd07a60eec15a91851116006a02ec0590792057400e817102c2017400d8261215e05a419b824a80bb03740e1805d0ba600740b88059004a0f2431f91ff04b609bc33290af02d20cdc39393e5267e04d408792df00e9037606e8029004a0f2438b86b502c2483c3a7812302d20f4c00d8337077a068c52a40dd80b2057400e817100160094098800f000e006c2f1819928da4d7a02ec6470016001c2f183c900ba122435486b30e9a1d4cab7871b07a60634903816880bb002c00385e300b902762f192cb03520284890404780b205ec07381290bb2053401283c90eb6003c00d80dd0296098410b902b069a0cdc2148125077a0274023812081bb016401281290eb6003c00d817b029a0664094875b0792009400590db0a5e03740f086fd0c6a14d42bf908b032a07a20ccc05900160f240ae935f06421b9436b83bc82f704a40a68059001600940c6875b001e006c0cc817b02ba4d7c2f1946a82f705ec00541998296001c130852f205616b421484890a2e24ea0bdc2010f590536005814d02f61d6c094400b834e002a0bdc01d023e178c0a6817d037245f400e817a829b007408f8171029a063496281a6829b0164012800f003600740b8800b0a5e05340dc801d02e205ec8ba414d803a047c2f1817102f628d202ec2030b4d002e01283c904a203c402e814d039209a4005870104ce0ef41e0803906165332005c3c904a209a40e4800b0c42357c0cc8038829b09b4139824480bb0944073805d04e6091413b84f70299039e1e482cf07820efc37f95d080bb094413483c90392039c6af8f971e5e00e41e0805d279e0e5a073c0e720620912073c251079203f407388070416207c005426984d209c413b41738282073ca238196817702ec0ed40818792545c2eb81a700b609dc0e489ed04e23dc202cc081033e05cc02c948880a70e44029417382e637c20bac161204a05a20b9c1750662091c190808102924ccc0128173174107e6845816c810305d411a81750ba60f240f58929024a02041e48edf03f20c841a4824682eb05d412881bf837e00020bac3c902ea09ac1658edf077e1bfc1e9831b1bf604e435981a884d705d41e482cb1dbe0efc010833707a606a410b4175863605d409c82cb00424f7c0ee4175831a09ac0c683d302e909ae48f84891d41094e00e82468097012c78f4245834e094413d421783a24094099412f825e403a0ffc25b23fe024a0c9c05f13e604020c2c2b5004237b2054c68b0385012e79085a31cc500c602581e70061012e227818508ea00c4054804b05ce0a7c1b24185806202a423a801d048e173c02582e70326502c0c28563047e4572054c1ff015201dc89d41ff806213ac2728cce83db093c03e4191a64a0562054c0770062113c23a8513087e012c054824f289e48aa054c0cd2af500c601881c3032210a4054844d0036010409c831b003a047c768814a815302a40188429089a07b40e1801d003618dc0cb93d3028107b6018844d003602a4020831b039d02a601881c3032211d427c804b0852409400e847b089e113400d8041015207b42a289d50636) (q (ReplayFast.packedGroup 6 0x27e035800f0076082404c80ab01b60734a3d809e815708248128051839e05b438d805102421d3a04fc74f0d661ad487a81c3056a191c4aa86b100361224217896523e10266104800f00d600ec04c81cf02da1c6c3a786b30d6a43d490d81c281330824035803b079e0094394406b808e076201dc03b003201a600e81868077007401d40518e361d3c359921b074d00ee0cb959502f1003e00e80b90076014408f8069001e08bc0c34069823e01bc111827c80a302e481a80b90076014400780ed015603ea028c03b017201ac02880992676018c0348c428133001c04c81f080a302e401d806b00a2001c9bf802e80a30d8499d8051035d011e8128100807702e401d804702ba01140664047807600740b880b7003601ac03c403b8172007404f80c9030e0f6c123803b0bba011a064c0b7001603140ed85dd0e32026c3a8833707a605fa04fc0b9206a02dc00d806b0192009400580cb013e046a065c7590001027e05b809e819301ac00e933b205602b4130804501dd02e605c80b7003603240ec801d032e058495b9013015e09840a481408173058406481d903a202e40ac40c9803a065c0b0806b008a056429680c9016e4aec0e840c98282027e03c801a80d700740358197013e050402281d90192083481440c980d6027c0a081610196020c0da409f80d600740cb8429013e003c0ec80c92025027e00e806b02c208340ac89c1026e0742035c09f001e01ac066d03501d901ae04f806b003a003c0c3886f023e076c05cd1b5000501ae04f800f00d6032c04180b8819710a49c640b9a06a04aa035c09f0172003c065813700d5032e04f80b90852096c335801b001610bc13081bb029602d463486b30f1a021205cc0cb01720212065c01908520304064c25b04c20282060d013015702e40f1409f8636027c09b8429015602ee9bf806301734df400140ab803a047c0d7814b26e64a7c052c51f0035027e214802f03e2027c09b8006813f088c2f292c10c1e15f427c848680db01b407d4099a6fa05a204bc1dd03c6018c94d8158806f404c01b834c800b001406a40959076070a041c429085e020a043c1250b2a06f2041cd47003501b611180ac80b3096c130805480af083c103818880a3000c0314045863600e602c8045066e3b7c01c8ba100da044c02b805080db00e45d082b100720b2c1e3804527522e8419b80d700da060407e855505564982036c0391742011419b8edf00b2046413c80508073011416583c713ba0164044808300723be403680a5012e021c0e3406d80b2011401c8083066e3b7c06b8051023201b404f814680db42ec0c04051866e3b7c16583c727524c7c06b85350472543c03680c080730cdc76f82cb078e4ea406b8113023a014401c8535012a543c393809881070e44022d47b008a020c2a983d30596176c37f8df6808b020c02c804505962e840cd948910ce085415881150301020e02c82cb078e247c99094df077e1a8427880b90596537c19e833f2642247c27883c7077e035c05d8083035602ac05281d6815702ac01180cc81074c8448f84f101063e0205dc2cb29be0cfc1e383bf01b2247a022c2cb01ae0f1c06586ff067e1abc05d83bf0192011406cc0cf012e55741388f2e81930b2c37f86ab281a02e606b8ba105563e0418c80e90dfe0b2c3578083017206aa05dc2cb01961bfc355940d0d5e035ca478823076643b40b3804517420aac07480b98e223422022c08709320112046c08d04ea130a02fc05f204a02ba050c66b0035026e0cb804f288a031203ac019022203e41fe81ce80bb458400d4049830a0e9a01dc03b07fa065a023cfaf0ea205e438b8a03038500ee05b8197018a0f6c0248186806f02b409680ec804b00ec12885d30bae00dc00c8047004a03ec10c8e08804b09442e98037008e00ec01283db03a238242bf8158808f175c01b801904a203b40b083db004900ee00c85d9025640d40da40258ea252443a886e3004900de2e9820104a100962d380a10ea500660058641002637cc12d828104de0b6415a82330d5e3da46a3400f80b20094007800b802601641e4801b0092011c01b803b0016007402e8345029e1d6c03a94b7013607ec0d9811f068e25fc905902b0dca04241938429085a00649ca820103ba1fa42be874d126e15d204dc14f296e08040a785d70b5206346af9419043a4f149ca40758036008c1308197023e178c8f08093089e16541c790ce80bb007400580490026006c02e80750136043c32f82610299026e02e801d008e006c110842f01b206d201bc049001600dc100809b28f602e41a2875b2af612247ae819103d102e60058037013651ec00e864700ba1a1c03a409b809200dc0058201275a479c1e982a0806f070c023801b07920074012800b006e026c02e852f0e2e26a403a92c50642074a03ac0490036004c0e88075023d00de01980370c9e02e204dc0490036004c0128f710c9a02ec04d811e8177364ca38409b801609242f186b30d5212247ae81da808f012403b8046809f05e41ef81968093007402480bb0135012600e801b004a0f2409885d301e2004c06480e700ba01d400b8009204a05e419b8727009e0ff40248f7507a603ca090c6b50385039e02c802a819301640cb802b0036004c130800b00ba14bc719902b0ca610a402481f8813704c4009801b0192) (ReplayFast.packedGroup 6 0x44411680050c1e000403640218c02004c00d80450006016c1278029257a07d401091ed025e08f40314039807e047a01bc1630cb5005e009801b002e00e2009c04f008a076400e8197006e004c05740378006013c02280370006013c2eb81be809f006c0a0804f0016076400e9161032d013e00d8029036a02bc027814080ab0f6c0f1403f800651940a5402b8412064a012c0450056009401f931303c500ae0ac80af235e0762008c0110056010e0218002806f175c0a282350b22510c4cb820f030500ae00d8011001600dc01580550006078c13085d708b6016407d946524c638cc37c86fd0d6619bc054405990a2000a02ac02b00ba00da028c7190ea217742f481668057004400580030282046c04292bd0056052a01bc037003a091c03f4037803a004416a8003005600440058187032e0f6c00181db0036175c01b4015a8f6026a009c325000605641a491af010d0046009831b00260114008801d048e00948e8811103c6409438c8101002a1d3c95386b304a9005600d83d307c20f8c00a82a508b634249b0403f83820ffa012c04504850046022800302b202bc0e781d9235e004402d81d104a649f400140138052006c0098025007e005c05781b5009f00740cb804984c23f5a00bc01d07a6006c00b81ad00de0f6c4bf805f015a4eb40204017803604141ed83d3009e061c9d68016807f009400983d30036050405a808502a206841f083e307be036c00e807f275a005603281c30082118c2308014804b004c014801b007e05041f083e3003a06840dd814100ca000c03f8127004a0974131804908060874120821f029634a43ac84af09f253ca024c00300e2003c0a5824101ee183a012c003010a40ac0128071262a052c2538241234100fe00980290036000c01f8063036200740378261004a0d1c03c93150bd20ca419384ab25ce417c81e403f807e00a40018049043a36040ef4049880606d201fc03f0852116c0018595090500fe365801300ca006c01f81f7209a4d1c26880f5081e054c15a82f71bc602f4804880d0fe601248cb823a80931344232816f0a0e19bc931403f80363f5c13084030101004e01f80290092000c00c8159015e06d438c93132046023c3a881d10bba01c400984890965006600d80030032018c989801d049e016ca32806e8033006c0018fb10032077400e8591021a076a00cc01b00061c649898751049e016c2ee9465003101260018141010a06841ff87191f6208743a8814b0bba491201fc01b000600e40a08085027a054438c931320464a9c3a8824f00b6052c0e1801d0bba15cc2c8807f00263bec5e982710077057c06d403980060ff40ac9313049e016ca328080806f4c4c811805b01450056719825d04c6005409380c2805f46b40f4402980ee000a012c24f00b6518a010c1c3036e07740f784ff00823fe2009c05b03d9003e0a585e5010900260248132800b03ec27f812a8007003c0018103000a00240078003044e40a401c8110800b003c0018103000a006c0078003001205440d69373005100160048003001e06b4014929f0012000c0078227007e00a2001c003000a05040128009015e058499d9373253e10a40524005804a0d0c0048003041a003c814803903b1000e0048025000600140228036800b0024001802500264a7c0fe81a108060b6405d83fd03ee0ad416f83e1033a008404580c709fa1b4a001c013001200941a1825b0006260400d82610452021407790251f72196432b80930cf20252001c009008a090c01280450026000c09692a1256e4a24375812b08524e2c0504003804a004c09692a125164a2400186eb0afa10a44e385150119000e0969165008a00241a180050006025a009c03b04b6004c0128009005e003c01c815d020a015201dc013004a0024017800f00724e0c0ae4013804a0d0c00980ec804b020400e8009018a17747ad91e1038605e41fe903507a64eb40c34019803a031200ac21f0805004e0b08009005e47440b84009803a006400a8013001202d41fe4009801200540098051007600940768059038625241184059848e0164217883f20550166aa3801a804b009412383cf00a60062004c019002a004c0048025037204ac0dd83cf00a70f6c3944019802a004c007803b0282076400e819720520494012800100a61d6a00ac019002a02040ec80592025005600c803b002a00241fe83db040a04ac04183fd07b601a44c09289024a100c10e83470dd615342be883080d30d0c00d81a501b9005600c903500d10026004801d04b20054320800926f2404a00ac009064a005401d801b00e6096c130806b02b901ce8098008802b00740048015048d002600e801901da003c028803b001201cc0e186b502463f3c00d407380e6022400c811b25be069416f40738032046c012801903b2061c03a8073018203ec8f385150d66078c8b893df04e901d60e186b50246006c32086691f0609d49ef81e280e7096c6f981a480130144a4e801b04be00640c380ed01d6076403a80c101f601cc004823724d2388203ac0a7079e00640c381d90076009412d89752a3234640928ea926c101ae00d883b010a1c740e14051801e01d201dc01902ea0824007806b00a200ecaca80d08077003c01d823f00d6082404c80510156036c200949b0752070c0f9809f094a02440ff809d0339))) (q (ReplayFast.packedGroup 5 0xc005801d001a3c5c23a84e7219e538c01a8023294605541bd400d8032143c00d8021002e0094013800b090600a440d82eb212a29e40b5837b001a49bca5440298036008400b80110016120c08b86f70a163e0a013c01b00221bec001819b1be1000e00886f70036009c001948f0aa600f2001c02700221bec00987410042000c1dd83bd040e558403d4027802e008415b400380360064012801700420074aab956101fa578c836903100060034239802d0565000e00e800302d50096010801b0022006437b92931f92509c005400d87e6009c4b980b100ce3b5a005c00b001900066ef800080434214000401b9f6a000200cc73b0001005e7c78000802b167c00040139f120002008c7390001003e1ce8000801700040f385970015003600086830002167c9ed832b090a1bdc243904f1e2e105407280d301c6099418f929329724254a54837a80170d7482780d301c60992004c0010b3e0cac9ed84851a0e3e2437c904f01be3c5c39f80d301c601f492b82650096072ca86400582c240945b04003806629a44b140018002236c0014001800200342f485310e32007400280090016004c008801b262640142d385a907be0f8c05a8187034a0d342bd81070031003600e80050012002c00080130036015404281e303b602cc8094009803a003c0098005000217a438c80110a6215ec0ab8f5d09124f7c359800d07be0f4c00a800901b50056000801b001e17a400985310b521c64008857b021606349ef86b31eba00341f183db07be0f4c00b8019018a00540c3850f066e063c1de401980c20984905902b068e01342048327017e056a007c005003600a40db808500c6007402481da801b0014000801326260064042400584a6010c0008025000a0114009800100220f4c02a87190a6217a49ef8f5d0af61acc24481570013086c35440058026010c812804500560006000831b0006016c8f680010006004c002936d1b0100160098005038a052a002c01b0006016c1279465003a000c02d824f002600a400d806f0072003404392d4800300040028009002e00a40a58211001e0904307400980260004002801b0006016c127858f22d22f4c214843f002e04f40a892d30386409401d40058006016c8f64001800a000400983db0042077409c871929361d3c0e186b323ce0022010c0130006093c01083cf003a014c12340218006016c8b4843f0852093c2c78bd32a7e004c1ed80450036035c01b80310bce01440b381ef0bba01040af802e800b0004009801b008a000c02d824f01d603ec088858f22d22f4c214843f25a6070c0af804680030114001824f002600a4300875b0042) (q (ReplayFast.packedGroup 3 0x54002854300261d0439f801b0002002c00480030042007492b818b00ae515c1758007097e07ac474400780160024010800105d6033c07080050a86000c00b801d0316015c867921123fa0c7a002c01b0002002c00480030042001c002807705d6495a003c01b0002005c010800d000e00440b0902516d100460b09387204a2daa006c0110df2004c39f801b0002002c004802100ee158c2ae82eb227e11d488f8031003d002e00d84f90015000e00886f900261cfc00d8019002e008400580ff001a000c011850b206201f478b84b70905008e40d82eb227e3ffc03e400d86ba01dc11594e28007006c01080170032) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36473 : (runProg 6 (evenMask 217) (s36473,get4 s36473 0) p36473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h84 h88 h96 h100 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3732,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z722 7),Z4974,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160),(R Z5625 u96 96),(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160)⟩,⟨Z2454,Z7139,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4276,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z906 84),(R Z5259 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z5797 u107 107),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨Z2655,Z7420,Z2655,Z2655⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4430 u96 96),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5380,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2045,(R Z6702 u116 116),Z2045,Z2045⟩,⟨(R u121 Z2963 121),Z7677,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4603 u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1388,Z5485,Z1388,Z1388⟩,⟨Z2245,Z6917,Z2245,Z2245⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4055,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,Z5016,Z773,Z773⟩,⟨(R u65 Z1701 65),Z5710,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2490,(R Z7251 u28 28),Z2490,Z2490⟩⟩,⟨⟨Z290,Z4315,Z290,Z290⟩,⟨(R u84 Z948 84),Z5287,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1914 117),Z5829,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2757 117),Z7495,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4451 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5405,Z1235,Z1235⟩,⟨(R u100 Z2073 100),(R Z6776 u68 68),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3034 57),(R Z7760 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,Z4650,Z629,Z629⟩,⟨Z1459,(R Z5514 u96 96),Z1459,Z1459⟩,⟨Z2295,(R Z6969 u116 116),Z2295,Z2295⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z5040,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),Z5738,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7295,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4346,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1048 u53 53),Z5320,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1965,(R Z6018 u68 68),Z1965,Z1965⟩,⟨(R u117 Z2855 117),(R (R Z7595 u28 28) u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u76 Z477 76),Z4544,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1282,(R Z5433 u96 96),Z1282,Z1282⟩,⟨(R Z2131 u107 107),(R Z6853 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3203 126),(R Z7794 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z663,Z4703,Z663,Z663⟩,⟨(R Z1498 u125 125),(R Z5554 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),Z7002,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z5216,Z882,Z882⟩,⟨Z1779,Z5768,Z1779,Z1779⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7356 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4386 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u88 Z1103 88),(R Z5346 u96 96),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u7 Z1997 7),Z6390,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z7625 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z4571,Z519,Z519⟩,⟨Z1341,(R Z5464 u107 107),Z1341,Z1341⟩,⟨Z2186,Z6889,Z2186,Z2186⟩,Z3319⟩,⟨⟨Z695,Z4950,Z695,Z695⟩,⟨(R u63 Z1562 63),(R Z5602 u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2403,Z7048,Z2403,Z2403⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4983 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5630 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z7182,Z2472,Z2472⟩⟩,⟨⟨Z247,Z4284,Z247,Z247⟩,⟨Z910,Z5265,Z910,Z910⟩,⟨Z1871,(R Z5804 u107 107),Z1871,Z1871⟩,⟨Z2659,Z7428,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4435 u96 96) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),(R Z5385 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2056 u36 36),(R Z6717 u68 68),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7735 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4615 u107 107),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1392,Z5491,Z1392,Z1392⟩,⟨(R (R Z2266 u12 12) u36 36),Z6926,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4071 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z780 u12 12),(R Z5022 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨Z2501,Z7259,Z2501,Z2501⟩⟩,⟨⟨Z294,Z4330,Z294,Z294⟩,⟨Z969,Z5296,Z969,Z969⟩,⟨Z1928,Z5840,Z1928,Z1928⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7525 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z450,(R Z4460 u96 96),Z450,Z450⟩,⟨(R u57 Z1245 57),Z5415,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2080,(R Z6806 u68 68),Z2080,Z2080⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7768 u28 28) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z638,Z4655,Z638,Z638⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5519 u96 96),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6975,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z5048,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1750 100),Z5745,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2547 121),Z7314,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4351,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),Z5325,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1975 u118 118),Z6222,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2876 u127 127),Z7601,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4554 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5437 u96 96),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2145,(R Z6864 u68 68),Z2145,Z2145⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7825 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4922,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1536 126),Z5564,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),Z7016,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z888 u20 20),(R Z5222 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1790 u36 36),Z5774,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2611 u118 118),Z7364,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z334,Z4392,Z334,Z334⟩,⟨(R u88 Z1113 88),Z5363,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u71 Z2012 71),Z6426,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7631,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z531,Z4582,Z531,Z531⟩,⟨(R (R Z1362 u28 28) u155 155),Z5468,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2194,Z6894,Z2194,Z2194⟩,Z3323⟩,⟨⟨Z701,(R Z4957 u107 107),Z701,Z701⟩,⟨(R u63 Z1566 63),(R Z5609 u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2413 63),Z7062,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R Z4989 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),(R Z5636 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7209,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z268,Z4292,Z268,Z268⟩,⟨(R Z938 u20 20),Z5274,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u53 53),(R Z5814 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2663 u116 116),Z7455,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4440 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z5392,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2061 100),(R Z6757 u68 68),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3020 57),(R Z7742 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,Z4627,Z609,Z609⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5497,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u76 Z2281 76),(R Z6936 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z791 76),(R Z5027 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1731,(R Z5722 u107 107),Z1731,Z1731⟩,⟨Z2505,(R Z7276 u116 116),Z2505,Z2505⟩⟩,⟨⟨Z298,(R Z4335 u107 107),Z298,Z298⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5305,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5850,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7572,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4515,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5422 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z6820 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7779,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z647,Z4667,Z647,Z647⟩,⟨Z1476,(R Z5542 u107 107),Z1476,Z1476⟩,⟨Z2323,Z6981,Z2323,Z2323⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4192,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R Z5199 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),(R Z5755 u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2560,Z7326,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z321 71),Z4362,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1067 117),Z5333,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1984 7),Z6282,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184),Z7606,(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z485,Z4559,Z485,Z485⟩,⟨Z1320,Z5454,Z1320,Z1320⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6873 u68 68),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7830 u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z684,(R Z4939 u96 96),Z684,Z684⟩,⟨(R Z1547 u96 96),Z5570,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2388 126),Z7023,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4243,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z895,(R Z5237 u96 96),Z895,Z895⟩,⟨(R u100 Z1797 100),Z5781,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2620,Z7378,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z339 7),Z4403,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u118 118),Z5368,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),(R Z6538 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4591 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1368,(R Z5474 u107 107),Z1368,Z1368⟩,⟨Z2204,Z6898,Z2204,Z2204⟩,Z3352⟩,⟨⟨Z705,Z4961,Z705,Z705⟩,⟨(R Z1600 u96 96),(R Z5614 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2429,Z7076,Z2429,Z2429⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z5012 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z5644 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2486,Z7224,Z2486,Z2486⟩⟩,⟨⟨Z286,Z4304,Z286,Z286⟩,⟨Z943,(R Z5282 u107 107),Z943,Z943⟩,⟨(R u117 Z1903 117),Z5821,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2671,(R Z7472 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z424 65),(R Z4446 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u88 (R u84 Z1220 84) 88),Z5398,(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨(R u100 Z2069 100),(R Z6765 u68 68),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7751 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z623,Z4639,Z623,Z623⟩,⟨(R u84 Z1435 84),(R Z5510 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u100 Z2285 100),(R Z6961 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4091,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z802 76),Z5034,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1736 u36 36),Z5732,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2515 57),Z7287,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4342,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1028,Z5316,Z1028,Z1028⟩,⟨Z1954,Z5866,Z1954,Z1954⟩,⟨(R u63 Z2834 63),(R Z7591 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z470 76),Z4527,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),Z5426,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u116 116),(R Z7785 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z652,Z4688,Z652,Z652⟩,⟨Z1490,Z5548,Z1490,Z1490⟩,⟨Z2336,(R Z6996 u28 28),Z2336,Z2336⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4210,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,Z5212,Z859,Z859⟩,⟨Z1763,Z5761,Z1763,Z1763⟩,⟨Z2576,Z7337,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z326 71),Z4379,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R Z5342 u96 96),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R Z6342 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u88 Z2913 88),Z7618,(R u88 Z2913 88),(R u88 Z2913 88)⟩⟩,⟨⟨Z512,Z4566,Z512,Z512⟩,⟨Z1337,Z5458,Z1337,Z1337⟩,⟨Z2177,Z6885,Z2177,Z2177⟩,⟨(R u126 Z3304 126),(R Z7851 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z690,Z4945,Z690,Z690⟩,⟨Z1556,Z5578,Z1556,Z1556⟩,⟨(R u126 Z2394 126),(R Z7029 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4255,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),(R Z5242 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1849 100),(R Z5791 u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2634 u179 179),Z7405,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4415,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u7 Z1145 7),Z5375,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R (R Z6562 u28 28) u116 116),Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z7667,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4596 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1379,(R Z5479 u107 107),Z1379,Z1379⟩,⟨(R Z2214 u171 171),Z6908,(R Z2214 u171 171),(R Z2214 u171 171)⟩,Z3359⟩,⟨⟨(R u7 Z714 7),(R Z4970 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5619 u96 96) u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7104,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4976,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R Z5626 u96 96),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2459,Z7142,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4278 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z907,Z5261,Z907,Z907⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z5799 u107 107),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨Z2656,(R Z7421 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z387,(R Z4431 u96 96),Z387,Z387⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5382 u107 107),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R Z2052 u36 36),(R Z6713 u68 68),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7680 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4610 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1389,Z5486,Z1389,Z1389⟩,⟨Z2248,Z6920,Z2248,Z2248⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z5018,Z774,Z774⟩,⟨(R u65 Z1703 65),Z5711,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,(R Z7253 u28 28),Z2495,Z2495⟩⟩,⟨⟨Z291,Z4316,Z291,Z291⟩,⟨(R u84 Z950 84),Z5290,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1919,Z5830,Z1919,Z1919⟩,⟨(R u117 Z2758 117),(R Z7502 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z436,(R Z4452 u96 96),Z436,Z436⟩,⟨(R u57 Z1239 57),Z5406,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2074 100),(R Z6779 u68 68),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z3046 121),(R Z7763 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,Z4651,Z631,Z631⟩,⟨Z1461,(R Z5515 u96 96),Z1461,Z1461⟩,⟨Z2310,Z6970,Z2310,Z2310⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4103,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z5042,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z5740,Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R Z7297 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4347,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1049 u53 53),Z5321,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1971 u118 118),Z6030,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2857,(R Z7596 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z478 76),Z4546,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1288,(R (R Z5434 u96 96) u107 107),Z1288,Z1288⟩,⟨Z2136,(R Z6855 u68 68),Z2136,Z2136⟩,⟨(R u126 Z3205 126),(R Z7796 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4704,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1499 u125 125),(R Z5557 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),Z7003,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4224,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z5217,Z884,Z884⟩,⟨Z1782,Z5769,Z1782,Z1782⟩,⟨Z2596,(R Z7357 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z331 71),(R Z4387 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u88 Z1105 88),(R Z5347 u96 96),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z1998 u167 167),Z6398,(R Z1998 u167 167),(R Z1998 u167 167)⟩,⟨(R u57 Z2940 57),Z7627,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4572,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1355,Z5465,Z1355,Z1355⟩,⟨Z2187,(R Z6891 u28 28),Z2187,Z2187⟩,Z3320⟩,⟨⟨Z696,Z4952,Z696,Z696⟩,⟨(R u63 Z1563 63),(R Z5605 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2404 63),Z7056,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z739 71),(R Z4984 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1668 1),(R Z5632 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7183,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z263,Z4288,Z263,Z263⟩,⟨Z915,Z5266,Z915,Z915⟩,⟨Z1872,(R Z5805 u107 107),Z1872,Z1872⟩,⟨(R Z2660 u116 116),(R Z7446 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4436 u96 96) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5387 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2057 100),(R Z6722 u68 68),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7737 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4616 u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,⟨(R (R Z2267 u12 12) u36 36),Z6929,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4072 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z783 u12 12),(R Z5023 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1717,(R Z5718 u107 107),Z1717,Z1717⟩,⟨Z2502,Z7261,Z2502,Z2502⟩⟩,⟨⟨Z295,Z4331,Z295,Z295⟩,⟨(R u88 (R u84 Z997 84) 88),Z5298,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7533,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z457,(R Z4462 u96 96),Z457,Z457⟩,⟨(R u57 Z1248 57),(R Z5418 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R (R Z6808 u28 28) u68 68),Z2083,Z2083⟩,⟨Z3071,Z7770,Z3071,Z3071⟩⟩,⟨⟨Z641,Z4664,Z641,Z641⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5536,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6976,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z5049,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1751 100),Z5750,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2548 121),Z7320,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4352,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1058 117),(R Z5327 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1976 u118 118),(R Z6254 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2878,Z7602,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z482 76),(R Z4555 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5438 u96 96),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2151,(R Z6866 u68 68),Z2151,Z2151⟩,⟨(R u63 Z3231 63),Z7827,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z679,Z4935,Z679,Z679⟩,⟨(R u126 Z1544 126),Z5566,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2382 126),Z7019,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4232,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),(R Z5226 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,Z5776,Z1791,Z1791⟩,⟨(R (R Z2612 u116 116) u118 118),Z7366,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z335 7),Z4394,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 Z1114 88),(R Z5364 u107 107),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u71 Z2013 71),Z6438,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z7646 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4583,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5470,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2196,Z6895,Z2196,Z2196⟩,Z3326⟩,⟨⟨Z702,Z4958,Z702,Z702⟩,⟨(R u63 Z1569 63),(R Z5610 u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2415 63),Z7070,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z5006,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1680 u161 161),(R Z5638 u96 96),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2482,(R Z7217 u28 28),Z2482,Z2482⟩⟩,⟨⟨Z269,Z4295,Z269,Z269⟩,⟨(R Z940 u20 20),Z5275,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,Z5817,Z1899,Z1899⟩,⟨(R Z2664 u116 116),Z7458,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4442 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5394,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2062 100),(R Z6758 u68 68),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3021 57),(R Z7743 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z4628,Z615,Z615⟩,⟨(R u84 Z1429 84),Z5500,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u100 Z2282 100),Z6937,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4086 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z795 76),Z5029,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1733 u36 36),(R Z5723 u107 107),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2506,Z7277,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z302 7),(R Z4336 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5310,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5854,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2825,(R Z7588 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z464 u12 12),(R Z4520 u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1270 121),Z5423,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),(R Z6823 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7780 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z649,Z4668,Z649,Z649⟩,⟨Z1484,Z5544,Z1484,Z1484⟩,⟨Z2330,(R Z6992 u28 28),Z2330,Z2330⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4195,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),Z5206,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5756 u107 107),Z1755,Z1755⟩,⟨Z2563,(R Z7333 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z322 71),Z4364,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1070,Z5337,Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R Z6310 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z2902 u24 24) u54 54) u64 64) u184 184),Z7612,(R (R (R (R Z2902 u24 24) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u24 24) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z486,Z4560,Z486,Z486⟩,⟨Z1322,(R Z5455 u107 107),Z1322,Z1322⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6876 u68 68) u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7831,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z686,Z4942,Z686,Z686⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z7024,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4247,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z897,(R (R Z5238 u96 96) u107 107),Z897,Z897⟩,⟨(R Z1817 u107 107),Z5786,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2623,Z7383,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z341 7),Z4404,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z5370,Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z6542 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z7654,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4592 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1373,(R Z5475 u107 107),Z1373,Z1373⟩,⟨Z2207,(R Z6899 u116 116),Z2207,Z2207⟩,Z3353⟩,⟨⟨(R u7 Z707 7),Z4963,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5615 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2431,Z7089,Z2431,Z2431⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,Z5013,Z754,Z754⟩,⟨(R u65 Z1695 65),(R Z5645 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z7232,Z2487,Z2487⟩⟩,⟨⟨Z287,Z4306,Z287,Z287⟩,⟨(R u84 Z944 84),(R Z5283 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1905 117),Z5823,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2677,Z7483,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z427 65),(R Z4447 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u88 (R u84 Z1221 84) 88),Z5400,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2070,(R Z6766 u68 68),Z2070,Z2070⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7752 u28 28) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z625,Z4640,Z625,Z625⟩,⟨(R u76 Z1436 76),(R Z5511 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6964,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3422⟩⟩,⟨⟨⟨Z35,Z4092,Z35,Z35⟩,⟨(R Z808 u96 96),Z5036,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1738 u36 36),Z5733,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2521 57),(R Z7288 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z307 7),Z4343,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1044,Z5317,Z1044,Z1044⟩,⟨Z1955,(R (R Z5990 u28 28) u68 68),Z1955,Z1955⟩,⟨(R Z2848 u53 53),(R Z7592 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z472,Z4528,Z472,Z472⟩,⟨(R u121 Z1277 121),Z5428,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3123 u116 116),Z7786,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z653,Z4699,Z653,Z653⟩,⟨(R Z1495 u125 125),Z5549,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,(R Z6997 u28 28),Z2339,Z2339⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R Z5213 u107 107),Z864,Z864⟩,⟨Z1765,Z5762,Z1765,Z1765⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7338,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z327 71),Z4382,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R (R Z5343 u96 96) u107 107),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6350,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u88 Z2914 88),Z7619,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R Z514 u12 12),Z4567,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1338,Z5459,Z1338,Z1338⟩,⟨Z2180,Z6886,Z2180,Z2180⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7852 u116 116),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z691,Z4946,Z691,Z691⟩,⟨(R u63 Z1557 63),Z5579,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2396,Z7035,Z2396,Z2396⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4259,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z903 84),(R Z5244 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1855 100),(R Z5793 u107 107),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2635 u179 179),(R Z7413 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z364 71),Z4416,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5376,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2032,Z6578,Z2032,Z2032⟩,⟨(R u121 Z2957 121),Z7673,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4598 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1381,Z5481,Z1381,Z1381⟩,⟨(R Z2215 u171 171),Z6911,(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3372⟩,⟨⟨(R u7 Z716 7),Z4971,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R (R Z5620 u96 96) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2451 u127 127),Z7112,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4977,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5627 u96 96),Z1659,Z1659⟩,⟨Z2461,Z7148,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4279 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z908,Z5262,Z908,Z908⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),(R Z5800 u107 107),(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,⟨Z2657,(R Z7424 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),(R Z4432 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5383 u107 107),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2053 u36 36),(R Z6715 u68 68),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7685 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4612 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1390,Z5488,Z1390,Z1390⟩,⟨Z2254,(R Z6922 u28 28),Z2254,Z2254⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z778,Z5019,Z778,Z778⟩,⟨(R u65 Z1704 65),Z5712,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,(R Z7254 u28 28),Z2498,Z2498⟩⟩,⟨⟨Z292,(R Z4318 u96 96),Z292,Z292⟩,⟨(R u84 Z952 84),Z5292,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z5835,Z1924,Z1924⟩,⟨(R u117 Z2761 117),Z7506,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z440,(R Z4458 u96 96),Z440,Z440⟩,⟨(R u57 Z1242 57),Z5409,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2075 100),(R Z6787 u68 68),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z3048 121),(R (R Z7764 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z632,Z4652,Z632,Z632⟩,⟨Z1464,(R Z5516 u96 96),Z1464,Z1464⟩,⟨Z2313,(R Z6972 u28 28),Z2313,Z2313⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4111,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z828 1),Z5044,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1746,Z5741,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z7298,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4348,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1053 117),Z5322,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1973 u118 118),(R Z6194 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2863 117),Z7598,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z479 76),Z4547,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1296,(R Z5435 u96 96),Z1296,Z1296⟩,⟨Z2138,(R Z6857 u68 68),Z2138,Z2138⟩,⟨(R u126 Z3206 126),Z7818,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4722,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1533 126),Z5561,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2347 u125 125),Z7005,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4227,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z885 u20 20),Z5219,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1787 u36 36),Z5771,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7360 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4388 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1107,(R Z5349 u96 96),Z1107,Z1107⟩,⟨(R u71 Z2007 71),(R Z6410 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7629,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4578,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,Z5466,Z1358,Z1358⟩,⟨Z2188,Z6892,Z2188,Z2188⟩,Z3321⟩,⟨⟨Z699,(R Z4953 u96 96),Z699,Z699⟩,⟨Z1564,(R Z5606 u96 96),Z1564,Z1564⟩,⟨(R u63 Z2407 63),(R Z7058 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z4985 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1669 1),(R Z5633 u96 96),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7196,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z265,Z4290,Z265,Z265⟩,⟨Z917,(R Z5268 u107 107),Z917,Z917⟩,⟨Z1893,(R Z5808 u107 107),Z1893,Z1893⟩,⟨(R Z2661 u116 116),(R Z7447 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4437 u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1171 71),(R Z5388 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R Z6725 u68 68),Z2058,Z2058⟩,⟨Z3018,(R Z7738 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z599,Z4623,Z599,Z599⟩,⟨(R u84 Z1422 84),Z5494,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6931,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4079,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z785 76),(R Z5024 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1718,(R Z5719 u107 107),Z1718,Z1718⟩,⟨Z2503,Z7262,Z2503,Z2503⟩⟩,⟨⟨Z296,Z4332,Z296,Z296⟩,⟨(R u84 Z998 84),Z5300,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,Z5844,Z1937,Z1937⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7535,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z459,(R Z4463 u96 96),Z459,Z459⟩,⟨(R u57 Z1254 57),Z5420,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),(R Z6809 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7776,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z644,Z4665,Z644,Z644⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5539,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6979,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z5054,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1752 100),(R Z5753 u107 107),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7322 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4358,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1062 117),Z5329,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z6258,Z1977,Z1977⟩,⟨Z2884,(R Z7603 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z483,(R Z4556 u107 107),Z483,Z483⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5440 u96 96),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6869 u68 68),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7828 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z680,Z4937,Z680,Z680⟩,⟨(R u126 Z1545 126),Z5567,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2384 126),(R Z7020 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4235,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z892 84),Z5228,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1792 100),Z5777,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2613,Z7367,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z4396,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u88 Z1116 88),Z5366,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u71 Z2016 71),Z6470,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7647 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z573 76),Z4584,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5471,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2197,Z6896,Z2197,Z2197⟩,Z3327⟩,⟨⟨Z703,Z4959,Z703,Z703⟩,⟨Z1590,(R Z5611 u96 96),Z1590,Z1590⟩,⟨(R u63 Z2418 63),(R Z7072 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),Z5009,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5640 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z7220,Z2484,Z2484⟩⟩,⟨⟨Z270,Z4296,Z270,Z270⟩,⟨(R Z941 u20 20),(R Z5278 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1900 117),Z5818,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2667,Z7468,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),(R Z4443 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u88 (R u84 Z1209 84) 88),Z5395,(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R u100 Z2067 100),(R Z6761 u68 68),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3022 57),(R Z7749 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,Z4631,Z620,Z620⟩,⟨(R u76 Z1430 76),Z5501,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6940,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4087 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z797 76),Z5031,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1734 u36 36),Z5726,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,Z7278,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z304 7),Z4339,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z5313,Z1023,Z1023⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5855,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u63 Z2830 63),(R Z7589 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z467 76),Z4523,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1271 121),Z5424,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),(R (R Z6839 u28 28) u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3118 u116 116),Z7781,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z650,Z4676,Z650,Z650⟩,⟨Z1485,Z5545,Z1485,Z1485⟩,⟨Z2332,(R Z6993 u28 28),Z2332,Z2332⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4202 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),Z5208,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R Z5758 u107 107),Z1756,Z1756⟩,⟨Z2564,Z7334,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z324 71),(R Z4371 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6314,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z2904 u24 24) u54 54) u64 64) u184 184),Z7614,(R (R (R (R Z2904 u24 24) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u24 24) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z491,Z4562,Z491,Z491⟩,⟨Z1331,Z5456,Z1331,Z1331⟩,⟨Z2166,(R Z6878 u68 68),Z2166,Z2166⟩,⟨(R u126 Z3301 126),Z7834,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z687,(R Z4943 u107 107),Z687,Z687⟩,⟨Z1554,Z5574,Z1554,Z1554⟩,⟨(R u126 Z2391 126),(R Z7025 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4248,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z899,(R Z5239 u96 96),Z899,Z899⟩,⟨(R u100 Z1845 100),(R Z5789 u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2630,(R Z7386 u116 116),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z343 7),Z4411,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5371,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6550 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z7657,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4594 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1374,(R Z5476 u107 107),Z1374,Z1374⟩,⟨(R Z2210 u171 171),Z6900,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3355⟩,⟨⟨(R u7 Z710 7),Z4964,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5617 u96 96) u107 107),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7097 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,Z5014,Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5650 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,(R Z7248 u28 28),Z2488,Z2488⟩⟩,⟨⟨Z288,Z4307,Z288,Z288⟩,⟨(R u84 Z945 84),Z5285,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u117 Z1909 117),Z5825,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7488 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4448 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5401,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2071,(R Z6770 u68 68),Z2071,Z2071⟩,⟨(R u57 Z3032 57),(R Z7753 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z626,Z4643,Z626,Z626⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5512 u96 96) u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u76 Z2287 76),Z6965,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4095,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z5037,Z811,Z811⟩,⟨(R u100 Z1739 100),Z5735,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2522 57),Z7289,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4344,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1046 u53 53),(R Z5318 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1957,(R Z5994 u68 68),Z1957,Z1957⟩,⟨(R u117 Z2852 117),(R Z7593 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z473,Z4532,Z473,Z473⟩,⟨(R u121 Z1279 121),Z5429,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z6850 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z7791,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z654,Z4700,Z654,Z654⟩,⟨(R Z1496 u125 125),(R Z5552 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),(R Z6998 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3491⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4212,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z873,Z5214,Z873,Z873⟩,⟨Z1776,Z5765,Z1776,Z1776⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7340,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z328 71),Z4383,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5344 u96 96),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),(R Z6362 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u88 Z2924 88),Z7620,(R u88 Z2924 88),(R u88 Z2924 88)⟩⟩,⟨⟨(R Z515 u12 12),Z4568,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,Z5461,Z1339,Z1339⟩,⟨Z2183,Z6887,Z2183,Z2183⟩,Z3317⟩,⟨⟨Z692,Z4947,Z692,Z692⟩,⟨Z1558,Z5584,Z1558,Z1558⟩,⟨Z2401,(R Z7036 u116 116),Z2401,Z2401⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4263 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z904 84),(R Z5245 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5794 u107 107),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2651,Z7417,Z2651,Z2651⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4427 u96 96),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2033,Z6590,Z2033,Z2033⟩,⟨(R u121 Z2961 121),Z7675,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4600 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1386,Z5482,Z1386,Z1386⟩,⟨Z2242,Z6912,Z2242,Z2242⟩,Z3373⟩,⟨⟨(R u7 Z719 7),Z4972,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R Z5622 u96 96) u107 107),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7128 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R (R Z4982 u96 96) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5629 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z7176,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4280 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z909,Z5263,Z909,Z909⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),(R Z5802 u107 107),(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,⟨Z2658,Z7425,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4434 u96 96) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5384 u107 107),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R Z2055 u36 36),(R Z6716 u68 68),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7734 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4614 u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1391,Z5489,Z1391,Z1391⟩,⟨(R (R Z2264 u12 12) u36 36),Z6923,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z779 u12 12),(R Z5021 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,Z5714,Z1706,Z1706⟩,⟨Z2500,Z7258,Z2500,Z2500⟩⟩,⟨⟨Z293,(R Z4319 u96 96),Z293,Z293⟩,⟨Z958,Z5293,Z958,Z958⟩,⟨Z1925,Z5838,Z1925,Z1925⟩,⟨(R u117 Z2764 117),(R Z7522 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z446,(R Z4459 u96 96),Z446,Z446⟩,⟨(R u57 Z1244 57),Z5410,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2076,(R Z6800 u68 68),Z2076,Z2076⟩,⟨(R u121 Z3059 121),(R (R Z7766 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z635,Z4654,Z635,Z635⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5518 u96 96),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6973,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4113,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z5045,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1749 100),Z5744,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7301,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,Z5324,Z1054,Z1054⟩,⟨(R Z1974 u118 118),Z6198,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2864 117),Z7599,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z480 76),Z4548,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5436 u96 96),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2140,(R Z6863 u68 68),Z2140,Z2140⟩,⟨(R u126 Z3209 126),Z7820,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4724,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1535 126),Z5563,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z7006,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4228,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z887 u20 20),Z5220,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1788 u36 36),Z5772,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7363,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z333 71),Z4391,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,(R Z5350 u96 96),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z6414,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R Z7630 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4580,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1361,Z5467,Z1361,Z1361⟩,⟨Z2191,Z6893,Z2191,Z2191⟩,Z3322⟩,⟨⟨Z700,Z4956,Z700,Z700⟩,⟨Z1565,(R (R Z5608 u96 96) u107 107),Z1565,Z1565⟩,⟨(R u63 Z2411 63),Z7059,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4988 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5635 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7199,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z267,Z4291,Z267,Z267⟩,⟨Z935,Z5270,Z935,Z935⟩,⟨(R Z1894 u53 53),(R Z5809 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2662 u116 116),Z7454,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4439 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),Z5390,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,(R Z6742 u68 68),Z2059,Z2059⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7739 u28 28) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z605,Z4624,Z605,Z605⟩,⟨(R u76 Z1423 76),Z5496,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u100 Z2279 100),Z6934,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4083,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z788,(R Z5026 u107 107),Z788,Z788⟩,⟨Z1729,(R Z5720 u107 107),Z1729,Z1729⟩,⟨Z2504,Z7273,Z2504,Z2504⟩⟩,⟨⟨Z297,(R Z4334 u107 107),Z297,Z297⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5301,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5845,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7568 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4464 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),Z5421,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z6812 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7778,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z646,Z4666,Z646,Z646⟩,⟨Z1475,Z5540,Z1475,Z1475⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6980 u116 116),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4191,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z5198,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1753 100),(R Z5754 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7323,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4359,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1064 117),Z5332,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1981 7),Z6270,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7604,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z484,Z4557,Z484,Z484⟩,⟨Z1319,(R Z5441 u96 96),Z1319,Z1319⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6871 u68 68),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7829,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z683,Z4938,Z683,Z683⟩,⟨(R u126 Z1546 126),Z5569,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),Z7021,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4236,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z894 84),Z5233,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1794 100),Z5780,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2619,Z7371,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z338 7),Z4400,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1119,Z5367,Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z6534 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),(R Z7649 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4590 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5473 u107 107),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2198,Z6897,Z2198,Z2198⟩,Z3351⟩,⟨⟨Z704,Z4960,Z704,Z704⟩,⟨Z1591,(R Z5612 u96 96),Z1591,Z1591⟩,⟨Z2423,Z7073,Z2423,Z2423⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),Z5010,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5641 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z7221,Z2485,Z2485⟩⟩,⟨⟨Z285,Z4302,Z285,Z285⟩,⟨(R Z942 u20 20),(R Z5280 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,Z5820,Z1902,Z1902⟩,⟨Z2668,Z7471,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),(R Z4444 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5397,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u100 Z2068 100),(R Z6764 u68 68),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7750 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z621,Z4632,Z621,Z621⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5506,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u76 Z2284 76),Z6959,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4088 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z799,Z5033,Z799,Z799⟩,⟨(R Z1735 u36 36),Z5730,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),(R Z7285 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4340,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1025,(R Z5314 u96 96),Z1025,Z1025⟩,⟨Z1951,Z5860,Z1951,Z1951⟩,⟨(R u63 Z2833 63),(R Z7590 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z469 76),Z4524,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1274 121),Z5425,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3119 u116 116),Z7782,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z651,Z4684,Z651,Z651⟩,⟨Z1487,Z5546,Z1487,Z1487⟩,⟨Z2334,(R Z6995 u28 28),Z2334,Z2334⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4203 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R Z5209 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R Z5759 u107 107),Z1757,Z1757⟩,⟨Z2570,Z7335,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z325 71),(R Z4372 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,(R Z5341 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6338,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2912,Z7615,Z2912,Z2912⟩⟩,⟨⟨Z493,Z4564,Z493,Z493⟩,⟨Z1336,Z5457,Z1336,Z1336⟩,⟨Z2171,Z6884,Z2171,Z2171⟩,⟨(R u126 Z3302 126),(R Z7846 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z689,Z4944,Z689,Z689⟩,⟨Z1555,Z5575,Z1555,Z1555⟩,⟨(R u126 Z2393 126),Z7026,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩⟩,⟨⟨⟨Z194,Z4254,Z194,Z194⟩,⟨(R u84 Z901 84),(R Z5240 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1846 100),(R Z5790 u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2632,(R Z7395 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),Z4412,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5373 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6558 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7661,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4595 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1375,(R Z5478 u107 107),Z1375,Z1375⟩,⟨(R Z2212 u171 171),Z6905,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3357⟩,⟨⟨(R u7 Z713 7),(R Z4966 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5618 u96 96) u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2449 u107 107),Z7101,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z5015,Z772,Z772⟩,⟨(R u65 Z1700 65),(R Z5708 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R Z7250 u28 28),Z2489,Z2489⟩⟩,⟨⟨Z289,Z4308,Z289,Z289⟩,⟨(R u84 Z947 84),Z5286,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u117 Z1911 117),Z5826,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7491 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4450 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u88 Z1232 88) u96 96),Z5403,(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2072,(R Z6773 u68 68),Z2072,Z2072⟩,⟨(R u57 Z3033 57),(R Z7754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z628,Z4644,Z628,Z628⟩,⟨Z1447,(R Z5513 u96 96),Z1447,Z1447⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6968,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4096,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z5039,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),Z5736,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2535 121),(R Z7290 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4345,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1047 u53 53),Z5319,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1963,(R Z6006 u68 68),Z1963,Z1963⟩,⟨(R u117 Z2854 117),(R Z7594 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z476,Z4535,Z476,Z476⟩,⟨(R u121 Z1280 121),(R Z5432 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R Z6852 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),(R Z7792 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z657,Z4702,Z657,Z657⟩,⟨(R Z1497 u125 125),(R Z5553 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),(R Z7000 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4216,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z5215,Z881,Z881⟩,⟨Z1777,Z5766,Z1777,Z1777⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7353 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z329 71),Z4384,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R Z5345 u96 96),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z6366,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2925 u116 116) u118 118),Z7622,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R Z518 u12 12),Z4570,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1340,Z5462,Z1340,Z1340⟩,⟨Z2185,Z6888,Z2185,Z2185⟩,Z3318⟩,⟨⟨Z693,Z4949,Z693,Z693⟩,⟨(R u63 Z1560 63),(R (R Z5599 u96 96) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2402,Z7047,Z2402,Z2402⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4272,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z905 84),Z5258,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z5796 u107 107),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨Z2652,Z7418,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z369 71),(R Z4428 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),Z5379,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,(R Z6682 u116 116),Z2044,Z2044⟩,⟨(R u121 Z2962 121),(R Z7676 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4602 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1387,Z5483,Z1387,Z1387⟩,⟨Z2243,Z6916,Z2243,Z2243⟩,Z3375⟩,⟨⟨(R u7 Z720 7),Z4973,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5623 u96 96) u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7131 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36473 ok36473)
