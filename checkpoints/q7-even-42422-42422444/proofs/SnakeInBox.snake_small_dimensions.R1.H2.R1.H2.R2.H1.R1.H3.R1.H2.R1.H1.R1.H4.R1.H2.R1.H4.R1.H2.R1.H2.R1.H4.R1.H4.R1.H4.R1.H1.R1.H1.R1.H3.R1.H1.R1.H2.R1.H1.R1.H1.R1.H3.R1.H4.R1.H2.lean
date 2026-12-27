import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s36922 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819754097556504628) (lf 7674737337554715590692) (lf 90117)) (node (lf 29140078338053) (lf 9150638997438796218412) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033730115) (lf 9150666053121420951658) (lf 5033730115) (lf 5033730115)) (node (lf 1974503) (lf 7010456379322219577356) (lf 1974503) (lf 1974503))) (node (node (lf 900799099506311300) (lf 109956934729739) (lf 909834889216999492) (lf 900799099506311300)) (node (lf 129204227498147) (lf 900819986804178998) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933703852103) (lf 1103486373316771876) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584202832) (lf 7305604288900155785236) (lf 7584202832) (lf 7584202832))) (node (node (lf 1543675923) (lf 1117019160485757030) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 8412616123096857378880) (lf 12953460911) (lf 12953460911)) (node (lf 1062963875027648652) (lf 5534689829625983565832) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3227907) (lf 6272631657866327261206) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707987) (lf 1116978477548617756) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 9150620998433449492552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 7969759126551875895304) (lf 5973385289) (lf 5973385289)) (node (lf 3195211) (lf 6494019610548032061466) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 1116991672963498036) (lf 972878685722574886) (lf 1204359)) (node (lf 15369281669) (lf 9150449850652492824628) (lf 15369281669) (lf 15369281669)) (node (lf 55531042021443) (lf 1103500665089097736) (lf 55531042021443) (lf 55531042021443)) (node (lf 60480320978986) (lf 828752500785184780) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 81000834017453136398098442) (lf 112159514902604) (lf 7674737351848366751806) (lf 81000834017453136398098442)) (node (lf 26391299309604) (lf 1026920777310191670) (lf 26391299309604) (lf 26391299309604)) (node (lf 119310502125705) (lf 1103512761730449446) (lf 119310502125705) (lf 119310502125705)) (node (lf 811091) (lf 828752501322055700) (lf 811091) (lf 811091))) (node (node (lf 3556941843) (lf 7379508363183486566428) (lf 3556941843) (lf 3556941843)) (node (lf 3959857203) (lf 105559156768832) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226540187664) (lf 6124994647185017716744) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3162383) (lf 7969759134248457289750) (lf 3162383) (lf 3162383))) (node (node (lf 15944663597068) (lf 8633886968994110799916) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820228122) (lf 9150621000632472748108) (lf 34088820228122) (lf 34088820228122)) (node (lf 14497218720) (lf 7969849198544423469064) (lf 14497218720) (lf 14497218720)) (node (lf 136348770959367) (lf 7969732118148251156512) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 2483134469) (lf 1053942377423388726) (lf 936849888971980842) (lf 2483134469)) (node (lf 15503646887) (lf 954862083089530932) (lf 15503646887) (lf 15503646887)) (node (lf 117111478853765) (lf 1103473178103300116) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177963) (lf 891813890684928012) (lf 16175177963) (lf 16175177963))) (node (node (lf 647199) (lf 1117009264881107028) (lf 7969930299621600002122) (lf 647199)) (node (lf 3288719399) (lf 9150639002936354357302) (lf 3288719399) (lf 3288719399)) (node (lf 58829979623499) (lf 134703463465030) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 936849887495585812) (lf 2007269) (lf 2007269))) (node (node (lf 810733704834072708) (lf 8412553052910864777244) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557179412) (lf 9150666030031676768320) (lf 3557179412) (lf 3557179412)) (node (lf 14295916691) (lf 6051252706886319079432) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 7453367393773962166294) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 9150449846254446313516) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 8855464092651374805076) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069)) (node (lf 1053928081825431563) (lf 7453340377673756033056) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1105927) (lf 918839886428602432) (lf 909828291610361904) (lf 1105927)) (node (lf 1351817) (lf 1116991671688183860) (lf 1351817) (lf 1351817)) (node (lf 47834057990211) (lf 1103472078994309146) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129856897071) (lf 6272568606372032331796) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957257) (lf 126450683035659) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 8412670162993851039802) (lf 12819226791) (lf 12819226791)) (node (lf 42336164282380) (lf 1103500669518282826) (lf 42336164282380) (lf 42336164282380)) (node (lf 2039929) (lf 7010456384819777716246) (lf 2039929) (lf 2039929))) (node (node (lf 1543675913) (lf 7822338307344378200092) (lf 1543675913) (lf 1543675913)) (node (lf 65424633159703) (lf 109957203279944) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 7674584199774221926408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260721) (lf 6272613645666841002010) (lf 3260721) (lf 3260721))) (node (node (lf 2886000675) (lf 8486457131592242069548) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 1080992560946430038) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911075) (lf 5903633720499123699724) (lf 16040911075) (lf 16040911075)) (node (lf 94567060389932) (lf 7453250307880231714852) (lf 94567060389932) (lf 94567060389932))))) (node (node (node (node (lf 286731) (lf 918833289358835764) (lf 8781623046772594769956) (lf 286731)) (node (lf 10773132750418740527108) (lf 819754093999734836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624713411) (lf 1103466580228128776) (lf 13624713411) (lf 13624713411)) (node (lf 16712081637) (lf 7674539165976971395084) (lf 16712081637) (lf 16712081637))) (node (node (lf 352267) (lf 1026930675532202056) (lf 909835988728627270) (lf 352267)) (node (lf 129205167055019) (lf 8633977046484216512566) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120437257) (lf 1103496268921569316) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194349) (lf 6125039689778361270292) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570224147) (lf 1117021359777448042) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 9150485886046581620800) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 6493920521460625080328) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 7674584207470803320854) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 8486529180390187106332) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 954875276960628812) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 7453277314084833198088) (lf 16711885013) (lf 16711885013)) (node (lf 3244369) (lf 7969759136447480545306) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 900819990092513334) (lf 7969876236634862157862) (lf 1335435)) (node (lf 8412526040113556504708) (lf 900818887560986676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 1103472078054785036) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407546245291) (lf 828753600296828940) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112711552868493) (lf 1053954472319729740) (lf 7969930293024530235454) (lf 112711552868493)) (node (lf 97318390292621) (lf 1116992771199778870) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 1103490771766001706) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 7453232284685629177876) (lf 2023669) (lf 2023669))) (node (node (lf 5704491029) (lf 8412526031313100505116) (lf 5704491029) (lf 5704491029)) (node (lf 12282405043) (lf 1116998268757917760) (lf 12282405043) (lf 12282405043)) (node (lf 16174948557) (lf 7010438362724686807048) (lf 16174948557) (lf 16174948557)) (node (lf 3293455) (lf 7969786155846221561878) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 7822239236948668891180) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 1026937269984608340) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806339) (lf 7969876220142187741192) (lf 6778806339) (lf 6778806339)) (node (lf 819740903416971292) (lf 6494019613846566944800) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 4630814725) (lf 864793392365174842) (lf 7305793452179133595690) (lf 4630814725)) (node (lf 12416508069) (lf 8855392017465150701620) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182341) (lf 1103490770289606676) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177957) (lf 1071957875780075532) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187975) (lf 125353654517846) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 9150449853951027707962) (lf 4228243499) (lf 4228243499)) (node (lf 129206375243971) (lf 134706147819630) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147495) (lf 7305793440084505690132) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230220957683957892) (lf 864776896133988380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 8412634141893413404744) (lf 101716973740181) (lf 101716973740181)) (node (lf 48384216547396) (lf 7010483398720960593928) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227943) (lf 7453376400973216923670) (lf 3227943) (lf 3227943))) (node (node (lf 4362346525) (lf 900814489514475564) (lf 4362346525) (lf 4362346525)) (node (lf 11732417495893667069982) (lf 9150621005030519259220) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6778552356) (lf 6124985642184786214924) (lf 6778552356) (lf 6778552356)) (node (lf 1116978478823964700) (lf 7969876233336327274528) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 581639) (lf 105562445135936) (lf 7453340386469849055280) (lf 581639)) (node (lf 1515657) (lf 9150639001836842729524) (lf 1515657) (lf 1515657)) (node (lf 98531217785703672605851654) (lf 1103478676466827296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192090855) (lf 7305586274501646270484) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731940489) (lf 136348502523994) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1035930175722405946) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 5534653800828964536328) (lf 114912724082829) (lf 114912724082829)) (node (lf 991320) (lf 6051252714582900473878) (lf 991320) (lf 991320))) (node (node (lf 5972877321) (lf 9150503880653881835548) (lf 5972877321) (lf 5972877321)) (node (lf 105015777091751) (lf 1080973869248593992) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 7231871349203642138632) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244351) (lf 7231844337501482516506) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 94564040491052) (lf 12013838499) (lf 12013838499)) (node (lf 4362469408) (lf 1053967664244621402) (lf 4362469408) (lf 4362469408)) (node (lf 16040911015) (lf 828744804203675660) (lf 16040911015) (lf 16040911015)) (node (lf 94564040146955) (lf 7453277329477995986980) (lf 94564040146955) (lf 94564040146955))))) (node (node (node (node (lf 548899) (lf 98961818288139) (lf 828759099599880230) (lf 548899)) (node (lf 15369281699) (lf 8633913994989921583156) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 1103475376321282056) (lf 14161600707) (lf 14161600707)) (node (lf 1876169) (lf 6272613637970259607564) (lf 1876169) (lf 1876169))) (node (node (lf 1400971) (lf 1080973870792310856) (lf 972888582535184458) (lf 1400971)) (node (lf 8633913991695816810634) (lf 9150503894947532996662) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455614661) (lf 1103478676869480486) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175177937) (lf 7010483405318030360596) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161191059) (lf 6715389547731715719196) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 8633995066380284166208) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523156041) (lf 7305577260705321746440) (lf 44535523156041) (lf 44535523156041)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449))) (node (node (lf 102264984453258) (lf 9150638988642703196188) (lf 102264984453258) (lf 102264984453258)) (node (lf 136902151184565) (lf 8855392030659290234956) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107578442) (lf 891813890416492552) (lf 6107578442) (lf 6107578442)) (node (lf 3285391) (lf 972878684917268506) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 100061329932295) (lf 7969930279830390702118) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8855337974269622157364) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 134702523580428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962027) (lf 7453250294686092181516) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 1117004867103031372) (lf 7969903274725300846660) (lf 112711552966797)) (node (lf 130303739076749) (lf 1080963973643976758) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564335817) (lf 134702523875376) (lf 14564335817) (lf 14564335817)) (node (lf 2023651) (lf 7969759133148945661972) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371454885892) (lf 7379517370382741323804) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550856883) (lf 1116998268757950528) (lf 12550856883) (lf 12550856883)) (node (lf 14027399313) (lf 7674521149379438624776) (lf 14027399313) (lf 14027399313)) (node (lf 3277079) (lf 891813891356016662) (lf 3277079) (lf 3277079))) (node (node (lf 87971467575436) (lf 8855256905078282829868) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155389082) (lf 1117009263874195540) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789635) (lf 7969885227341442498568) (lf 15369789635) (lf 15369789635)) (node (lf 900805696441352220) (lf 7969786161343779700768) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 13221568645) (lf 102263910219834) (lf 7969885246033140170794) (lf 13221568645)) (node (lf 12416508041) (lf 1035926877187522612) (lf 12416508041) (lf 12416508041)) (node (lf 8412670170696942895236) (lf 1103512760522489876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676909) (lf 7969885229540465754124) (lf 15906676909) (lf 15906676909))) (node (node (lf 95667176423558) (lf 131950455947350) (lf 95667176423558) (lf 95667176423558)) (node (lf 7449600047) (lf 900822186095870010) (lf 7449600047) (lf 7449600047)) (node (lf 128656485138570) (lf 1103512763341062206) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986798647) (lf 7674755343157132083220) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691241495) (lf 7822320292945868685340) (lf 3691241495) (lf 3691241495)) (node (lf 1098979476296319124) (lf 9150503904843137646664) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48384216432660) (lf 7674566185375712411656) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162411) (lf 7674755344256643710998) (lf 3162411) (lf 3162411))) (node (node (lf 10805813393) (lf 8855337969871575646252) (lf 10805813393) (lf 10805813393)) (node (lf 12953575611) (lf 126450683035734) (lf 12953575611) (lf 12953575611)) (node (lf 15906676901) (lf 7010429357724455305228) (lf 15906676901) (lf 15906676901)) (node (lf 819749699509993516) (lf 7969903254934091546656) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 1630343) (lf 1053947875249963072) (lf 7674737344151785357360) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 7379562420672666271798) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035937878814244998) (lf 1103492970118201376) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194287) (lf 8781325800401094754324) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715081) (lf 1053967666190827620) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446929) (lf 9150611983537613340730) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323589) (lf 6272523563778688778248) (lf 130306155323589) (lf 130306155323589)) (node (lf 1999084) (lf 828750302432985110) (lf 1999084) (lf 1999084))) (node (node (lf 5972959241) (lf 8486457122796149047324) (lf 5972959241) (lf 5972959241)) (node (lf 105015642841239) (lf 1053952271081750600) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 3178821) (lf 7969714100451206758426) (lf 3178821) (lf 3178821))) (node (node (lf 15235080355) (lf 1116987273641639980) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 1117021358502264922) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 7969669056758351577100) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026915282369413164) (lf 891813892295540772) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1204357) (lf 1035926879402246196) (lf 882806693175001126) (lf 1204357)) (node (lf 11611185285) (lf 864790090273521716) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 1103489669972656136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117024664420122824) (lf 7305631306099873546252) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 42334217805837) (lf 1117002666804314123) (lf 1071975470918910040) (lf 42334217805837)) (node (lf 26941055131685) (lf 8634031089679745056822) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013063) (lf 1103490771497566246) (lf 119311039013063) (lf 119311039013063)) (node (lf 1085498367919390896) (lf 7674566191972782178324) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 8412670166292385923136) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843418129) (lf 8781316786604770230280) (lf 62127843418129) (lf 62127843418129)) (node (lf 3244301) (lf 8781397859094644441110) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 7822230229749414133804) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 1117004865827684428) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 1071957875511640072) (lf 1777873) (lf 1777873)) (node (lf 3187075) (lf 7674755346455666966554) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 100064886997046) (lf 7969786166841337839658) (lf 1409359877)) (node (lf 12282290339) (lf 918833286070501428) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182403) (lf 1103500665357533196) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071986469458690218) (lf 7453277316283856453644) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7527046286980976582794) (lf 1026937272333533268) (lf 8781560015069509140550) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 8855464076158700388406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 1103496269726875696) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 855785094202769428) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 8855256896282189807644) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 8634112159970596012096) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 7305604282303086018568) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 1071957876451164182) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 7379562415175108132908) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 1080980466318393428) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 8781559980984648679432) (lf 15504007331) (lf 15504007331)) (node (lf 954848892238331932) (lf 909828290536620064) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 11074183301) (lf 1116994971498381370) (lf 7969930282029413957674) (lf 11074183301)) (node (lf 11879620745) (lf 1026919677798596660) (lf 11879620745) (lf 11879620745)) (node (lf 56629748359235) (lf 134702523662358) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856929895) (lf 8781623033578455236620) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 136348770959446) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 8855337977568157040698) (lf 16040468655) (lf 16040468655)) (node (lf 42336231399437) (lf 1103492972668338246) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 8781623037976501747732) (lf 16712130743) (lf 16712130743))) (node (node (lf 100065692762246) (lf 8486403079600620503068) (lf 100065692762246) (lf 100065692762246)) (node (lf 1499191) (lf 8486457146985404858440) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 828752500516749320) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309867) (lf 8781587010278994346006) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 1117018059967332438) (lf 12819325103) (lf 12819325103)) (node (lf 56631493189671) (lf 7674512144379207122956) (lf 56631493189671) (lf 56631493189671)) (node (lf 900814492802809900) (lf 828753601907441700) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 9740205138888510980100) (lf 918844284475113544) (lf 8781623053369664536624) (lf 9740205138888510980100)) (node (lf 96218878664867) (lf 8633941017687197483062) (lf 96218878664867) (lf 96218878664867)) (node (lf 1646665) (lf 1103473179177041956) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 6493947549655459119124) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 1117018059967332359) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333661712) (lf 7527172407557188288576) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1062963875027697860) (lf 7453115184498247565320) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16510730430) (lf 7453205264187376533526) (lf 16510730430) (lf 16510730430))) (node (node (lf 1269787) (lf 85767947468828) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 8634103157169387765832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 7231889363602151653384) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162439) (lf 7453223280784909303834) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 8486529189186280128556) (lf 1351717) (lf 1351717)) (node (lf 106115624206496) (lf 9150639028225121796196) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805189808295) (lf 6125012663782550487052) (lf 135805189808295) (lf 135805189808295)) (node (lf 1080958476085461003) (lf 1071957877390688292) (lf 1080958476085461003) (lf 1080958476085461003)))))) (node (node (node (node (node (lf 286725) (lf 837768496066019380) (lf 7969885242734605287460) (lf 286725)) (node (lf 55528894341157) (lf 9150666019036560490540) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 1103458883646619656) (lf 5033746499) (lf 5033746499)) (node (lf 16711999689) (lf 7231817308207136849932) (lf 16711999689) (lf 16711999689))) (node (node (lf 1138699) (lf 109960491614280) (lf 936856486981271620) (lf 1138699)) (node (lf 129205167038635) (lf 900819987072614454) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453641) (lf 1103489671851704356) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584202800) (lf 7453178241490100633620) (lf 7584202800) (lf 7584202800))) (node (node (lf 1812111379) (lf 1117019160754192486) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 8486403099391829803072) (lf 16174686383) (lf 16174686383)) (node (lf 5436465227) (lf 5682263782215928414216) (lf 5436465227) (lf 5436465227)) (node (lf 3260675) (lf 6493992586751244533782) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 1026906483659063324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719541) (lf 8855491107652069310536) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901717) (lf 828759097586614280) (lf 8120901717) (lf 8120901717)) (node (lf 3244363) (lf 828755800259641370) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 837769595309211702) (lf 1071957877524906022) (lf 1335431)) (node (lf 99517413499013) (lf 7527172400960118521908) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1103512759717183496) (lf 46734412161093) (lf 46734412161093)) (node (lf 60480320782378) (lf 7010501415318493364236) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 86321394720901) (lf 1026932874287022156) (lf 7969885257028256448574) (lf 86321394720901)) (node (lf 26391299309580) (lf 1035927976699150390) (lf 26391299309580) (lf 26391299309580)) (node (lf 13490512009) (lf 1103478677137915946) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 7453223277486374420500) (lf 811059) (lf 811059))) (node (node (lf 5704425491) (lf 7527082315773431414812) (lf 5704425491) (lf 5704425491)) (node (lf 3557187603) (lf 1026926274868330560) (lf 3557187603) (lf 3557187603)) (node (lf 14027432137) (lf 6272568599774962565128) (lf 14027432137) (lf 14027432137)) (node (lf 3211535) (lf 828759098526138390) (lf 3211535) (lf 3211535))) (node (node (lf 17594132365324) (lf 9150395803058917769260) (lf 17594132365324) (lf 17594132365324)) (node (lf 32438948806682) (lf 9150639015030982262860) (lf 32438948806682) (lf 32438948806682)) (node (lf 1859683) (lf 7305793433487435923464) (lf 1859683) (lf 1859683)) (node (lf 136348502523915) (lf 828753601639006240) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630618117) (lf 1053942377691824182) (lf 972878685991010346) (lf 4630618117)) (node (lf 127005875298467) (lf 8412670159695316156468) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377247941) (lf 1103475377126588436) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726117) (lf 909828289194442764) (lf 15906726117) (lf 15906726117))) (node (node (lf 647215) (lf 1117009265149542484) (lf 8781623067663315697738) (lf 647215)) (node (lf 4228259887) (lf 9150666024534118629430) (lf 4228259887) (lf 4228259887)) (node (lf 58829979639883) (lf 134703731900490) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 972878684514615316) (lf 2007253) (lf 2007253))) (node (node (lf 954848892909928580) (lf 8855274910680699322396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 29140413874196) (lf 7822338331533634011208) (lf 29140413874196) (lf 29140413874196)) (node (lf 116562394103954) (lf 6125039683181291503624) (lf 116562394103954) (lf 116562394103954)) (node (lf 3227941) (lf 7674728322658879438870) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 7527172396562072010796) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 9150611997831264501844) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778798148) (lf 5682263784414951669772) (lf 6778798148) (lf 6778798148)) (node (lf 1053928084040663068) (lf 7969849211738563002400) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 73735) (lf 105562176667712) (lf 936849889374634032) (lf 73735)) (node (lf 12416589961) (lf 9150611980239078457396) (lf 12416589961) (lf 12416589961)) (node (lf 56630687883331) (lf 1103492969715548186) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833871) (lf 6493929535256949604372) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288604689) (lf 128649974726667) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 8855392020763685584954) (lf 16040452263) (lf 16040452263)) (node (lf 43985633050636) (lf 1103500669920936016) (lf 43985633050636) (lf 43985633050636)) (node (lf 8121139288) (lf 7305604289999667413014) (lf 8121139288) (lf 8121139288))) (node (node (lf 5972877333) (lf 918820091662532636) (lf 5972877333) (lf 5972877333)) (node (lf 531458844581576742) (lf 1026930672914841672) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1098997070629994644) (lf 7969732104954111623176) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3309873) (lf 6493974574551758274586) (lf 3309873) (lf 3309873))) (node (node (lf 3422871587) (lf 8634031084182186917932) (lf 3422871587) (lf 3422871587)) (node (lf 4362584112) (lf 1117021358502264918) (lf 4362584112) (lf 4362584112)) (node (lf 15504007367) (lf 6051207673089068548108) (lf 15504007367) (lf 15504007367)) (node (lf 94563771711499) (lf 7969759141945038684196) (lf 94563771711499) (lf 94563771711499))))) (node (node (node (node (lf 548875) (lf 954862086109429812) (lf 828755801064947750) (lf 548875)) (node (lf 10773348923200854310916) (lf 819754094268170292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 1103469878763061256) (lf 14161584323) (lf 14161584323)) (node (lf 16175112393) (lf 7969687071156861091852) (lf 16175112393) (lf 16175112393))) (node (node (lf 614411) (lf 1035937874518523976) (lf 936857586492899398) (lf 614411)) (node (lf 129205167022243) (lf 8855337975369133785142) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166948361) (lf 1103500666968145956) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192107217) (lf 6272613642368306118676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 1117024658043895920) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 7822338327135587500096) (lf 16174686381) (lf 16174686381)) (node (lf 7449731147) (lf 828743704423596040) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 7969732112650693017622) (lf 3178761) (lf 3178761))) (node (node (lf 85772310036618) (lf 9150611967044938924060) (lf 85772310036618) (lf 85772310036618)) (node (lf 136902151184567) (lf 954875277229064268) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 7674638242969750470664) (lf 16711885001) (lf 16711885001)) (node (lf 3293521) (lf 7453277323980437848090) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597579) (lf 918834388870463542) (lf 7674737338654227218470) (lf 1597579)) (node (lf 1368103) (lf 8412616116499787612212) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1103473177566429196) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307900334251) (lf 7453232280287582666764) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 95118293049477) (lf 1080976068271767563) (lf 7674737355146901635140) (lf 95118293049477)) (node (lf 130303739125901) (lf 1026920777310224438) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564270277) (lf 1103492970789290026) (lf 14564270277) (lf 14564270277)) (node (lf 2007267) (lf 6494019607249497178132) (lf 2007267) (lf 2007267))) (node (node (lf 5704425477) (lf 8486313007608072929308) (lf 5704425477) (lf 5704425477)) (node (lf 12550840499) (lf 1026926274868363328) (lf 12550840499) (lf 12550840499)) (node (lf 14027432081) (lf 7231799291609604079624) (lf 14027432081) (lf 14027432081)) (node (lf 3326223) (lf 8781442895090918227990) (lf 3326223) (lf 3326223))) (node (node (lf 88521223348365) (lf 819749695953223724) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 1035944469373567060) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 8781532959386884407304) (lf 7181492323) (lf 7181492323)) (node (lf 837755301926486044) (lf 7453250305681208459296) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 9463472261) (lf 918836583665713163) (lf 7453367404769078444074) (lf 9463472261)) (node (lf 1368229) (lf 9150539922645040398388) (lf 1368229) (lf 1368229)) (node (lf 8412670172896167502018) (lf 1103492969312894996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175177933) (lf 7453340366678639755276) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433745) (lf 126452897726550) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 7527172404258653405242) (lf 7449468971) (lf 7449468971)) (node (lf 112163810721930) (lf 1103490773108179006) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147479) (lf 7969876226739257507860) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087519248516) (lf 8633941003393546321948) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 99517816152213) (lf 8486421118188385828936) (lf 99517816152213) (lf 99517816152213)) (node (lf 48384216547348) (lf 7231844327605877866504) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260711) (lf 7674737329858134196246) (lf 3260711) (lf 3260711))) (node (node (lf 4362346513) (lf 8412616112101741101100) (lf 4362346513) (lf 4362346513)) (node (lf 11732412989545260630046) (lf 9150639019429028773972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15906676963) (lf 6272559594774731063308) (lf 15906676963) (lf 15906676963)) (node (lf 810742499986800684) (lf 7674737335355692335136) (lf 810742499986800684) (lf 810742499986800684)))) (node (node (node (lf 1122439) (lf 1026926274868150283) (lf 7305793455477668479024) (lf 1122439)) (node (lf 828759099600830600) (lf 9150666023434607001652) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821732469624815622) (lf 134702523744288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194347) (lf 7453160227091591118868) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 136347495645195) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446959) (lf 1080966172667199546) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871749) (lf 5682227753418909384712) (lf 130305886871749) (lf 130305886871749)) (node (lf 16711884985) (lf 6125039690877872898070) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214764553) (lf 954848888681562140) (lf 2214764553) (lf 2214764553)) (node (lf 105015777091735) (lf 1117002666804428872) (lf 105015777091735) (lf 105015777091735)) (node (lf 531473140380483654) (lf 7305658325498614562824) (lf 531473140380483654) (lf 531473140380483654)) (node (lf 3277119) (lf 7305631313796454940698) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 1026915279752052780) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389105) (lf 1117018059967332442) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781959) (lf 7231799293808627335180) (lf 16577781959) (lf 16577781959)) (node (lf 94567328858156) (lf 7969786163542802956324) (lf 94567328858156) (lf 94567328858156))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965375336500) (lf 7453277330577507614758) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 9150422829054728552500) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 1103478674856214536) (lf 15235342531) (lf 15235342531)) (node (lf 2040049) (lf 828750301761896460) (lf 2040049) (lf 2040049))) (node (node (lf 1663115) (lf 1080973871060746312) (lf 1071967774337515594) (lf 1663115)) (node (lf 8633913990596238000266) (lf 954863182332723254) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502125765) (lf 134702523793446) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177905) (lf 7231844334202947633172) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403111059) (lf 7379472334386467536924) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 9150503900445091135552) (lf 12953460881) (lf 12953460881)) (node (lf 62127843434573) (lf 7453151213295266594824) (lf 62127843434573) (lf 62127843434573)) (node (lf 3326217) (lf 7453232285785140805654) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 9150539935839179931724) (lf 16711622837) (lf 16711622837)) (node (lf 6107578394) (lf 909828288926007304) (lf 6107578394) (lf 6107578394)) (node (lf 3309935) (lf 7453340374375221149722) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 100064618528822) (lf 8781623047872106397734) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 9150485879449511854132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853827) (lf 1103486371706159116) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411765419) (lf 7969759128750899150860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 116557292945492) (lf 7969930296323065118788) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1116992771199811638) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399305) (lf 1103489672657010736) (lf 14027399305) (lf 14027399305)) (node (lf 2023635) (lf 828759098391920660) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 7822239228152575868956) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 8486529200181396406336) (lf 12282388643) (lf 12282388643)) (node (lf 16174948497) (lf 7969669054559328321544) (lf 16174948497) (lf 16174948497)) (node (lf 3293463) (lf 909828289865531414) (lf 3293463) (lf 3293463))) (node (node (lf 86321998758028) (lf 9150404810258172526636) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816283967642) (lf 1026937269984641108) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 8781541966586139164680) (lf 15369789603) (lf 15369789603)) (node (lf 900805692213133323) (lf 8781442900588476366880) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 10000375941) (lf 1026922976333217803) (lf 7674755355251759988778) (lf 10000375941)) (node (lf 1515687) (lf 1053941275965440052) (lf 1515687) (lf 1515687)) (node (lf 8412670172895966150788) (lf 1103469879702585366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906480301) (lf 7674755338759085572108) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 131950724382806) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 8412616119798322495546) (lf 11879702699) (lf 11879702699)) (node (lf 1679437) (lf 1103490773510832196) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 7969903248337021779988) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838725143) (lf 900805693153017884) (lf 5838725143) (lf 5838725143)) (node (lf 9002839869819446395028) (lf 954873077937373256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 7969714090555602108424) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195179) (lf 7969903249436533407766) (lf 3195179) (lf 3195179))) (node (node (lf 12953329821) (lf 9150485875051465343020) (lf 12953329821) (lf 12953329821)) (node (lf 12953575607) (lf 131948912263254) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 7231790286609372577804) (lf 15369543845) (lf 15369543845)) (node (lf 864785690750451723) (lf 8781559994178788212768) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1122313) (lf 1116998269764829248) (lf 7969885249331675054128) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 7822284278442500816950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035937878814244998) (lf 1103496268653133856) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943847) (lf 6051225691885624573972) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456905) (lf 1053967664244621323) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 9150620990736868098106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724033677) (lf 6493884492663606050824) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023663) (lf 7010483406417541988374) (lf 2023663) (lf 2023663))) (node (node (lf 48380659286036) (lf 8634031075386093895708) (lf 48380659286036) (lf 48380659286036)) (node (lf 105015642742935) (lf 1080973869248626760) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 8781397851398063046664) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195205) (lf 6272631660065350516762) (lf 3195205) (lf 3195205))) (node (node (lf 12013887651) (lf 1035922479141044268) (lf 12013887651) (lf 12013887651)) (node (lf 869299194036617376) (lf 1117024657037197402) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 127008828350631) (lf 8781325796003048243212) (lf 127008828350631) (lf 127008828350631)) (node (lf 1053936879865249836) (lf 909828290805055524) (lf 1053936879865249836) (lf 1053936879865249836))))) (node (node (node (node (lf 1335429) (lf 1053941278180196404) (lf 891813892429758502) (lf 1335429)) (node (lf 15369347237) (lf 864790090541957172) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1103490769484300296) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 7453205258689818394636) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 1117002668079775816) (lf 7453367415764194721854) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 8855392018564662329398) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 1103492970520854566) (lf 14027399367) (lf 14027399367)) (node (lf 974947) (lf 7969714097152671875092) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 8486457142587358347328) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396576851988690042896) (lf 5682272789415183171592) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260685) (lf 6494019608349008805910) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 810742496966901804) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 1117004865827717196) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777825) (lf 7305766411889671651336) (lf 1777825) (lf 1777825)) (node (lf 3219847) (lf 7969903251635556663322) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 1026920779659116598) (lf 882806693443436586) (lf 2483101701)) (node (lf 15503515811) (lf 8412634130898297126964) (lf 15503515811) (lf 15503515811)) (node (lf 117111747322053) (lf 1103464382010146836) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071986469458493610) (lf 7969786150348663422988) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046286980775231620) (lf 1026937272601968724) (lf 7969930297422576746566) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 9150611981338590085174) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033081294923) (lf 1103500667773452336) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 882806691967041556) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670533) (lf 9150404801462079504412) (lf 117108525670533) (lf 117108525670533)) (node (lf 6863008549520194945170) (lf 9150620994035402981440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107603027) (lf 7453178234893030866952) (lf 6107603027) (lf 6107603027)) (node (lf 3293467) (lf 7453340372176197894166) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 7822284272944942678060) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244527) (lf 1117009263874228308) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 7969930263337716285448) (lf 15772442819) (lf 15772442819)) (node (lf 85771235803164) (lf 936849888300892192) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 13221666949) (lf 900825487650652224) (lf 8781623050071129653290) (lf 13221666949)) (node (lf 1450149) (lf 1035926877187555380) (lf 1450149) (lf 1450149)) (node (lf 47834058006599) (lf 1103496267982045206) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929871) (lf 5682272796012252938260) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957261) (lf 125353386082394) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 9150485882748046737466) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 1103496271203270726) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023655) (lf 5903651740395191353366) (lf 2023655) (lf 2023655))) (node (node (lf 10134634630) (lf 8633977032190565351452) (lf 10134634630) (lf 10134634630)) (node (lf 34638307680295) (lf 8634031099575349706824) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 7231862342004387381256) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178801) (lf 8781623039076013375510) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 954857684774584364) (lf 2617548835) (lf 2617548835)) (node (lf 12819292335) (lf 1053968763756265558) (lf 12819292335) (lf 12819292335)) (node (lf 61029808136231) (lf 7969660049559096819724) (lf 61029808136231) (lf 61029808136231)) (node (lf 918828887084204043) (lf 7453232293481722200100) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 9731907717) (lf 954873081225707592) (lf 909831590682116158) (lf 9731907717)) (node (lf 102816082665643) (lf 9150449851752004452406) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 1103475378200330276) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317913796782) (lf 828747003763834900) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14027202705) (lf 1117018060974129252) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 7822320312737077985344) (lf 11879702701) (lf 11879702701)) (node (lf 936861435992506508) (lf 7674476113383164837896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162371) (lf 7674566193072293806102) (lf 3162371) (lf 3162371))) (node (node (lf 50029859676187) (lf 1026906483659030556) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651925142) (lf 8855464086054305038408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 7305676339897124077576) (lf 5973401673) (lf 5973401673)) (node (lf 3227975) (lf 6272640667264605274138) (lf 3227975) (lf 3227975))) (node (node (lf 29140078338083) (lf 9150611975841031946284) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115221553312) (lf 9150666049822886068324) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870067985174806694) (lf 6272586616372495335436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1116987274648551468) (lf 7453340379872779288612) (lf 1116987274648551468) (lf 1116987274648551468)))))) (node (node (node (node (node (lf 548869) (lf 900818890580885556) (lf 7969903257133114802212) (lf 548869)) (node (lf 55528357404677) (lf 7379517383576880857140) (lf 55528357404677) (lf 55528357404677)) (node (lf 6644392003) (lf 1103463281693196296) (lf 6644392003) (lf 6644392003)) (node (lf 2040039) (lf 7305604284502109274124) (lf 2040039) (lf 2040039))) (node (node (lf 106507) (lf 109960491647048) (lf 972885284000301124) (lf 106507)) (node (lf 102816082649251) (lf 8412616117599299239990) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964745) (lf 1103490771363348516) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129789599792) (lf 7674539170375017906196) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1812127763) (lf 1080992560946429963) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 8633977051981774651456) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465223) (lf 5903624711100845686792) (lf 5436465223) (lf 5436465223)) (node (lf 3293443) (lf 828752501456273430) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 1035913683048022044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 9150639012831959007304) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 7231916385199915925512) (lf 8120901705) (lf 8120901705)) (node (lf 3178833) (lf 7010528444612839030810) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 837769595577647158) (lf 7453340380972290916390) (lf 1597575)) (node (lf 125906229502117) (lf 7822320306140008218676) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505183301) (lf 1103463281961631756) (lf 55530505183301) (lf 55530505183301)) (node (lf 58830449360938) (lf 7453223273088327909388) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 95118293082253) (lf 1026932871938015243) (lf 7674755366246876266558) (lf 95118293082253)) (node (lf 24741830492172) (lf 1053942375477067830) (lf 24741830492172) (lf 24741830492172)) (node (lf 119311039013061) (lf 134702523826218) (lf 119311039013061) (lf 119311039013061)) (node (lf 679987) (lf 6272640663966070390804) (lf 679987) (lf 679987))) (node (node (lf 29139004465171) (lf 810733700605444124) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 1053947873035206720) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 6493929528659879837704) (lf 132505178579145) (lf 132505178579145)) (node (lf 3244303) (lf 7453277321781414592534) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 7379517379178834346028) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 9150666036628746534988) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 7453367386077380771848) (lf 6913040483) (lf 6913040483)) (node (lf 774704907143184412) (lf 7453232291282698944544) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 2483200005) (lf 1116992772206690358) (lf 1071957877793341482) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8486457135990288580660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 1103478675661520916) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726093) (lf 936849886958714892) (lf 15906726093) (lf 15906726093))) (node (node (lf 81605370723245044590002182) (lf 9328869462) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 7379562422871689527354) (lf 7449485359) (lf 7449485359)) (node (lf 99739700883462732043010058) (lf 134704134553680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 1071957876316946452) (lf 2007221) (lf 2007221))) (node (node (lf 954862087519248530) (lf 9150422815860589019164) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557064724) (lf 918844280918343752) (lf 3557064724) (lf 3557064724)) (node (lf 1744981) (lf 6493974564656153624584) (lf 1744981) (lf 1744981)) (node (lf 3162407) (lf 7969876227838769135638) (lf 3162407) (lf 3162407))) (node (node (lf 2214846493) (lf 7822320301741961707564) (lf 2214846493) (lf 2214846493)) (node (lf 96111964126363120197550110) (lf 8634112170965712289876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778798116) (lf 5903624713299868942348) (lf 6778798116) (lf 6778798116)) (node (lf 1080949681804935196) (lf 7305793446681575456800) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 188423) (lf 105562445103168) (lf 972878686393663536) (lf 188423)) (node (lf 1515697) (lf 8634112153373526245428) (lf 1515697) (lf 1515697)) (node (lf 56630687948871) (lf 1103472079396962336) (lf 56630687948871) (lf 56630687948871)) (node (lf 110620845065368920025317422) (lf 828744804740546580) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 128652189450330) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 9150539925943575281722) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 1103512765085892696) (lf 114912724082885) (lf 114912724082885)) (node (lf 991350) (lf 7453178242589612261398) (lf 991350) (lf 991350))) (node (node (lf 2214780937) (lf 8412634117704157593628) (lf 2214780937) (lf 2214780937)) (node (lf 531458844581576726) (lf 1035937872303800392) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 48934106488855) (lf 6272640657369000624136) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326257) (lf 828750302701420570) (lf 3326257) (lf 3326257))) (node (node (lf 6644097059) (lf 8855392013067104190508) (lf 6644097059) (lf 6644097059)) (node (lf 4362584096) (lf 1117024657037197398) (lf 4362584096) (lf 4362584096)) (node (lf 16577847527) (lf 6272568601973985820684) (lf 16577847527) (lf 16577847527)) (node (lf 94567328825388) (lf 828759099465662500) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 286739) (lf 954862086377865268) (lf 7453250308979743342630) (lf 286739)) (node (lf 11611185315) (lf 9150404814656219037748) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 1103472077786349576) (lf 15235326147) (lf 15235326147)) (node (lf 1974501) (lf 6051252709085342334988) (lf 1974501) (lf 1974501))) (node (node (lf 1155211) (lf 1053952273028038728) (lf 972886383511928902) (lf 1155211)) (node (lf 6862972516324592599178) (lf 9150485880549023481910) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852041) (lf 1103512761596231716) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192107185) (lf 6493974571253223391252) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 1117024658312331376) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 918839882871832640) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731143) (lf 7010429355525432049672) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 8781388851895389683734) (lf 3211529) (lf 3211529))) (node (node (lf 102265051635850) (lf 8855473069064303984668) (lf 102265051635850) (lf 102265051635850)) (node (lf 16711622839) (lf 8412670172889455689804) (lf 16711622839) (lf 16711622839)) (node (lf 136354006204616) (lf 7969786148149640167432) (lf 136354006204616) (lf 136354006204616)) (node (lf 3342673) (lf 891813891624452122) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 954863185621057590) (lf 7969885243834116915238) (lf 1335443)) (node (lf 56628540137507) (lf 8486403092794760036404) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530505150469) (lf 1103475376589717516) (lf 55530505150469) (lf 55530505150469)) (node (lf 130307900137643) (lf 6494019602851450667020) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112710479093893) (lf 1117004865827602439) (lf 7969885260326791331908) (lf 112710479093893)) (node (lf 97318390243469) (lf 1035927976699183158) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502109321) (lf 1103500667370799146) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007251) (lf 7010528441314304147476) (lf 2007251) (lf 2007251))) (node (node (lf 5704687637) (lf 8855247889082935050268) (lf 5704687637) (lf 5704687637)) (node (lf 12148170915) (lf 1035933474257322048) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 7305586267904576503816) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195157) (lf 855785094336987158) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 819749696221659180) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155454634) (lf 1053958868151484500) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504023779) (lf 7453376393276635529224) (lf 15504023779) (lf 15504023779)) (node (lf 864776899690758172) (lf 7674611234566125731872) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 10000343173) (lf 954865384912748602) (lf 7969876238833885413418) (lf 10000343173)) (node (lf 12416589991) (lf 98962087002164) (lf 12416589991) (lf 12416589991)) (node (lf 7822338331541218279556) (lf 1103496267847827476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175177901) (lf 7305793435686459179020) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433739) (lf 126450683002891) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 7822320309438543102010) (lf 4228243495) (lf 4228243495)) (node (lf 128656552321162) (lf 1103496270666399806) (lf 128656552321162) (lf 128656552321162)) (node (lf 8121147447) (lf 7674737328758622568468) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 9150449837458353291292) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8633995070778330677320) (lf 101716973625493) (lf 101716973625493)) (node (lf 396363501956268052) (lf 7305631303900850290696) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3309863) (lf 7969885235038023893014) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 8486403088396713525292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405495) (lf 9150666041026793046100) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789637) (lf 6493920523659648335884) (lf 15369789637) (lf 15369789637)) (node (lf 810742500255236140) (lf 7969885240535582031904) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1237127) (lf 1035933476472012864) (lf 7674728336952530599984) (lf 1237127)) (node (lf 1400875) (lf 7379535399074901999670) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 1103486373048336416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090799) (lf 7674521155976508391444) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456909) (lf 136348770959450) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1116994970223034426) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 5903588682303826657288) (lf 112713566560397) (lf 112713566560397)) (node (lf 1121531563521802424) (lf 6272613643467817746454) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972959253) (lf 954848888949997596) (lf 5972959253) (lf 5972959253)) (node (lf 101717107859607) (lf 1026930672914874440) (lf 101717107859607) (lf 101717107859607)) (node (lf 531473140380483606) (lf 7453232278088559411208) (lf 531473140380483606) (lf 531473140380483606)) (node (lf 3309887) (lf 7453205266386399789082) (lf 3309887) (lf 3309887))) (node (node (lf 11476983971) (lf 1035922479141011500) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389089) (lf 1080990361923141722) (lf 106115691389089) (lf 106115691389089)) (node (lf 15503777959) (lf 7453160222693544607756) (lf 15503777959) (lf 15503777959)) (node (lf 1026915282100977708) (lf 855785095276511268) (lf 1026915282100977708) (lf 1026915282100977708))))) (node (node (node (node (lf 1106053) (lf 98962086723595) (lf 8781442903887011250214) (lf 1106053)) (node (lf 125906229436579) (lf 7379562419573154644020) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 134702523547656) (lf 14161633475) (lf 14161633475)) (node (lf 1974473) (lf 7010483400919983849484) (lf 1974473) (lf 1974473))) (node (node (lf 1155085) (lf 1117002666804314119) (lf 972891881070067792) (lf 1155085)) (node (lf 8633913991695749628042) (lf 8412670160794827784246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512069) (lf 1103486373450989606) (lf 13490512069) (lf 13490512069)) (node (lf 132507057660081) (lf 7305631310497920057364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 7822194192156302082076) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 954868679890862144) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434569) (lf 7674512142180183867400) (lf 62127843434569) (lf 62127843434569)) (node (lf 3178765) (lf 7674593214670058078230) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 7379508371979579588652) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 1035940071327055948) (lf 16711688377) (lf 16711688377)) (node (lf 6107512858) (lf 936849886690279432) (lf 6107512858) (lf 6107512858)) (node (lf 3342703) (lf 7969876230037792391194) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1089541) (lf 100061329932299) (lf 828759099868315690) (lf 1089541)) (node (lf 10847144912193109417990) (lf 7822338320538517733428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289283) (lf 1103490769752735756) (lf 117111747289283) (lf 117111747289283)) (node (lf 129207851638955) (lf 828759097855049740) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 116554273030155) (lf 8781623064364780814404) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 8486529194683838267446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564270217) (lf 1103490772168654896) (lf 14564270217) (lf 14564270217)) (node (lf 2023603) (lf 7010555462912068419604) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 819740899860201500) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 8634103152771341254720) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823225868432) (lf 8781325793804024987656) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3162395) (lf 936849887629803542) (lf 3162395) (lf 3162395))) (node (node (lf 87971467526284) (lf 7379535393577343860780) (lf 87971467526284) (lf 87971467526284)) (node (lf 855786745484361882) (lf 1035944469373599828) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772475619) (lf 7674755336560062316552) (lf 15772475619) (lf 15772475619)) (node (lf 900805696709787676) (lf 855785095008075808) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 11074117765) (lf 1053944576715079738) (lf 7969903260431649685546) (lf 11074117765)) (node (lf 1368201) (lf 1080962874132316212) (lf 1368201) (lf 1368201)) (node (lf 8412670172896167501956) (lf 1103473178237517846) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8855504637150434525356) (lf 7969903243938975268876) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140957193) (lf 136348502523990) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 8486403096093294919738) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921925) (lf 1103496271069052996) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040055) (lf 8781559987581718446100) (lf 2040055) (lf 2040055))) (node (node (lf 5838921751) (lf 900805693421453340) (lf 5838921751) (lf 5838921751)) (node (lf 1098977826827436180) (lf 954873078205808712) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307530389) (lf 6272631650169745866760) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244331) (lf 8781559988681230073878) (lf 3244331) (lf 3244331))) (node (node (lf 12953329809) (lf 7822338316140471222316) (lf 12953329809) (lf 12953329809)) (node (lf 12953575599) (lf 136347495645270) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 7305577262904345001996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 864785695783780396) (lf 8781587015776552484896) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 4899020805) (lf 1116998270033264704) (lf 7969903263730184568880) (lf 4899020805)) (node (lf 90068884532267570048622602) (lf 864791189785149494) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 126457260597382) (lf 1103500666699710496) (lf 126457260597382) (lf 126457260597382)) (node (lf 131407411994799) (lf 6125012668180596998164) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940553) (lf 1080989263955099748) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 9150639005135377612858) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306155323533) (lf 7231754255613330292744) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023615) (lf 7231844335302459260950) (lf 2023615) (lf 2023615))) (node (node (lf 48379988181000) (lf 8855392004271011168284) (lf 48379988181000) (lf 48379988181000)) (node (lf 135802505322663) (lf 1117002666804461640) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 6494019600652427411464) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227973) (lf 6493992588950267789338) (lf 3227973) (lf 3227973))) (node (node (lf 15235113123) (lf 1053936877918961708) (lf 15235113123) (lf 15235113123)) (node (lf 106115624272048) (lf 8855473108646722584676) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726941383) (lf 5903651734897633214476) (lf 135805726941383) (lf 135805726941383)) (node (lf 1053936877918584843) (lf 936849888569327652) (lf 1053936877918584843) (lf 1053936877918584843))))) (node (node (node (node (lf 1597573) (lf 1116991671687872519) (lf 909828290939273254) (lf 1597573)) (node (lf 12148056197) (lf 8486367063997741006900) (lf 12148056197) (lf 12148056197)) (node (lf 42336097181763) (lf 1103492968507588616) (lf 42336097181763) (lf 42336097181763)) (node (lf 61030076604459) (lf 7674566187574735667212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 954875280248963148) (lf 7969876249829001691198) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 9150539923744552026166) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 1103496269055787046) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 6272631656766815633428) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 9150359765465805717532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8634031095177303195712) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 5903633718300100444168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293453) (lf 828755799991205910) (lf 3293453) (lf 3293453))) (node (node (lf 17594132414484) (lf 8412526040109193527340) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293674) (lf 8486529206778466173004) (lf 34088820293674) (lf 34088820293674)) (node (lf 1712289) (lf 7453340364479616499720) (lf 1712289) (lf 1712289)) (node (lf 109960223064075) (lf 828752502127362080) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 4630585349) (lf 1026920779927552054) (lf 891813892698193962) (lf 4630585349)) (node (lf 12282355879) (lf 9150503893848021368884) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 1103469879568367636) (lf 112713432342661) (lf 112713432342661)) (node (lf 1062978719843958954) (lf 855785093665898508) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 253969) (lf 1053958868151468043) (lf 8781587036667273412678) (lf 253969)) (node (lf 1433647) (lf 8634112154473037873206) (lf 1433647) (lf 1433647)) (node (lf 58829174317131) (lf 134702926594110) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108019663920054450) (lf 891813891221798932) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117110136348821) (lf 7379535384781250838556) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 8855491103254022799424) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 7674539163777948139528) (lf 6107619411) (lf 6107619411)) (node (lf 3178785) (lf 7969849206241004863510) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 864785692227010604) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244511) (lf 8486529211176512684116) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442787) (lf 8781587002582412951560) (lf 15772442787) (lf 15772442787)) (node (lf 1026906486007955484) (lf 972878685319921696) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 13221798021) (lf 900825483422728203) (lf 882806693846089776) (lf 13221798021)) (node (lf 12416491657) (lf 1053941275965472820) (lf 12416491657) (lf 12416491657)) (node (lf 56630151028807) (lf 1103500666028621846) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929839) (lf 5903633724897170210836) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731785) (lf 125351037190155) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 9150503897146556252218) (lf 12819226795) (lf 12819226795)) (node (lf 43985633099844) (lf 1103500669249847366) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023607) (lf 6272586621870053474326) (lf 2023607) (lf 2023607))) (node (node (lf 12215050374) (lf 8855337961075482624028) (lf 12215050374) (lf 12215050374)) (node (lf 34638307581975) (lf 8855392028460266979400) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109332) (lf 7305649318299359805448) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211569) (lf 6051252716781923729434) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 954857685043019820) (lf 2885984291) (lf 2885984291)) (node (lf 864796144299327662) (lf 1080990361923141718) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 65427854647335) (lf 8781316788803793485836) (lf 65427854647335) (lf 65427854647335)) (node (lf 918828891312324652) (lf 828755800930730020) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 13490004101) (lf 954873081494143048) (lf 1071961177267748926) (lf 13490004101)) (node (lf 129204361732267) (lf 7527172402059630149686) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964805) (lf 1103478676735262756) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 7010456383720266088468) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 1117018061242564708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 900825484362317888) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062963875027697804) (lf 7969624018563054534664) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3187075) (lf 7969714098252183502870) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 1035913683047989276) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 9150611991234194735176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 7453250292487068925960) (lf 8120901719) (lf 8120901719)) (node (lf 3293511) (lf 828753601236353050) (lf 3293511) (lf 3293511))) (node (node (lf 55528357404707) (lf 8855473077860397006892) (lf 55528357404707) (lf 55528357404707)) (node (lf 1597507) (lf 9150639029324633423974) (lf 1597507) (lf 1597507)) (node (lf 15504023753) (lf 6493947545257412608012) (lf 15504023753) (lf 15504023753)) (node (lf 1116987274916986924) (lf 7305793448880598712356) (lf 1116987274916986924) (lf 1116987274916986924)))))) (node (node (node (node (node (lf 155659) (lf 900818890849321012) (lf 7969930278730879074340) (lf 155659)) (node (lf 55528894275589) (lf 7822239241346715402292) (lf 55528894275589) (lf 55528894275589)) (node (lf 13356277955) (lf 1103464381204840456) (lf 13356277955) (lf 13356277955)) (node (lf 1892553) (lf 7453178237092054122508) (lf 1892553) (lf 1892553))) (node (node (lf 221195) (lf 1026930675263766600) (lf 1071964475802632260) (lf 221195)) (node (lf 129204361715875) (lf 8486403093894271664182) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933703852101) (lf 1103492970386636836) (lf 48933703852101) (lf 48933703852101)) (node (lf 7583957040) (lf 6051252713483388846100) (lf 7583957040) (lf 7583957040))) (node (node (lf 3422740499) (lf 1117021359509012586) (lf 3422740499) (lf 3422740499)) (node (lf 12953460909) (lf 8855337980866691924032) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 6124985639985762959368) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 7453223278585886048278) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 1116978477548650524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136901614297269) (lf 9150666034429723279432) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564368585) (lf 7305703361494888349704) (lf 14564368585) (lf 14564368585)) (node (lf 3211601) (lf 7453250302382673575962) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 900819985864507399) (lf 7305793449980110340134) (lf 1204363)) (node (lf 125906229436549) (lf 900818887292551220) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336097181701) (lf 1103464381473275916) (lf 42336097181701) (lf 42336097181701)) (node (lf 131407546245323) (lf 7969732107153134878732) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112710479126669) (lf 1053954470104891403) (lf 7969903271426765963326) (lf 112710479126669)) (node (lf 26391299260428) (lf 1080963973643943990) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027399365) (lf 1103489672254357546) (lf 14027399365) (lf 14027399365)) (node (lf 64877763379250) (lf 828753600833699860) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3557007381) (lf 810733700873879580) (lf 3557007381) (lf 3557007381)) (node (lf 3691405347) (lf 1080969471202082880) (lf 3691405347) (lf 3691405347)) (node (lf 114912724066449) (lf 828744803935240200) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260687) (lf 7674638250666331865110) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 7527091331768779194412) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 116554273046612) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 7674728314962298044424) (lf 7181475939) (lf 7181475939)) (node (lf 810733704162213916) (lf 7969741125347505913888) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 4630683653) (lf 1116992772475125814) (lf 7453340383171314171946) (lf 4630683653)) (node (lf 11879637157) (lf 8634031088580233429044) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311429) (lf 134702523645972) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726061) (lf 972878683977744396) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 125351037157387) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 7822284280641524072506) (lf 3154468903) (lf 3154468903)) (node (lf 99740291179273090748661770) (lf 134704671424600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 7453340371076686266388) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 7379562406379015110684) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 918844281186779208) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 828750301493461000) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211559) (lf 8781532967083465801750) (lf 3211559) (lf 3211559))) (node (node (lf 4362346527) (lf 900814489246040108) (lf 4362346527) (lf 4362346527)) (node (lf 11732417495893935505438) (lf 8855473099850629562452) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 55531914428452) (lf 6051198665889813790732) (lf 55531914428452) (lf 55531914428452)) (node (lf 1116978478555529244) (lf 7674728328156437577760) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 319495) (lf 105562176700480) (lf 1071957878195994672) (lf 319495)) (node (lf 1450121) (lf 9150620987438333214772) (lf 1450121) (lf 1450121)) (node (lf 98530627489893313900199942) (lf 1103473178908606496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503521126143398363182) (lf 7010438369321756573716) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5436219409) (lf 131950455947354) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 1026922976333447226) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323595) (lf 5460866824533992112136) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121139288) (lf 7969687076654419230742) (lf 8121139288) (lf 8121139288))) (node (node (lf 5972959255) (lf 8855355975473992138780) (lf 5972959255) (lf 5972959255)) (node (lf 531454995955236886) (lf 1053952271081717832) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 47834326425623) (lf 828753600028393480) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211583) (lf 7010483408616565243930) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 35738289045536) (lf 1035953265466703962) (lf 35738289045536) (lf 35738289045536)) (node (lf 16040911047) (lf 6493929530858903093260) (lf 16040911047) (lf 16040911047)) (node (lf 94567060422700) (lf 7010555471708161441828) (lf 94567060422700) (lf 94567060422700))))) (node (node (node (node (lf 548883) (lf 98965106901044) (lf 7969759143044550311974) (lf 548883)) (node (lf 12148056227) (lf 7379535397975390371892) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 1103473177297993736) (lf 13624729795) (lf 13624729795)) (node (lf 2040037) (lf 6125039685380314759180) (lf 2040037) (lf 2040037))) (node (node (lf 1269899) (lf 1053952273296474184) (lf 936859785516154954) (lf 1269899)) (node (lf 8633859947400709554314) (lf 8486421108292781178934) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 396360752573235268) (lf 1103475378334548006) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 16175194321) (lf 828750302298767380) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 8486421113790339317824) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 7231790284410349322248) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 837755303000948874) (lf 9150620974244193681436) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953526453) (lf 8486457149184428113996) (lf 12953526453) (lf 12953526453)) (node (lf 50033349713947) (lf 882806691161735176) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 909828290133966874) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 954863185889493046) (lf 7969903258232626429990) (lf 1597587)) (node (lf 56628540203047) (lf 8633977045384704884788) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042021381) (lf 1103478675124649996) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407411962059) (lf 828755799320117260) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 1117004866834595916) (lf 8781541999571487998020) (lf 112711552835717)) (node (lf 130304007577741) (lf 1053942375477100598) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 1103512761998884906) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 7453250299084138692628) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 9150395794262824747036) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 1080969471202115648) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 7453160220494521352200) (lf 16174948553) (lf 16174948553)) (node (lf 3227927) (lf 882806692101259286) (lf 3227927) (lf 3227927))) (node (node (lf 87971467575444) (lf 8412535047308448284716) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155454618) (lf 1080980466318360660) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772459235) (lf 7674737322161552801800) (lf 15772459235) (lf 15772459235)) (node (lf 900805692213133319) (lf 7453277327278972731424) (lf 900805692213133319) (lf 900805692213133319)))) (node (node (node (lf 11074084997) (lf 102263641784378) (lf 7453376411968333201450) (lf 11074084997)) (node (lf 1450151) (lf 1026919677798563892) (lf 1450151) (lf 1450151)) (node (lf 8412634141899923931268) (lf 1103500665894404116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 7969876222341210996748) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 128649974693899) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 900822185827434554) (lf 7449468967) (lf 7449468967)) (node (lf 1053954476615417994) (lf 1103500668712976446) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798679) (lf 7969885233938512265236) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691175955) (lf 7527172387765978988572) (lf 3691175955) (lf 3691175955)) (node (lf 1098979476296319140) (lf 8855355999663247949896) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 46734747664404) (lf 7453205256490795139080) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326247) (lf 8781541974282720559126) (lf 3326247) (lf 3326247))) (node (node (lf 106113677893777) (lf 8633977040986658373676) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405487) (lf 125351037190230) (lf 106115691405487) (lf 106115691405487)) (node (lf 15906676933) (lf 828743704692031500) (lf 15906676933) (lf 15906676933)) (node (lf 819749699241558060) (lf 7674755349754201849888) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 1368199) (lf 1053947873035026443) (lf 7969876242132420296752) (lf 1368199)) (node (lf 58827831877675) (lf 9150422830154240180278) (lf 58827831877675) (lf 58827831877675)) (node (lf 109964519030918) (lf 1103490771094913056) (lf 109964519030918) (lf 109964519030918)) (node (lf 16175194343) (lf 7969669061156398088212) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 1035953267681312868) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 1116994970223067194) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886871693) (lf 6051162634893771505672) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007277) (lf 6493974572352735019030) (lf 2007277) (lf 2007277))) (node (node (lf 5972860937) (lf 8412670146501176623132) (lf 5972860937) (lf 5972860937)) (node (lf 105015642841255) (lf 1035937872303833160) (lf 105015642841255) (lf 105015642841255)) (node (lf 4353827965996922093590) (lf 7674593206973476683784) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3350935) (lf 7674566195271317061658) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 1080958476085805100) (lf 12013854883) (lf 12013854883)) (node (lf 106115691323553) (lf 1117019159478976602) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 7674521151578461880332) (lf 131407143526599) (lf 131407143526599)) (node (lf 1026915279751708683) (lf 882806693040783396) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1138821) (lf 98965375369268) (lf 855785095410728998) (lf 1138821)) (node (lf 12148121765) (lf 7822284277342989189172) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 1103486371437723656) (lf 15235375299) (lf 15235375299)) (node (lf 2040009) (lf 7231844329804901122060) (lf 2040009) (lf 2040009))) (node (node (lf 42333143965709) (lf 1117002667811340360) (lf 1071971072872398928) (lf 42333143965709)) (node (lf 1417261) (lf 8486457137089800208438) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1103489671985922086) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174948529) (lf 7453205263087864905748) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161207443) (lf 774704903586414620) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 954868680159297600) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418185) (lf 7969660047360073564168) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195149) (lf 7969741119849947774998) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 7527082324569524437036) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116998273120780468) (lf 1080976068271849548) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 50033282596890) (lf 972878683709308936) (lf 50033282596890) (lf 50033282596890)) (node (lf 3252619) (lf 7969885237237047148570) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 100064886964278) (lf 7453277332776530870314) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 918833285802065972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311491) (lf 1103496267310956556) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071986469458690250) (lf 7010555458514021908492) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7527046280383705464964) (lf 116557561413716) (lf 7969903275824812474438) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 8634103147273783115830) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7969930299079227113608) (lf 1103492971191943216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1859795) (lf 7453277320681902964756) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 819740900128636956) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 9150611986836148224064) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 5903651732698609958920) (lf 1728595) (lf 1728595)) (node (lf 3195163) (lf 972878684648833046) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 9150422824656682041388) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 1053958868151517268) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 7969903241739952013320) (lf 15504007363) (lf 15504007363)) (node (lf 918820094950866972) (lf 882806692772347936) (lf 918820094950866972) (lf 918820094950866972)))) (node (node (node (lf 13221601413) (lf 1116994971229945914) (lf 8781559999676346351658) (lf 13221601413)) (node (lf 12416589989) (lf 1116991671688151092) (lf 12416589989) (lf 12416589989)) (node (lf 43435608825923) (lf 1103478675795738646) (lf 43435608825923) (lf 43435608825923)) (node (lf 1957999) (lf 7969930265536739541004) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 136347495612427) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 8633977048683239768122) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921869) (lf 1103500669115629636) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 7969930269934786052116) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 8412616103305648078876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296204436) (lf 8412670170690432434248) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 117112149942421) (lf 6493992579054663139336) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260715) (lf 7969930271034297679894) (lf 3260715) (lf 3260715))) (node (node (lf 105563922071696) (lf 918828887755554860) (lf 105563922071696) (lf 105563922071696)) (node (lf 12819325111) (lf 1035953265466703958) (lf 12819325111) (lf 12819325111)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455)) (node (lf 900814492534374444) (lf 8781623044573571514400) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 4899086345) (lf 918844284206678088) (lf 7969930285327948841008) (lf 4899086345)) (node (lf 90068884532267569981440010) (lf 864791190053584950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 126457193447558) (lf 1103512761327796256) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943791) (lf 6272586620770541846548) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879587985) (lf 1080989262411497483) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 9150666026733141884986) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130305886822541) (lf 7305541231908302716936) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958079) (lf 7305631311597431685142) (lf 1958079) (lf 1958079))) (node (node (lf 48380659286024) (lf 9150539909450900865052) (lf 48380659286024) (lf 48380659286024)) (node (lf 7010591510958326464662) (lf 8486529204579442917448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 828755799051681800) (lf 5973401685) (lf 5973401685)) (node (lf 3342661) (lf 828752501724708890) (lf 3342661) (lf 3342661))) (node (node (lf 8338730055520019054755) (lf 1116987273641672748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624272032) (lf 9150621013826612281444) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805726941351) (lf 6051225687487578062860) (lf 135805726941351) (lf 135805726941351)) (node (lf 1053936880133685292) (lf 972878685588357156) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 1138823) (lf 1116991672695062580) (lf 936849888703545382) (lf 1138823)) (node (lf 15369412773) (lf 8633941016587685855284) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150531) (lf 1103496267042521096) (lf 55530505150531) (lf 55530505150531)) (node (lf 60480320979018) (lf 7969714092754625363980) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 81000834017446539126980612) (lf 112159246434380) (lf 7453376422963449479230) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 100061598629942) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 1103500667102363686) (lf 14564270279) (lf 14564270279)) (node (lf 974899) (lf 6493992585651732906004) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 6715425576528734748700) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 9150539929242110165056) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540220432) (lf 6051207670890045292552) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3326221) (lf 7453250300183650320406) (lf 3326221) (lf 3326221))) (node (node (lf 17594132414476) (lf 8486313016404165951532) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820293658) (lf 9150611993433217990732) (lf 34088820293658) (lf 34088820293658)) (node (lf 14564335777) (lf 7674701293364533772296) (lf 14564335777) (lf 14564335777)) (node (lf 9060401163) (lf 7453223284083444187168) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1409392645) (lf 1035927978913873974) (lf 909828291207708714) (lf 1409392645)) (node (lf 15503581351) (lf 954862082821095476) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 1103472078591655956) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071985919098699946) (lf 882806691430170636) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385055) (lf 1080980468130512980) (lf 8781623065464292442182) (lf 385055)) (node (lf 3288719403) (lf 9150620988537844842550) (lf 3288719403) (lf 3288719403)) (node (lf 50032947060803) (lf 134703329247300) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040053) (lf 909828289731313684) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283269) (lf 7822257242551085383708) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179428) (lf 9150639008433912496192) (lf 3557179428) (lf 3557179428)) (node (lf 14295916739) (lf 7969687068957837836296) (lf 14295916739) (lf 14295916739)) (node (lf 3277089) (lf 7305793441184017317910) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 864785692495446060) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 8634103163766457532500) (lf 35738356211743) (lf 35738356211743)) (node (lf 8634112179769926238370) (lf 8781623031379431981064) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1026906486276390940) (lf 1071957877122252832) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 7231862348606289805445) (lf 918839882200645643) (lf 891813893100847152) (lf 7231862348606289805445)) (node (lf 1515685) (lf 1080962874132348980) (lf 1515685) (lf 1515685)) (node (lf 56630687899719) (lf 1103512760656707606) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897103) (lf 6124994653782087483412) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473609) (lf 125353654517850) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 954865381355978810) (lf 16040452267) (lf 16040452267)) (node (lf 43985633099788) (lf 1103496271471706186) (lf 43985633099788) (lf 43985633099788)) (node (lf 16577781943) (lf 828747003898052630) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214780949) (lf 9150485866255372320796) (lf 2214780949) (lf 2214780949)) (node (lf 65425170161703) (lf 9150539933640156676168) (lf 65425170161703) (lf 65425170161703)) (node (lf 9002984002601856041108) (lf 7453223270889304653832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244337) (lf 6125039693076896153626) (lf 3244337) (lf 3244337))) (node (node (lf 6644080675) (lf 8412670155297269645356) (lf 6644080675) (lf 6644080675)) (node (lf 1581121) (lf 1117019159478976598) (lf 1581121) (lf 1581121)) (node (lf 531485236082262086) (lf 5682272791614206427148) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 954857688331354156) (lf 7010528450110397169700) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 13490069641) (lf 109960223178824) (lf 891820490707484740) (lf 13490069641)) (node (lf 102815948431523) (lf 7822320307239519846454) (lf 102815948431523) (lf 102815948431523)) (node (lf 40136939708425) (lf 134702523777060) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 7231817312605183361044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 1117019159478976519) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 900825484630753344) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062962225558880396) (lf 8781280757807751200776) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3195139) (lf 8781370837496880168982) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 1080949679992782876) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 8634112164368642523208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 7674611221371986198536) (lf 66526426865737) (lf 66526426865737)) (node (lf 3342663) (lf 7453232287984164061210) (lf 3342663) (lf 3342663))) (node (node (lf 55528894275619) (lf 9150620983040286703660) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 9150666050922397696102) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 828747003226963980) (lf 1892581) (lf 1892581)) (node (lf 819754097288069172) (lf 7969876235535350530084) (lf 819754097288069172) (lf 819754097288069172)))))))
set_option maxRecDepth 524288 in
private def p36922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c4c71582c301120e6c06f8037053609d43ac878f0e3a026c0cb902f9f4a166c0b4902e9f270d748e58ee488e310748c7841d010e06fc2389013201a38ac161839b053609d4391c7530f361d9c1e5447780e211da238c2cd00ce021c238870f8736078413b87550f2e1d248aa44719e3e35f40b2920e883b40948348f93208e367479d8e4b00ce0b0404381e101be06f40828037053609cc8bb87550ea61d642eb87970f361e3c380870f0e461d7438e801300f2031417a809f083a115c28a909b213e11c4852518f9efe3e2c7038f8700ce0b34042829b231d1ce639c8276a41f3eac0b4859b20a946e632382b68e7346e439c51cb837e021c03382cd06ba3c946978f1f1bda037c1cd81e1006e0a6c13b87550ea61d643cb879b0f1e1c3c391875d0e3a01e406282f505e6026c04f81c908f219f428a84d31df23d4407c85348edb1e3c3b64769859a019c0df91cb0ed24552906c2cd037e0e6c8aa920b87961da63a487970ed1482680e920786ba3cca39ac7990e69481604280d9053e010404d5203805e114a900c08f23f1467e8cf8276a1cb024487250ed80a243b28ffc58f0d4d08ce03382328e4f1c9c06251d38026474c04d51fd8a7a439a8fdc5390d4d47e607d80d0a3a7474c38c516ba2d6027a8fbc30101a10c0e18180d0a3eb09941fb51f38cfe14728f8c0ef036947be044872ea3db1de438551eb8326075a8eac06f093647528f4c5ab0c4145b68b680c4a3cb0b1c8aa47818f361e023bdc09105a60342266c09309991c8603180c50e421e64385807900064562188c31101a11c9606287210e4a1e643cb870b0ef6479423351e780de0b5406851e1837e021c8f051e5800a01e28f1c3e1128d4786082835d0e5d475e36986a689a3475c26851df806e027a8eed1990ea947662818063080647628edc06323b3120c23451d7804a03428eac5ed08e91cae39580c4a3a71e5c38051d1818a1c843cc870b00f1473e8cc8788a39b1c840625159a2b208ca8d9d1b30e99472e1cd83c4a39346643af51c787c20bda8b6d16d04691dae3c8876aa2c7004c06291630dfd47163c78758a387042c0adc06d02b546fe0df8087237d1dd63cb8774a383042c8d2477f8ede1dfa8dfc3c503061db43c7873aa2d745ac06251bd8e4603128b2c39b018a45940c151bba3321c62138c08904e146e63c88756a36f1e343b7871ea36b1d648d9c78f0e3946c604680ed055a4642383c7070f1925ce093812d12e546be29d85830a9546b639480c4a20b0c841a047518ea2441417951ab86420e8a8c7c1e1231e4552123c24706f146a60e983f8a29b03ac8a651a786420e7a48dc0e912354696036836b02b1468e1f690fca3430c8419f519f818a458c3a9519d8f321d428cdc7970e9146663cb870e8e5f0194062872f02ad465e2048500a32b1d4c8b782f4a327013488147178f361c5a8a8d15105e9464602a80b2a2ef022403381e122ee463e139918d8e8e462e3cd8752a2db45b43a4518983a60fea8c3c06722ed461621285c8a30706dc0cb9181818a02748b5c7210f321c524c4c0d9053e0bd248dc08d009602ca384c91b1256080c4c44707818a1c2439546fd8e8a1d3437e87070e161df48b5517f8e4a03128b5d16b00f145f63cb877aa2f701b41b5815ca2f31d343c7877ca2ef0784119517581a2009c0ad517381360bcc8b8c71722df1e6c3ae472f8e5e45b63cb87248ec71c1c3b1516b800a11a28a6c08d035645328b4c7910e7145868b08744a2cf1e643a247378f361cda3bcc7990ef1459639b91638f361c8a0c6c08f03191cc639887910e9545863cc870a8e5b1e6c39651578122455a8afc09309a14576383874ca2b7169c30f51598e9a03143838728a2af0b74148515583c208c28a9c2f322a303143ad87990e41453e12d83faa29b014c0594191811e06428a5c6c90dc919be33786f883e31b0c21d855a83df07bc0f886bca2930c4c1fd5147814e14028a2c6c90dc5450e0be819ca27b1b1489e51418a72152a89fc6cf08be15aa89ec32906a10e2e36c86bf07161bb289dc1e9006544e629e8592a26f05541b251358d7e0e5437651338a5a1a62898c6d50df144be0e985a0a25b0ebc1d88337051d44ae18c830501a144a634486f0a24f00b401785bea24b029c0e881b0a24707d416f828ea243073c05381b0a23f05542b6511d85ba0a3288dc2db051d4466327844309f11dc621880130ee21e6437d45738ae6445e29c8548a22b0064017844ca227393c14f906ea2230ebc1d9809103ce0b74147510f87a20eba886c40f0995442e049840f09a14426362838f069d441e3a291058f321d6a881c06b01e20202880c7910e61178e2f185eb0d7943fe195834e83d307a40f586bc88df01c423750fd81e2075a87dc1110a8543e6281851ea1ef03c403584ad010143d60858142a1e71afc36a86eca1e303dc18d50ef8a361de43cc8784a1d71b5436d86188997024c265449181261024875447180e212442038470a1db01ac07a84a9010143ae27284caa1d3127423750e789821642872c2df0521438e0f6828ca1c3130431150df8d5a437632986f0a1b713042cb50d98a62034286bc6cb0dcf15f437350d58236062a869c6cd0dcd434629f85410065433e34f833ea19b0bb434350cb864a0ee41ce50c983da0b6c12250c78a7a1642862c2ed0541) (ReplayFast.packedGroup 6 0x76c7f083fd0262470c7574131806e036404382c100ce11848de917f0e2e1cb439b9199013a060c0c2807902de4684098853b08461522230c5d7006e0364230870b0e1a1cd43968183030a4684098853b02de1a9c82a85dd209e127c23a44619f8201e21fec19303321cec75740c588c20364160804103b60a7c118874722ce1c5c3ad809b05e6064c1ef90fc8027411c1bb8f1f06b2036416081bf010e04140628d7d006e409403382310e9645748808711235a055c03c801308f2116c1fe8f7e818b0b0412e80c51fc11cee085921688af09d40f082c1083a0f1c1ac84571c0e0a6c139870f8eaa466c8f2445783c20b04387827704e60e6c14d8e4a883b09d41e383590e76107413a83c71b3a3e1c8238d7d037e115c7d58359208e0b0481f8fdb046240960ed825f1fc13f6e1f0874b0ed60f2222bd047037e021c65583591e763abc081845703b63f8412f903e9f83175c23c845d08ea413a22bccab1e763abc01c80df0582019c118874722ba1c448d680790dfe11e41fe84571eff11bc8274f3b80a606ac8b74d9d84ea10741e38f7f1fb636747e0816502d63cec8e18ec68ecf09dc8c587669fb70784160835923ca1d1c3a5918b0ed609dc1cd8f6d07c206ec1e44f7f83c20b041ac8f7f1b3a47943a3918b04e60a5c8a68ec702de40ba7bfc35903c20b048f28747231609dc139839b052e34ec8a68e8302de166c7cd474582061ce220ec275078e0d6420e873ba0d23e2c81b82c907360784391c2770e1f1d541bfd19b04610dde1bb86b506fd107620e918e88e345e4234441d84ea0b041e3835903c247943a3918b04ee09cc14c87450736464213ac3c706b23dfc812900d20260e6c16481bf083a38ac14d872304e910767bf9025037e4034164839b20260f1c1ac808d213e35b42388f1300da10747d283e1078a05ac3b38ea92316014c085827704ea076400681dd052e00cc8df8fdb03261c3c05d80ef21360d3480e441d9efe06fc1cd873b083a06ac754441d9efe0e6c0df841d0e7703ac16481d70e1e0f7c3ab876b078910767bf8103037e0b241cd81930306107439d4751857e1d4284dc01d213545ce0429172a2d702148b5515980ce45628b6c06722d945de06b91828dfb01a437e473985921ce23cdc06724191e6616191c68f2f0b348f047958a0a476a3c9c08523bd1e46163917680f3018c03c4183810e060a118c0670461027e042809e84e702241394185810e06120c3c087030d11ae034846a88d301a4234409b810a026a263c08b098d119e034846688db01a4236423780ce08da11ac0670469055e0328156898b022c262409d810a0272050c085014109de044827684eb022413a47018f2e1c023a1c7970e851e3e3cc91cc8df71e6437d476f8ede1e523c6c76f0f191dde3b787768ee71e3c3c9473f8f221cfa37fc79b0dfd1d063cd87728e0b1e6c3a040138e0a004a381c70300251c0638080128dff1bfc00946fb8df6004a90cc39b037e0b241e251e580ce479290bc34d00b20502891c0912245446e048911aa23b024488e40bb811a02ea05bc08d016d0d4e362835286ab1b141aa44cf8126133a122c06f04890a560488294851b0244146428f81220a3a148c0910521438e04890e285270244149455d8d861572040c06b010102d604680b48167023405940b9811a02e22eac6c10ba9158e36185628abf1b0c2af455b8d86156a2b0c6c30ac10d46362835086af1b141ab434f8d8a0d3a376c6bf0dd9435604790d48317023c0c5418f811e063a239c07108e511d60388474a1ff1b1487f5215881e11ba87bc05121ed432603790c88ea31d4413952138da21a9a908c64f0de1483e689819919f105660368159003203fc08a810b076a25ca8f5c5bb0065472e08590e885cf19dc1734c4b89ea1bc2508c6f10c9e0e3c114497381d602341cd8739032602d405986530de21b1436186ab189618f44b98a10a2df03ac04680b521ba02ca874c06d02b10f1e0ae83c68ebb09747f047598ca60ad23a6c2c30e991d4e1f081cc8e9b038c1f082f28e9309cc3a987590f361e3c3ae871d05e6026c1ef91ea82bb01b40ae4739811206fc1cd873903051ca68b78752878f0f1c394874584d241ea394c7491f16404c81b8f25010e06fc1cd82cd03c20d74391827688c33f8412e903e818b0364033806b03b60a7c02082310e9a1d143c787990e521c1438e87330eb60314009809f02ae0bd41fe84610a26413c87490528e93427c3a4918f84d240fa8aac65309f11d26161918f1dca0d740f0808900ce45543a487970eaa09cc14c91919ef209747c7518f83c20224161839b04ee1d543cb874900ce0b0c8aa82692411427e134901c878f0f1c6ce8f3b02ca05a48178fc0a13700c4017822922320522817c59b214d0f1e1e38d6d08e23c4a7c9c25f1fb51c3e044808d04ee09d40ee829723223f6a238c165205d10763b683ca878f1074166847106ba3b947928f1f010e06fc1cd81e104ee1d4c3ac879b0f1e1d9c39d870f1df20f841e3470f837e03ac38783df03ae021c0c981ab0306040c735470f859a0f1a238c2cd00ce11c469d8f871dca02240f0816522aa3db43a481610f2e3a0c3aa914d052e09ca238c2cd00ce021c387808d1e3e35f465581651f5603ac0b08eaf0356014c8a690dd0169107620e84711f26404c8068d6d1efe)) (q (ReplayFast.packedGroup 6 0x5a475790550b3e38c401b90531b721e3c385807908f21224241904b209e016c2038559089a3aa6228864f09f932de8bd8f1e878f0f1c806473d802609a439e8d89196e3ebc74bc16b02ca3adc8e08f24996f32dc8bd8f3b1e4a058475b4cab81d6075a631c6910de11cf613480130e7a32ac6be8c631d5e470478f8f3b02ca3eaa70dc321073936e628386f720ad318e8bd81611e3d1cf6134801318c63aa470d8c6301c60f1c009873d1b7247040b881651ea612c43758fc105323a5a7e0c1e1057e09cc3c88fe10eaa175c33e87430c32170412f8f070076082a7bfc40708dd3b56018844e9c3709a40098c631c363aa669d816b1d0647040b28ee49d470c941cf4e1b98c60f1c009873d036e038c0f080671b7247040b28f511c363a5e12f8f069c370afc0448299007609cc7f08755231646648de851500f136e60b5816522f639aa631c269002613746318d3b1eda3cec741917b02c23b92638c02d04511d1602580810966012c26e80e3036e070c1e381e100ce0afc0448745235a47141398297189706bc059474580960204035808d09ba004c70d816d211e424428284a121111cf626e83c7002631c462580cb01d203bc6da80e3036e078403382bf011236e48d6878f22ba471439e823104e609dc1ac829705320e646af83dd069a0f7c3a28193039936e62838ea89897004c1e384dd18e209a460e805301c606dc0f08067057e02247518db5189646b48e28e9698973a8c6da8c1d00a63b546af8c4b183a07843c88fe10bae19f432f8db905ca19ec8c786f10c8a02da76ac1e105321e447f0865f1d513a8e04681e100ce0afc0448e25235a47147bf82729d2f09cc625c297189602da712c5050a0e36b46dc80711c55386e76885071c563b52638c1e1057e31c413982991c36344c0af90fc9c370974751815f213531c60f082bf0eaa466c118835904d2344c0af815d1a5d1d46203847689bb0f1c0f0808900260edc71280df0ea2386c3a88e25078e004c63880cb01f2037c0f082bf09ba423c721829b006e09cc7f08755238a466438e80790a2e1e4a26ecfc101be078404483b72382137474b4fc183c20afc7e08e4305363f3c8ce82729f83078415f83ed1f823f3c6eb816122f637b27e7c70b0e2a037c14d80370f26026c7f080790332145c7684fc183c2459c8ce8f9f846209dc1ac839907b931c63a88e25078e004c63881e10e92390c8e08e979bda05a42cd8e5498e30f1c0f08e2500261d243a88c711c851d2606f82bf01120a6c01b874898e30fb40d981d68ea3389406f83c7002640947dc875101de3f3c7cf81e11fc219fc84f4751a04a004c1e38e25232a3a5c8e08ef902d23f448e08ef9037a037c03382bf01121d441ac91e522ba46b437b8fd30b32141c7e74751a3823be404680df18e2064c3a88f9f85323e7a3a8c105037a078403382bf01121e4413987511fc21d5c8c583df22d246f40c18fc10732033c1ee4c7180a631c405980b523221d628cac1611df245ec7dc4f9f84be3e7a8c8c34d0e8a463e15886f0a13f1bdc7e950259c4a037c1e381e10112004c075909f204a3afc0b791838b3642428bcc1e9045145be03c916123c9427e07583ed03ae06ac8bd909f02c205bc2cd8f52a203466403c509f9cd605a42cd8ed2a13745ec7835047880e11ca7edc6f11f4b1b1435f83969c4b0f1c0098fa51c4a036467c82691c8538960f08089076e389426e8cf89f4b3e940098fdb01ce411c60e8db51e76344c6c9859f1b6e058c87e504781d6012c04080e7208d3f6e00983b71fb6426c84f8d5ea1fb45ec697509f84be364a84dc3e50e453f6e1e3826101d6012c0408269094612bc7ed82991fe53f6e07581e100ce0afc04482730ea21d541ef81d703563afc7f990892102040c0228fdaa0d30ffc234504784d212cc847502f8c8e0ad270dce1b09bb0a6c26e4e25876e389412e8e430536078404484dc9c4b0edc0f083e501121c8c3a8829b1c4940968a681ab052e1d441ef81d69f4b3e946a74fe1857e46541394fdb87fe1c027e0c65f01a20b947e94fa584d23ee27c9c407092a11427bfc29904be357a789c6450de13aa637b8db89c570b940684d6d876e0f921e3c3c71f4a004c84f8d6d203a05ac75491c102ca3c4a6cec407089d326e07784f3016d1d7620384508e8b014c0a58141016602ec01680ef223208a239dc04103ba1cde04d91b504e51c8e044829903ba1d421e3c013078e40741db8e2b0e463e4a396d1dd00f11c8e06c829b038602240ee84dd87ca1d421e3c3c70026137480e440b881a102c35e451189ee02da26ecc9b06d63cec7898ea904d205846b643c7a13e35b464d83c71e763aa21e3c16102ba3c4a13ac31f067d004e1e3827500263e2c81b906903c20b2422bc39b083b0d6439143fd83321d12009c41d04ea004c22b9047207e38c47d583e11f0e065c0988fe107fa35f40b2816b1e3e3abc0858059069a06c40a043fd9c623eac1f08f87032e1d74098c2c1018b0364020829f22e5004e1e3827508ae3e1c20e8e310026411c1ac80c51afa40fc01b80d9037e021c160806702621d1c8ae87170e2246b403c84dd1fc20ff404e85110b3a414a26ec03701b24574388807922ce1d6c3a387050e2e0b040ed829f04161e4c17a8461884a061628b84dc826306fc1608359046208d400681e503c6) (q (ReplayFast.packedGroup 6 0xf728f5c6d9070e1bb2271c09909c547861db826d0759477e15791dd81da02da8edc3cd06620eb28e7c0b1036947361fd84dd0b41471e2d286a6a38b16942e251bf860e0fea8d1c39306a1467e10b834e829704340c74145829600640a2519d8876158a8cbc6410de146562078472a3230214044845584060a92225c44b003a11528c1c39306ad459607780b6a2431a8c2e150fd86560eca861c08501122382860c22506a9429e1958354a14b10fc2b1509f843e0d5a84dc52f0b41424e1948352a0d7110c2ea505785060eca829c5750a95413e2d78636a097074c1fb5037876e0eba812c31507f5404e3a08786a01b152c7fdc69d0dc516c609d8560862316cc2d8803285ff0bfc1884fe98ce203427edc1d101a13f4e09e835491c30bb415148cd919a23827e0c6bf0de1068609781a09f3f15d43714f9b843e0d3a466c0870116165c29e88cc9f330a0c31c4f8f8d961b8a7c5c28307593d4e0f3828e9ea3022c0448ed09e0f0c1c1fa4ee583860fe2769c53301a13b462d386249d8f14ec2cb477d80ce1df48be915d22fe00241194ebf811a03ac0684e6ba242034404681b09ca7101c249846e9c97015c05a43cb87360f2a71cc4cd232e457a71bc4691b7347b403c42d1858a0b4471b4d7d81f2034266fc5b50c6d0f1616183e1235a1db41e2476781b21364021916a8eab1d14839848b20d51d1623f848520dd1c3e02580b48a23023c06880210315127632984fe88af0464195818e87fb1af40f480330b6208a206ec10d034a063a050c6430141004e00980dd1f81056602b851081bb004c3a283fd1fb6037407080d51f1e12740ac84571afa390a22bc1590b3e115a2fac6a90de1115e75f816f212105660ac8e070bea3a0c0b78f9a82b30b1c0f081590bea1c3c6f691c12396115c725470f82d2167c72a45f5858e07848a68297055e09cc3878f9e82b317d42cf81591bae05bc72a4159858e45ec0ac8ec702de429a2fac59f0ead1276729908f19be12747a881611da236248a6449d9f320b1c8bd815921490ff61fe8fdb002612748e185f48e7700ec03c47398b7a47aa2facf8f02ca099479945ef8bde17d435e456b8a7a15aa24ec2651d7e05ac7dc43fd80263b942ce80130e8a3f6c1fe87390e7612740b491828e770ff407b83ef03ae06ac0c982d7058e470439d81bd1c720ff41f782c701ee075c0c981ab23821cec0b4859b0dee430428390c28e7303dc3b3875503ae064c83d81e10e7203fc082815b1e651d5607b82c703ae064c0d58fd3058e07841cd873904ee04143aa919b1f161cee6f6873b04ae3c1a3b3c2c703c20fc43b3907a9afb45340d58053055e0ab425289738d861bc23abc75702c205bc7a947579cd605a476943fd81ee09941fe83ef03ae06cc3ab82d7011a35f23abcfe91e650ff613281e120f60ff4132907b0eae078407b81d7032636e23abc1e1058e0e6c13b87570ed606fc1ef83c507620d649038ebf21d2040c00c89729fd3058475f4fd384ae3f4a7edc0131fb609946c94fe1832e1cea6afc2d706351d9e1cd87671abd3f6e13380129fa7392c39d8ffa8827104c20886bc9fa3022416491649f9f0224164839b233d3f06132903e9f5745841194f9b8b3e3e6a7cfc3f11fb53e3e1328fb8883b102c226415983c20e6c20e81589f1747941ac91ca8e1f0d643874f878a7616427bcd16104613db6194834e9e4b179c24a84729dcb09947c743fd87fa390a75bc6450c790ff61fe8ebe9d5f190474bc66b0c7538e616381e10112019c8bf91ad233647147cf4e2586b243a26dcc73902063afa6c4c2af0de135f603680d08d2b1a543784d5f87be0fc490c83592396482265bc64b0de11d261cd81bf03051d1680e826500251cde19883b289bb0b5c8fc44a58286052c087834e8027129483084a5002640fa1e3c40b08a102862d7863c802712947c783c703c20b04009829b04e6471438e80d90112019c25284dd036e065c6dc91ad0e6e02840218d93210243b484785131fc1004e25280131f1d1cf68e7851a8027129472184dd094a004c6c9816b02ca3afc24ed1c31e65004e04684dd036e038c1e382c1094a004c074804b01021d1439e806b0112019c799810b21d20d648f2915d235a034417290930a0e1434847849d21111cf60b384b521211296009873d094a40dc3a48faf196e3a5c6c44cb79c72404c1638f8b1f5e065c06b873b04ba3fa239dc29d0e751d261348d890e923adc8e08f2502d2166c83a474982c245ec7924737806e035439b44a58e7a004c1e382c10e9212947c38e0703c232dc74191c11dca09a40b28d3a996f038c0cd803f196d12962528d5f02d6059475791c11e3d357e16081e11abe00dc6dc4d5f82d6375c8e081651bd9129625282691af933e626d809c894b3db47bc8f6d006a07840db808701c6070c160806702be059c1348cf91a2636dc14d81970e76010c1398d5f1b4a462c8e2834d0ab246f438e81470142009c01784d3089a129407e8e251b693de61348cf91a5e00fc8e08d129edb07841608db904d233e26dcc0e3032e32de14d87368e930f1c160873d002632dc7c38e071eda078414d80d904e61d548e291990e3a36e469d803700f21e4c7f085170e9203e47cc4db984ba468c7bc81930e7532de1e382c100ce1cf400984dd1c623eac06c82691afa32dc04381bd02c2) (ReplayFast.packedGroup 6 0x496c0468027002e050c46288b71142026409481551b813ad61db86d507ee166c3764ead864a0e72752c12924d9095e3d387a904ae020c3fe87c91d4a23b43fe87a70f920c940be8ead24c62422756ce770126023404880a10c8a13f431e85230b6a1862752c08d011e22c404c88ed02fa37fa74bc6d11cf316ac353466f8db619ba41cc6c7106f0edc37c482f853e38ba415c4d721051f4628b86808f53095c423808310721e9c3d4817d0d7e20ac3e842578106095c3d38e230f5239e441788371cf71b2c7cf4e798d8620e40be882b811a02440478f831bfe09bc04c88431e2620aa733c5230b41396e04980910142023401580170c8a399a400c6411d2d1fae21585c28f9b192437847ab838606c23d2ce8f1cf6065c6e742578fa2020c92d87eb011e1e9c3d2817d1cf23b7a041d25b072a020c12b87ab10021f343e84d23825a0d023e6c7a70fd60e3c3e6808f0f4a348c093817d1cb639e60aa87e49cef192c7b04e6789fe13f4291845090030c1c046809110020aca730c5870ab520060fc838f0dca1b348d088009c5b2094711c6cd0dc9384618f88a89bfb0c7c1a04d23804e005c1c781409007023404781b284af095c3d5c825071e200c18f87a70f5622a6093834084af1e9c12b483d8a16199c3b991ac8f4f074c1e04257871e0a5c1ca808324b6024c0468027002e0244014808f0282095c1f883ed0f4e348c137883d1c2239e46fe92731cee1b0c1248229142238040508099115138460138017028202340be839b1cc2374414d8eb4907b09bc14b8093011a005c04880291002210c09380a11cf208a441e839b0406388a691c3ed07e2009c00b8141052e023404880291a4620040938c431b963aac04c829f1056284474e4d23804e005c0a0808d0122023c691817d1c5a39846e5829f1c21398609388169c23399c7568e9d06ba09247524d239bf63b747c08f8506ba0a7c7bd82491ee51e9e3d483250f4e0e8c14b8093002e0244014826f1bfa1f0c73b80a104511e9e04980910f7615f40aa8d2304de0e6c3e180a10f4d348e048859b1e411e9e3d38297011a005c048802904521efc1018e231fbd095e1c7925b0126024412b87a90f4e348c13787c301421efc6fac2032341348e0138017028202446918df51cc1348e0638017012249cc6918eed1beb05543dd4d2382be05ac0b68d231e42161c0404257804e005c1c7814124b602340478e111ec639e412b8ddf02be37d27b1c38f02fa205c0be8027002e0504708826f052e024c04680910052495405081270452237c10184bf9d0e065c6e344bb897612fc8b1425785360a740cd8f6304ae3d7273cc08d011e370c14d829d1cf2095c7394e019bbe37e41ae8e009c5b02340488e2d03323aaa6fec08d011e0a7414c8dfc9c47388c14d8fe69ec3024c046852909f93a2e1378e1181223d84708819703323a2a708cf61011a02446e581951c21495692a87c2a4df130430f4e67a4de49c41f68e66a4e749cc0948127101949ce3d3812d0f7149c672d8dc1032e3972937ce610736396a89bc6d3226d49b629c8f758aee152a041c85901063dd43e4817d11d949ae36981550aee15b27bac847064a0234047838f104206cc741c11f06811e862d3826f098218921e1c12d0a950f06046808f0361020e046808f01061f241c788210f420f0c3fe83c101260234048808f1cee080c47e80a1121209bc6fd829f1f0139de0468091011e37dc7b9829b1ee91e861c78821097b07e48d043c3811a024404782b307830fc40d8408381060f040c9808d004e005c048808f071e050441081271b8639cc14e8e768783064c0468027002e02440478257071e050441081271b8639e414d8e768107211c192839f07820f0c04140978a7a436a041c7fd011a024493587fd03261e841ef8093011a020c01380170122023c12b8217056e050441086470ca6049c48488b11b863a0c73c8097097a454a935c307056549a62f086bca4cf143c34052658c9a0ada931c26f07453d860468091011e37ec7b0819b1ced3a46048808d1d214976192925ca4ab05f44724e978126024474b4e91860e0ada73ec5a70b89385673e92551d22066470a4e7d9cfa3d9a930c08d011e3d946ff819b1cf5497e36286f0a4bb05f41cf525b804e43a2704c19b032a382292cc53b0a95495e33586989cfb39f40cd8e00a4ab06540cb8dd0a4a7066470f525180ae02da927c26f073907ce0f981f50d79493635e81f50765492e28584030bb611b2924c0d901c633b2923c1db041113ae27586f0a48b03dc06852439d82122475d52418c8218da91fc1e7051948f60278080a47710a42e452398a76164a91bc5a70b8d474e91380d1011e0eca43bd1d310ee10a445151d38856108c4434d7393ee2fcc67fc2ed07c50406032808b0c3a33fc6d98d731a32036401f829b0806078408091d2a46b376c0b48dc0a46718fc32284caa46303e40758dd8a45f00dc26b809c84e30a6c138522d891a12247a251b580b2051a138c09b236a09c2915c61d098d48a60de8105030546ee8dd809aa44f024416e80d0a44b442c88686450c71488e08c8190a4431bfc386521f80ba00ca90ec5b724371b7c35e4729857e0bcc3948270a433175432786510175485e15f81dd053209ca906c4d7053e027c8b882f4a41319fc17b5207822643a28f6c3a905ba)))) (q (q (ReplayFast.packedGroup 6 0x215e37584790b191e7e43b889d084a22e21b0c56900e201ac6d783610ad201ac0388d910dd6166c6a6800f00da34b42b884790b1a1e7c7c7881f02aa211436e9293220a215a427c6dd25251e7e035807100da34b46c8813d1f1e1f1c0aa81c9108a0e0c43943618ad201ac0388d910dd623542b4806b00e201bc6b5806d1a5a15c41b0806b00e2166c6a680e500da34b40dc884f1b3601ac038806d1a5a008496886f70dea1e7c4198db32526141c0c8872f020a34e2427c06b00e2166c6a680e500de35ac0368d2d019e008401183b71066498436e9293109e064469c87970736140c6bd8dad0c660a522b4cd0d0ad11a46064869109ce14d2686c47f09121664038806d1e96166c0b28fca8ad315a40074d079f8a120c7e341098ab21144226864f021115a623c8025002a15a42ac8451089a177636092108ad301c4036856909063cfc2cd92d68ad316647a1859b02ca3f1a2b3c69f06810796038806f205a4abc815400f801e01c40358d1103ca3b34246806b00e234440368e691d9e166c0b28e9483cb01ac038800f1a2201b4734859902d23b3a007c00f090a120c03681e51dae166c94b8e9883cb01b42cc859d1cde059474d41e389e21bc2007c06b00de341c0368d011a164b7c68281b902ce345c2cc8d151a1e141407286eb001e117c2b3856903c617740f280850116339c93b8d128bbb01ac0378d070582099468441e380d601bc0f18d0683cb06e48ac41e383ca078c353400f80d601bc683806d1a0201843cf88d525c23434166835d22fe1cbc8be800f08da17743714d0d80d6343468c52e18bb60b3c8bf917d08da003c397836186c21b8a96fc59b0b3a345c2408d149a1b1bdc686528b853e45aa084c021002a497c0a34107858201848de928b0dfe17742ec810702121a9a8bbc08722ed4b7637487fa9f6f3cbc0b28fb6a5b711fc8414e059c0a3dac0cc8e189c0b066c0ca8e04a5b3183422752d782ca3f1296ac5cf0de14b4e038806d1dee058474a52d180de01c40358d6b059e0b346d986f71b354b3e32980b10a014b3630c826504be175c6c28d5b2597076c94552c1804a4b02964c53b0a914b1e13286989a071fec40f820311f533ae6758d0519ce065c6814ceb99d633b40cc8d3699d7066c0ca8ceaa58b080c2e452c3804a005432585cf089d4b063258641099d4afe95b8d909c6f00440018e36a57b0c7c74b4ec9861e0fea2a6c5390a99343e0388d0f090612247644d0f80e201ac688847b1a1d4a7e036806b253d4aee2ed8d34a57305440a79162a56f120c244907ea56b009400a85cf08a14ace32886f0a5631b641c39290a55f01c4037806b090212346b552ad80e201ac6df85db1b614aae8e482f4a55334940b18d08a54f01bc036806b1ae23c5c0b28fa69cbf01bc036806b254e34840b78e5ea54f01bc035816902c6341a952c6450cf54a8e6cb81671a4d4a7e94e929f1a1601b403592a182be349a94fc06d253a01ac6a3529da53a05940b58e64a53b3a3c0b08ef0a53708dc3988156a53334c40af8d14a52f05940b58e6ca52b0f441fc529380de01b41eb833107014a46037806d06520df27ddc06d00d63cd46ca81651f754a3e36791c6a51b01bc03683d306ed4a2e16091588dfb1bf411952898d6e1aec0fb5287852a4a1619883aea5070ffc23e8466a503076c93fc2cf046549f623480c30465440628d91010f1149ee02580e90101131628184d5098a10c43ba8782a4f316d431f527789da49d620484caa4c31b7437c4be1852e0a6c1478d7e84e30afc1384791837a04140ab476f882e1af2332c2c7046d0bbe2ed808b0c3a07848ac82330f221d3c177876f0cc92bae0d881b5021a0642469c62f082e133a121c6cb17a61b243658bdd0d9a2a9c34f869d04860edc1ed83d715d61bdc46985b5073a164413684b90c7d234e46988d101a22bac5f090e7172e49841cf42438d961a74363869f0d9a1b245ee88d311a22a9c37c86790ce6034493a8aeb06622f8446988d1075a0ebc0bc824321b62e5a121c0d10a56090c14780a90ca649aa121c02d0486290a93acbe121ce2e5c93a865313de498493152758a562f84930926313de49c6054926b9c7213f2930c17902fa44944bf525b82fa498a92ac38907ed290e0ad8380925324a4093812d12dd24a649481291485480e01280150b42426c294844ea2eb01b48ba512182fa164a7f3c09903453f7e34491309f5715742b18f9f8a7e113a7c2c6d9071a1bb27c1c4290a9a1a842e34f8188523dee2d385c29ee71a742a54f63884a170a7b0c5c51ddb1a6c3724eb5836206bc02980b69d5b16942e14ea9a2420d02716c32f026e0d52472c6590b56187a450c65301620ada428c0192405213602b80ba904b0ba434147bf8f7e095a3e1c08d0122194411282b88f7f023404883070f77085c15947a9842e0d5a12bc2570f5238b442c47b59f5601e23d4c257104a21443d485890f7221323d4c08321e5095e04187a904ae1ed43f290f30b121f7c3dcc53924d51ed604187a724b622843dd87b50f8609bc04881551e391ed63dd80930056005c04880a10daa1efc37685890b161ee43da845102aa10a479748a181061e9c450817d21e6009c00b85890286166c93048c584de055476e48b78126023401580171d5213ea450c0830f4e3ad4756826f11ca1b5437685891cb6) (ReplayFast.packedGroup 6 0x540eb819303ca099495a92c30b9e36342ae844f0582039c86f84d309ee15a467e8153010a00fc8c0524780d630840845211801e01ac908924702c2058c6cb5247a4220404036806b1a4e121479b5211801e047c2cd929ea40700543f9d2d5089d04063f9800f02020584038806d02de3d323a1c29f03b60b040628fc707be1c643a1919b248e08c419e8359072d461e27b86f09f8f0a7c04d47f38b361fca7d5c5710dd136b612f83549a730bb41f447f3801e1fcc08f92d302011fce007816b0201035e0cd80d6820f02240f086fe81af035c04e4101801e01ac0388d9108f23f1c6d791871b62121c6d1806f00e201ac6b5806d1a5a306c08f80cf0192005401186f104ca4ad42e78d870aba3eac16090df0c8a13ac27b8107051e36b467b81c1037a35ec6cd8d3905361bdc28887f303260402083c06b00e236bc60d811f019e018400a80230de2099495a85cf1b0e15747d580e721be134c32284eb09ee0a3c6d68cf71af6140c01f8106a30f01ac038800f00da34b40af859b1a993f1e007806b00e201b4696859d02be35327e2c6b70ac13b36038806b1cd3352c6a8847b1a9936d61328d449b4b01b40358d2b1acb11ec698479f88f21e7a04fc29f013d34f61ac916c9a33145c68a47078e0e147a689c1db04612f8613790ca91730bbc37847b79a163af42418ec08e8b1d146c8848b20fd1d16242847d1b1d07960358c210de1078e2418ed6801f003c3db81e3090612140f2874504ca42523a2c47908fe12143a2810904ca42120f2c7b703c6003c0f247e183c24562348c2030689079623c847f090a1d1434881e48e8b0bbc66b4691890a11fc23c80cf019201bc036806100461bc467d8f4520521d142ce8c630d22037c1608fc90a6a42c40dc84d30ca6191427a8509051e393c45c904c83cb121423f848308f201bc0368061004a00548188ce3216642547ab90770de2097c06f85cf200e113c01d84d30ca613dc72b829f0fc2236a0f1c00f0f6e01c403681e303ca12340b48f4a83cb0794038847900da01840128015211a3d3485d8cdd09120384856825f200600ec37885cf04ca113c83984d309d6194c27b82c1216e39442818be09a1f0b1c8c341e38f6e003c036807103c63d342ce81651f9933ee06484f1258614d20f1c7b70916003c2ce81e319f601c46698c6299f7183490141e38f6e122c2ce807103c63f14038806d02ca3cfa45cc037020d078e064847903c614d244fc90b05da21ca3dbc00f08f201c403587b7113e22e46d881e51b5e121c6d1806b00e2097c6ae806d1a5a306c6d78061004a005437885cf04ca113c6c384d309d613dc32980e7058236b467b850300822f8614f88d18fc245aa45cc89f00d611e4037806d00c2009400a88b9184234cc6b88dbb08f636a412f8d6303b61bc42e78265089e363426984f70ca6039c1608cfd00820a7c46887e182a61f8245cc89f00d611e4036848108fa34c46d3856500d6307c0678025002a008c37885cf04ca113c6c584f70ca619143f08be119f5227e038806b1b22365c2408d948f6f003c036806b0b3a1edc6938d9702ce351a3dbc00f0f6e032423c85351172227c6314d0d88fa361a45cc0c908f214d4012801525b1227632686f08f6f003c2ce847900da01ac3db825f113e22e46998d531ac636a40dc804904ca3634071889d0de1236e16081db053e23468b5809f08ba1c648cd8232913b01bc0358d71058201c46d884d3019e018401186910ca6191427a8db7051e33f4284889c9173003c3db889f04be1674038806d00d622e469681671a9922e62ce847900da01ac23e8d2b1a9606e41328d8501c61bc4035806f1ad20b046ad84d3019e018401186910ca6191427a8da5051e33d42848693008245aa44fc07100d6308460d847d18312276349916a90c701bc03582c1057e359242bc0cf00d6008c14b828d0d2633bc14c8cf08f6f11e40f1c2ef03c51a4e14d829f1aa915a6468886305da1f821b0c6730df10bbe01280150d861b0422841098192318c37884f10a69003e2cc800e820f0a6c8b5400f801e15a41b084790b36041c23d806b004a005434982ef0212363a349c06f00d6009400a81091ad10bbe349842700021414064806d00d600543db8d2b1a961bac0dc80e510ae35e417792cd0c9e19442e880b71ab6010467a42ef858e01ac177469380da01ac21387b71a56352c0dc80e50dd61414035806110ae35e404482c70f1e1c5444e889f259a0bbe34492c10d2636ac6d282ef1b09227e064806b004a005432786510ba202dc2678d5b19ea369414e84d7013d227632086432599215e067806b0046215c14786410c8618b4966808b1b49215e328864d05564b340428cf48f6f156495a42b18042005436282b0884f497c010801512e6051a158c6c3028d041e2b4806b183e1bc41b0856900d6003c6ca88570ab2369c1ff806d1a62166c6a881b900de35bc06780230562194c322828f04ca097c6bf8d8b1ac202240f0829901c60124083845b0fc10ac62b4806b001e365442b85591b4e1bac2cd8d510ae200942658db50f6e22740358025099636d4045806d1a6206e40378d6f0192018400a8425084e136467d81a923be02dc69e8d8b0562194408282c101c6358446d81db097522764578f8f113d1ede06780c900d6005428880b51a7a33ec0cb84d90f6d)) (q (ReplayFast.packedGroup 6 0x3bc05a53098b4e1faa983c8e30a9d4c1629c930388561522980c57b17094bfe2fd8618a5fb1b5c2fd52fb888a16c297cc38906ed4bde086814091b7036446d52f5801e434c41452f3801e225a42dc00f10b52236007888ca5e305e48d552ef805a0642976c31f0685149e29380d0a5d7143c34352e9804a457a8d7c12d235d4b9e18582baa5cb00bc00e8146a5c7105c8af52e181f206c296fc53917a54b7629e8baca5b315c42a552d78db617ea908c65724214b562ba857f16cd4a9618e92a4a5a7044c0c552d18d821bc2966c5670dc94abe2d28152a54b05e41d752938a76153a924c5a524130c7c90951918ae20e2a8b9d0fb0d79448e3578c62a0a714e482945df88be177a880c4290ae5438e2fd860308dd430e18382baa09f126c237443d887a14027e8c12f1bf93f3e097854a9f8f07e41a24f51825e0d12402c00f1009381e21492369a63003c3d84cf9801e21ea0f6c1ed05b60a520a4c10d02912416097855091ef185471b48f38a96238e352834091bb10a440248d181c24402467c1bf1fa122f60df8fce916b03648b942ef81c60bba262c401098909c606c82709157109475643cb81ce4822164c2c90795229e35c83ae914b02347e3486f8c8e234204fc041013d041e033810690bf036c67c485385ae49123ccc0e30f310aa607682a881af00fc06b48158226056a3fcc0df24911fd61c7909e8f2703543c947db86560eb23e0c643209d0e8e3189122854b0b6c871419f874619040cf864311ee205432387f904060a92324c05504510a960428089054a1fe222ac5db0df90e8e0cf8815010a02241d189050f82192422a88f2874720540cf87db07451fa616f80d08fb7022c0448601119a1f4e2d5862487470e8c3e984d30caa022c04486250b564a4a3e9c6510c9a3d4447b47c1920a19343fa419f902a1fa43ed808701161f4c1d1808509be143c42f85a10386074c0cf87c08fd3021c04585950c8620541d1808b010a13843f488531169212e1018f608fd3022c04283a309be143c270841b0c8e021c044884b0b42158c2ad914d1a62381c3168dfa8fa71f6c043808b0fa6191c2ca88e28fa71f4c043808b218616543f4486b840617123e9c7db10de191c321808501121f4c22a886a90bf1f6c425885f1179214e215885291331ad41d64881860e0fe242fd2b5119d214e95a88c6909715c41d1808b010a161c2c4927f11323e3c44047ef823e0d123edc3a30fb6022c0448f510c4a1a843f790e711b91fbe32890e70fd11f6e04580890c46022c0428089054619fc26f43a38116021404483a30c861944324864f114e22ac3ed862311ca189432b88cd0d461b6c37c82a3076e0bb442f924f10950e8e8c8808501122294329864b0c8a1fbc47b88f305460bb443580870116022431188e50c4a195c46686a30db61be41d183d110a546468c892af0c8e194c95252af8fb6191495752c186620de295ac12d24d94abe7a887f4a54b3d44453484b87a2212a949c5ff119949fe28b84de902b2054043808b0b2e14f4408525387a21be2923c3d324c148461db9260a40748cc31c51b386560eba235c3ff08d5469607780b8a3030a643a64e3785be18cc33d46fd9c6e1bf2332c1e10cc9446e21592368ad315a49298f70a1df2f242158ba0a027046c0c84fc780d603a47154f0983b60b34118470f81d21c3a766c04d21e9382e35e840b1b6b16e40194da58bce11ca6a7c1ed223534c60d290d499f7044c8d24ce98c8a16ec264863691a30a0c15a42a9855222e602b80b290c7121c26d80db0a0a0ffc43190ef2505218e24384db0086036c2bb84312026146a3f9c051095e0202349c01d08dd054e18f86a68213176c93f4101819e192c952400f801e054c08084790212121403684831eae11fc7a28cfb18ba1bc2084c06d00d611e46038d33090211f469881091a550dfe60386f085df066c7e3400f8b3215c4036806b02a648440808479004a00541bf800f0dd6099469282ef0b9e113c27b865304be33a468f829f25b90bbe0a98479020222e41bf400f88f204040a9837f2422003c01c84830dd601b40378f1505de009400a825f1e12076c1328f2701be0b0437892c30b9e113c30c84d309ee175c6f782332366027a1bfc06d1b4a11fc2418f4282a70404038815306fe1fcc23f88630d26166c68348638b32054a3f9c37f02a6003c0af85990b363b321bfc37f0d27057c007437f801e0dfc349859b02a51a4e23c82ef00d605840848d5086ff003c0af837f0202054c2cd847905de009400a87f300d6120c67684f708f222e21bfc1010a0a120c2878153001e4844067806b0046025401f80db1c16166c6a784d706fe13f43298645051e09946a2825f0d250dfe035806f1a8611e40308025002a113c2e98d4106fe36d2349c06b00c2218c34988d09c1711e417784eb004a0bbc901437f83b60b0404f88db0e3205441bf4a1186b247b242bc5430d79054e007816102a515a60cd81951c15054e007816300d60404007815f1aa6054c6d4847b0b3a36ea0f2c6b30d760e020a9c479001e047c908806b02be354c610806f1ae201b40128021002a008c0a983f107da074c6c68da10de20d7495a85cf0aba113c0c586b30d76437c27b910f0702284442b87ce82a711e4080806b001e047c908815f1aa6491c6dd850500de35c40648061004a) (q (ReplayFast.packedGroup 6 0x1bd41d741eb8d8a32dc9de93d1280651bc4738867076e07ac43987fb113e0f8a0f5c6c527a24ef4a01946f10ce0f64a2586bd02f232dc8d193bf03d60d5408f92e328da50c420d8d7313ce15344f85431a4722f328d1c40b082e51b26b9c6bd03e616e41d683b719fe2cfc9aa8b3a91cf1b1435e8cb72832468c0118025051e16fc1d683b70c06003c9f987d719fe216a3f3d3bd27a21f9c5308a4d14821afca1486d50a72297ca3788e71336286c17693f70a920fa42878429038616842c58a288fcf134c9de93d10d8a51343f3946f11cf0f44433d3a70df11f9e26986c5289a32dc6b98023019e1f9c43388e7051e50c2a26c6d50db62fc4a2689f717de4d5632c944e9ae74f449de86c5196e35cca3791a317e22eec5ea85390a96047c9aa8354a3471b1435e93d1283251c48d15473a2be51b2a38d46b0d8a04e40d285a10b164b8c1e3946ca8df1acc2a1802508161054a3693ad87b24eb41d6546da8d613ec05380d0a8d714ac0684d738d8a0ebca0183b70daa35cc59854238d76508a8f0d4230ac12a669af8aba948f47841f149e3948e2a6498a89e2a8d3080c91b4db5862603422dbc5b71b694db69b68032a8cf10d42b05463823e518aa32c3892651518e20d8562a5830f5c36e92c0a8c304f49fd545f841e0874019545da22206941a845258c961494a2dc4f928b312e42c854578c961402a2ac38f06a1514e36586cd1541081676885a70c42142c7c082ed218a23847bd8687040a036c42f842b236e146a9b9d37314d1514651e93151521513e73e868305325072a26cbf3196e2e6aa25c139043a0d52a24c26d0cae18829f2c17927c9511e9828b9aa88b0c6c07680f70361510e2158429169d51062118f44a6d309b4150532f825a4cba960c33126d24b029dec02d277950fe29c8577260550f61c986ec89a3024c268543b863e475a8fdc31f0da647eaa1cd20721d200b419c936698e301646385437897213ea952c3b7254950d6125837ca86705e42c95431875a50be1db8cfea85b07e41a7542b8b4e1a9aa14c64b1f81509e32c941ca49b49349b354258d7640daa11d2fb086a4eeaa10c203283f0cfc35185c4a6ff0bb467f83b726fe44c2a00c337074a5002a0ec5a70c41506e0188542a8330f6489882df0fb5505e5138203138d505654489cf262a28baa09c42925914fb60968dfca67b1304768933d27d95046205844ea81f1afca06c6132817195437854098b4e501e18f94058a7a475aa01d367076600b4018854303e5500689882df051d4b6608f92d8a7ff014c0a353fd8a722c829fdcdad06a14fde17693f6a7f31b6c37c53f78d0a0f8c32b83b722614fd61db826d0fb54fce0078890a7e34f749f7c05703654fb62608594a7d7353c1b483aca7d3130447253e78cb24df29cac3d727294ebe1e893aea7cb047c0d74573884615ca9f1c51721994e2e0bc938aa01b160c80653318b561f4c353826d2661060e08181829ff73fec2a453e19c4629fa0c1c1830e0745a438153dfa6ce006c9eec1af036603ac05b53db803600c4226521b8d8216b490d53d98d9a1b2454b53d7a0c2390c81f804104e1007e1d783b1003e0cdc9e2401f811e007c9e153d5a7760eb29e9c02303ee0a1406853c5a78a4efa9e8c08f00524d9a9e7cf371b2e05947de53cd8b6608442ea53cb8b564f2632c8620a78f1b343658a08a78b033c14753c3875e0ec404893baa783023c04883b0a77f4eec01993bd83124d9a9d4d3870312056c9d453bb866e0ce401953b98b6607da9dbc6cd0d9629d29d7c3b1075e024435a93aea76b2cfc59890e716254ece1e883f6a763457c27f53af87a244b41d893ad85be1be29d5c41900654ea619883d70dba4da41c053a7875a0e8c35e47cd8d821f329d2c25b0ba94e8e0e783f8a74315c42b153978a6e1a949cb539f8cb21a029cec17921b54e6e2b0828521a14cee99d833ea733047c7e353979d0615829cac6d906624e4e1d683af1a9e06245215391812a0a8a9c7c3b703860f9a9c6c09503654e2e0e181aea71305e49c3c33107ae0eba9c2c26d27070cc41eb83aca703151c374537f8cae1a0a942c3b725091a161768684a6fb0bb4341537b84064712705c6db1c152fa614f834493eb27d45f49315155d4de60d2818aa6ef1b4c957537597f228049b9d31515814dc698a8ab2a6df06a41d8535784064d5a9b6c6df26d716e435e53699a9e0eb29b3c3b3075e0b74147536582aa080c78253638c9625ca9abc34326ae171a9b0c05b089d4d7e08f8dfc8acf159c371535d8dbe09041c0535b88be05547985359a1ae293a9abc41b023e15829aac1f91cf94d4e3268972a6a34c341f1534f823e06729a6c05d00b215829a5c53d13b54d2619883b4a6470ba499153478a7a2ec29a2c53b268714e45ea534188564b225a6c42b08522d3299fc05d08a14cf60bc826d07654c461209310a6770c741d6500d825a403299cc031051d4cde215854ea66b49645f5533381d602ca998c31d07654cbe2c08f82a65b1854517532b87d20a9c0cd8344a6530c541fa5327812a068a992c12f25994c8e0e183e8a6430b7c1d64303862e0c0a98fca9d262a279a98ec203067d4c6e36386e49357080c4d5531980aa02ea98bc2031cf94c5610182748edf10543b7531386620f341d753118dbe4b02987c05501694c3617482b4a617) (ReplayFast.packedGroup 6 0x156420c93ba87fb04c41d383fd0b3606ba1fec13123c21aec35c81eb0d8632dc2c4858725e604ec2ac859b099a0f049dd841905a3180423a413183d61b0c8f08cb728e216249d483970b0e4bcc37883fd075a04c42cd81b50aa60b442b0455380ae494422780cb26710b4635986890df104c63618cb727a213342c3866f08ea16641d68d4f075e19f49d494390b12064c09d85550ab206940d488670d621bcc20c93bf03ce4f4c06983170aa61c1c09882d1107a1364415483d93b2080c51e42d1811637a47148e411c7a0b4403281c10bb620f2098d0671f7e408c724813120f91c1e0458f051fb23f947108fed1fea3fbc03281c10582136428187068aa73fcc721906120f640747dc813187c204c21fec1eb0d86478465b858728e216249d492f328720f649b783fd0b3606bc0da83a90dea1bdc93d91d3014603b42a994110ac1154e2668589072e161c29f855308de35dc0fc8e7d26e935de9b28e2f1b263fe430e850b207640f48208d77009211fc26a88d09ff33ce47df81651b31364e8448d9320c2420481f847f0532274a717cfdd1ff218747f943fd8b0e16249d492f307b24dbc9de93d10d8632dc33e83972872064c1cc813b0aaa15642cd86f50dee13348e983fd249a034c9b283a903520c5c07e825527364f5c822861d207638bc820903500920b149065045a0ce425c84390451c920afc024920ca7af40740ed93d6a7373f647f28e211fba3fbc0f0804304e14dbe29991d2a3c351c40f5858927520e5c2c392f328721b0c378865527361aec35a833725f608a48f0855928da1be42cc865726ca456ca0e84b904da4dbc27d5365940229a4560936517c551b61ec83a7224a166c1e080d0a3c31aec40191e0a73707ac36186f10caa16242c392f327a251b41d6859b28e606d405680a709ee4e6c06854738d86161c2aa90eb10cd51b636186f10caa51b42cd9472a8db1b0c378865507b2161c2aa855921d651b2a39c3d9036a029c8e95375a6ea29a2a36d3d10d7a4b8ca365471a89a07aaa30c4c117315136195946093cb074ca2686af0d6a279437852df8a764b7aa28c023051d49561e69254a89b1e9c0e983d1075a0fe4182828f004644aaa23c38f20494ff60aa8f36a7271b741eb939283d71ba40f54a47a8be0d3a102c20505da291a9a0c53b27f94c7e215934093cb0f441fc868d0df107ae0f589e5263d468e4f391a31495505644f8592a63f0cc4195831d281e348c98f540f94c229a452b8a0d113e4e262d391d693cb2794a0749f5802e051c40149e593ca0cc4195861713c64e24a0a89f4a7130cc41959388a82b14eca0a523b840648ea9c4ca530a7250524f2d38913c950161018342a7130cc4195831d0c2e4e24a0294470a76169c9648429138e50ec4d254479f022652a02d3170a76169ca098a2723ae28129c4d389262e281e7c08a2893cb1abc65b833106560c742d38a0713ca276c4d486d30c2e18144e289e10bbf19642ef4a078b4e21aea23886b147e5014503544ba62a29faa23c5a710d62902a18d1b70a3d3e0e0968f82a853280c1018a6aa227444c7ff54158a9210a4a0a4e0793ee29845ba82031c0d4fce5f1930517454e560aa9394a73b0e441fb539587263cba9c7d3ed144d4e267c089c8a697162c73353478c0a2ed296ecb1f13ce4ef49e892dd14961b14a378cb710ce50bc5e64d738d7e1b5443383d91ae61af29a0c42916a114962158524a67b1bac797533187b219c437c52dd93ce4ea48d1d31515393b1e8e28b3a9ae71afc9e891a3268e185c2df801b08a251ca50fc023004a16fc30193f2943b008c01285bf0c06216a4d6c6bf0daa219a0f5c1eb135a1aa436a86f10caa287444f86d50db61b1c6b98a1f26824b24214861516a1287e5c98bc90982436c0bc9330943b1b54354944d17764c145ea49ad83d626b450f8a1d13ce4d044ec4a1d935a07ac50f889f1ae6169c50e833d1d8e4d04a2891fba8664e1a763c89f17622e4ca1d90db27122a726b9cbcb26062e8a50ec9ad03d6287c44f8d73268228f43628a1c9ae7227c5258b930d8a4e74a014a1f8d7e500c0bc8a1f0b2614ec96e4a1f943e14ec29e933d1711287e35f8a1da866500a4d6c1eb281e2eeca238bd491bb3f6c2d0452588522d1a0f5c4d303d61aa436a944d113e14923f3c5a702a5149626986a91ae651320f5c1eb0a4a1f9c44f943311b926860d384fc91bb0ebc9b383b3224a202e01192268fcf1afc9e893bd280651bc35e85a310d650cc3e5c53b269514960f5852517764ad45ea4525a77a4f4435f939528de1af42d189f5262e26b44ee91fb13d107ae9de93d10fce07ac3e5852503a60f441fc83ad0df2353c16983a3051e008c01881e727a651ac2a1915f014e219c37784fc8f971aa436a86db196e29a44d18a6726aa29aa292c7e703d61f2c52589a3113e2884964854b083610a408f8a330a4a29ac1769433075e4e3c0d747cba77a4f4435f940302f251bc43383d9101626844cc87cb1ef62374763480b8d7e4f449de940328de219c1ec83b70d7a05e4a14880b143a2954524853d2592165c46ec41b097251b2405c023004a202c2df860311ba4b2250ec6bf27a2468c9a38cff143e4d5450e53478b724efc0568fdb25c606d402d946c83d707ac0e983d1071e0fda0f5c1eb0daa227c6b9d4330a99227e29d93468a9b))))) (q (q (q (ReplayFast.packedGroup 6 0x345c0b28e6e9fcb0c3c15d4fdf9f7e34cc0b58efc9f7f057c0b08d529f730b7414a4f919c82268a20ac41509953e260ad837c9b17362c836847f20e13d0e44f934317753cfe36f8e070d793cce08188ce9e430c849274e5586fa392608b86bc9c83284c1378a688cdb18f4336828c9c7b04cc0194e21865a0cbc0194db7887236da703c3331c0d326e02b8c9a9c0f0cd40194db7827a38b41aa832d006520ae09e835689a320ac2684db5a1a200cc09a855c9b2702c427e4d77821e044435e4d73866a0de267cc6eb210522f60f088bc975b145c3434a79814a06c250fcfdb01a202945754a1d8c8e1bc2503d45d069d278e503858113c5281e58a857b15f513462688b1e9057160c41549e38aee2bf20f5c1eb135b074c4d0c3d1040b47d41fc41eb803e15c410281ea907b4c045f1482b8afa2c52383c9ad10791a3650e85810aee2daa345cbcd0aee2f92268c5771651081619893d127060f5c93082df0d1907ae00f857103d614a42d08cb70d5e074435485290c964cc426889a10e0d07ae00f81eb0ae20814415868b13c615f42c289c693c715f42c289e293eb009c4fa49e395024c54513486b8b0615f44ed482b8b06435c7118a92840b15c41958205027a0d542b181f909cf106c2e442058ae2139c102880b901615fc2ba89c69017276c2bc89c4840b08143bdd2d516b615e45d642058656064c3bd857f0aea2da41028afc8ef716142be8b528c932bec2bc8b148aa7154c2bf857516c1154e5d3857916a9139e19585230b42074438381a527f509c627386f083d720ac00f857103d609c43fd87fd1086154ca1183fd8d76156a138c1eb1056007c2b8861704e2287c1fe85530d76156ca1187d90af61f921fec9c50af6276a0f5c82b003e0ff49b985710c92468c0f5831d1a46503a0f5c5710c9207ac291852b23461c1c7038179282907ae2b885a103a207ac44f859302f21c1c18e931d281d1c1e1d7936710160eca324c5530d7607c42ad92f30836508c484946910410ff6415801f0ae2185c1fe8649135a278a324c617111a154c35d855b0c92508a1fec01f0ae220ac30b870710d629e43bd833928024c5c503853b13ea0ff41ec9433076129e6402800f262a20a2383c5710aa61aec19b92fb0ab64c5c21a8805277e201c2bd88128aa7154c383486b8b4e185c67c877b063a21aa3bdc6bf0ef635ca50fc5810aee271a4d6c5810aee2d9a41ecbad0af62d6a415c6c50de20cac41e944d003e15c441585a109ea06c40bc89ad282a07aa50ecbb10af62d7a4d6c77b0daa26b46b986bd076e287c50e800f19fe1f5a415c01f0ae220ac473c6d5287920ae0e1883d289a007c421882b10cf2f2c2c08b84907b148c19593d1289a1b1400f85710b42070c3bd883d108620ac5e5857717c5210e4f3857713e120f619586c50daa506430186bd07fa008c01285be9057513400f8843107a0cac58f8bcd05da1a0c96e86591055210e362832b0ef61b544739402907b15dc5f28d39165120ae36d8bc88ef74ef49e8946e83d72eec2bb8bd4803f07ac361801f0de220f400f81d324aa07ac00f882b0b0e210c97a88670ef5210e00f81eb0d861bc4421883c93cb3d0c69584831e7d210e41585890b0e4bcc42188678d6a1e9c0e983d10df20fe416c8db4908720ac2c3858925e61dea41ec9e50ca920ae36186f103a61684278855b0d760f44383477b83a60f441fc83ad06261dea40dc1551e651fde53c815516491c0e21292c48d1710ec29181f10ac614fc2d081ab0c4b457c27d401f8dd2007a138c00f0fad04c6136813083b3195ca0e413189721892082c9ff0406299a00fd47103d61b0c3788131003e04140ec86bb0d6a0cdc2ae93310df20a3c34587f70761076636186f1020a3f7c9de83af272643a40ec86b30aba156c0d283970b4243b49e741d9875a4f4499886f9051e1a2c01188dc820b1b0c65b83d70c26041419c83a521d21bdc26681d8820b0f6436186f127a20414138855d0e0606942d0909b25863b4a381c6f5249909c608283d7277a43a43618613196e14fc2ab84cf0dee4f7c1d481d9872e3cdc84c909120861874560815517c504161eb93bd21d24f441ec86c3196e156c2b1853f099e184c1cb8f37212242140458401020a06942d0909b25e63b4a082c06503260e6488893671f223fdc0ec9229020a0124381401f826207ac36186f10caa09c438386bb0aba156c97d843509e2007c3fbc1a50b411c1e9e883ad0d1a0a1416f86f90d66156c97d843527891a36a2883fc84e307ac36186f10caa04c4a3883d707b2154c35d833706720e941d3855b25f608a4874944509d61bdc138839720864d9484c861d212109c635d81f125f6449404086c30de2156c27b84f109d61ad4269819307321bb412982710c922234a1146499036210c98a87f684e3192434682710c3a142c8078f891e4241646c08e332072019c16081bd01ce00ec94542719b7e40cc83c905b1cb200ec0ed82708d1b36dc83a90551caa00ec0ee82708c933f8c802861d2011154e1ec83d727a20ff401193670c9206942b1843b0aa519262d085230aa720140078829262a1f5a1fed46b11b904c60f586c30de251c42c3858927524bcc1cb91e1196e04c435a833726620a3c1fe866f0df20ec412284750b361a3404784cd0aa606d493d864904d5154e35c86bb0276) (ReplayFast.packedGroup 6 0x15642284d75a7823c1c12b40838122023c1c483b101053556048808f21f933c66788d55053e35d219dc031005e0ceaa74c64d1f813f162218fc520d54dae36d936aa9cf3bf43758ef0a9cb024404980a0a9c70a0c43782b901da02d2109c5b3042641aa191c217056904961918125068153863039214a9af535c52554df8d7e1b0c3628a6b025a2f32a6ec0f12479536e2418c84a9b31abc3778091011a3f8c15b82568fff1b0c362882d025a1ffaa6bc42b1479531607080df19714116822812d2989535677685c289d313a40778534a9a7039c17954c58d7e1b142c18a56a08b531435f86c3208a2ec2a68c26707f5533e245848d19a953360ed94cb858208caa64c25f1829531e2768452a98b1afc3618bb10c0e452c5d554bd805652f2a61c12f12bd5306a608cd3197e12141348c18a98311f42458cc104d2306a3aec6c10d861d72a5fc977025a24ba939c11f0d861b144019272a97b1b0436186ef002e024c27e8452a9771afc36293fb825a299a023c04727f552e636f8380a96f191c2da8638a96b0e3c99454b38722468e1e891a3226152c61d590d5274d468e8d193b2a95f16d43398638a61b0ee486583e304da4c32a56c3d729570cc49c38815070152a61dc83e2a6730ba499c54a784de4312a52c6c31cab0df472a815aa9470f4c783531187a20fd2800c3d7262120de32b883699f333e48594d619ac212148004ed580363b52a50c05301754186221855aa02b114c2c3844e8597018c83042bf85960b1c15f9014a0c301940348d2c9fd706f40db8d1c818b0f8416180c49ed300c4014802300364f52025c04b20c13d9602d855a957b0a0c1d88abd075937fe2da8fea8b533da47b28dfe84170a7c00880050e8e1c5c382809f041616a420f85c2a93f014c8b2549d870a3db2a4dc52909f119a63348cde9ed3066c6ff4df9833606546fc4e9597be15dc5e444558a1a1152744c0d500f13a0616f82949c07380c0cc81951c2d380e701819b1ed139d673a8dd49c27384c6e44e7f9cfe065c7494e759d2a065c7404e139cea065c7444dff9c2606546ff4f6583323d929e8c8fd0ffa080c410480d901a1f7c10188ba839b073439f8760a5474a8c0b881651e6d3496692817102ca3ca2692d49b1a49347e68f817127a1526e0b38d8c9a3f358c0b38d1ea93300b40a0434386420d0aa4bc02b089d525601b809aa927129c2d054919aee0502a47c1f3051952364a98f8f12bd522e2cc855d0a82056aa44c1f3223947268e482f29dcf522469f81651dcd3b860dd8ee09dc7346c77384851dc5100e201850908d152260b881671a35521e37194858d9a1b2c54050598c9a192c4e9809916a1398e00c94829a13398c82c8d088e53077414c8728a90700bc2275481806200bc19d840aa8ff057c6e7515381120afc14c9152a8fb01448768081095a1682a3dc7770e3d51e63238fc0a2b301340a3440f881e11da005c00b00224562a3bc4810a354f7e32193dea8eb49ec13554738c9a0ad2955c0df255601e2a38c05d045151be0948550908721ac421503b8d8a40eaa36c6451f8151a6868855aa8c309b470d545d8a5a0342a28c21f2889080610091a0a89b0e0c89e544587063db299cc5a726721712a1ec05d1c6547ce07391f2a87306a40c551d180c64742a11c5ed0ea1505607382f50a3a1d963c68764a8233fcc88e52838a0a1594941540f81ea01ac06854038a12100c233540185220a340fa8636a7f70ffc23e85470861398e0b581651cc54f7e2d78638a7af19ac31c53d182ca3c2a9e7c6290de10d961928364a78b037c03c53c39202471447d528d87124a329dfc3bb07c54ef6303883ea75316d47cc44718a1a076c238539b897218da9c9c00f10fd4dd606786470c9a19ea232c46308ca458a9b9c3b706c94d960fc91c4a68712ac2b05221a44201e299cd41d03f209b415a52b98d861af42aa83549f33191c7cc42ef807e0bba79dc6ef1e750f2e16283ca859306fc1644feb8c823faa24ec0b1093941ae327906a813f036404f474381aa1d0a46dc06911b52fa603292b88977022c25d43c583760f12238c5db08e20422186cbe907d10bf618682fd01a1445602d911502854c061e883f9061a4eba97ac58d198d4bbe0268080a5bb1b6c33c86f8a5ab016c22652a1865e0d42914c5710b412abe557922915814a7613d83b0a5171be416f93ad07622af608c818a955f2a94557853d0c2e2a24302857b227e2af292ac1d5211148a686b8aa4a43b0bb41f3520d864222a28fac53b23c304a42a551a387ea425e16c9244a1130f54068507d87aa1be416c91a8a0f707541fc50759d86365c0b08f36a0e318e415285faa0db023404984fea0cf0dec1248380a0c303a405b505b83a6409282cc16b02be349282ac57d0b0a220a822c58516a517de2fb86bca087074c0da4db7889236da820c541032140fe02d8146a07b00cc0c493c2a0770ca490e464984de0a822bfc6490aea15fc57e5039a53a351c9508d0aa06b110c280500f85320f8a802c4390a7e15827f5c6690c713f8e0478091076520be81a882f1fb93a6e977828c9c77410c832829b1c8d38ce0498e9a9c4f389c81c8e3b053a3faa713ce2705320a7c7194e279c4e0a6c7f14ff985a60a3242fc04310bd3fd60f382929fe70cac1a84fdf97aa51845f14e9b881200ca737cfdf1d36)) (q (ReplayFast.packedGroup 6 0x370c1728dd105be372c1cd81e105b23734a82836d010e08dc01787472336462c8bf82770a12186c1b442db830e0b546ee82e31b920b7c6e582d91b9a54141728dd10226370c08b8115184a175c2f7835b1ba90b560c382db1b9a0b4c16a8dcb1b9218c43a387210bae343a390c6310e8e061c16d8dcd05aa37241698dcb03c253d401784768c63044c6e1818705b6373416b8dd105a6372c1cd82d51b92078411b802f231609dc30d861d06d3457c6eb42db85b637541b48dc9030e00bc11f847685b70da46e494f319ce018c0898dc3030e0b846e882db1b960e6ca8280cb01fe143446781930c620f7c1f081d71b8918c6a8287292a290da601783690a0e14346ec904f1ba90da6a82929b06da044c6e18087046e00bc3188dd50bb60da2318c47708de175c23c872086db061c06581131b86045c08a8237005e008401380bd037e374471594f305c237746738dc906da3754a88845486db30941b64187822e04540178c25030e37541b6c5e308ed0af66eb85d7081d061e0c38ddd004e008406880d3057a37240898dc3046e176c28686311b8a06dc1b6463181a653cc91885f7aa0e1154673436d810e0da68b6835f86b205720c3c18705931bdc6e8418786da17cc0898dc3076e0af46e48117022a00b461281870bae17bc6ea835b0592372a1adc1bf046e00bc0f0839b0fc2343c28487471bae462c8af861b04ed0b261b486310bf1061e013802101a20db42f981131b860af46e48117022a00bc39381871bae22f48af4187805e0db42f981131b8606fc15e8dc9022a045c013802101a21c9c2fb876b22d20edc07f802d184a1d841b48dcb0de60e6c16486bd030e0d7c1ad85a323fd1d860338c250c361bcc35e86310ec122f6033861b0c661d8645e8dca8e9711dc6ea4727984a11dc6ea85051bb21c9c2848dd68e4f34f4296866b099d17de1b685f30226370c0df82bd1b92019c0438117022a08dc61287270bee14142818dd51bae17bc20745f7805e045408b836d0226370c0df8087046e0af46e480670be61c9c013802101a21d843a583b7005a30946ec923123f237146e683e105ee19f42fb8dd50a12375c69e85d71a1e372c31983689a7b19ec317c62f0bf31bcc35e45f7984a17bca8d84728be7008401385f286db0084013836d0be7034c068436d9bba0db42f9802f08ee37540ae82bd1b92176c0898dc3010e08dc0df8d3c8be71434285951e86db1b6c2eb8ddd0226370c0df83b7057a37240338117022a08dc0168c250d7a16d41b48dcb03c20e6c1b682770c3a375c3f0802f0042009c283850d099e37646ea852708dd0db60438237231646f4286850b1baa442c6eb4369875e0a5215ec36d02b909362f985f90d7908de15e82371bba00b4a95824d0bd20912126d52b049a37341618368846f08dca9545f18be217daa95cdc9059a374416795298dee3772332d15d0cc9549e070929aaa4b09a4a3f552386ba3c22a90c1f30529541606f929aaa03394c6ea436986d2374294dd4f319cd10462088560a20f1434283850b1baa37646eb8499242908de1628236849b09346e744c78a0610042634237849e3732006cdcd04ca373a003c1c100ca0d74003917f0e5e466c0068236800f001c004929a8f2319fc07382bd05c20b746e48dcb2a02371c68791072a091cc615e82d505ae37246e881e106ba08dc39887909c930454724551f9bae103c6ea551d82ca542aa8dcdd9246203d424c8dc519ce54660b88ddaaa2f19fc17a55159b9e09246e3551380d603cc0685511890612146ec85991bb545860dd82c30f1d08d68b08234aa1f48c428285030a0e37546eb8ddd0bce103a90fc40b243d148633f8520aa1b03c49188ce72a0e00eca84550ba1d23702a84c0e100f1541e241848108f6339c6ed90f71ba5541614c82f486db0db46e7436986d2373aa81d2151ba91f8604487e0aa0353f4a7fc0e7059e120c22a54fd99ce09746e747738ee61e2a3dac00100121ed2a7dc2491b9d53e66e494f784a6373aa7ac1091ba953ce1348dcea4d3176c1ff850d08d907363a683e1037607322f2c5e524d13ef605281b49b7736ec6d48483216536ee23d847f1b753bc61a7913d00b2050a3d2c64d06160c8a2d4c5a90f49351e7de8d4702d23bc272ec16902de05c472e4f039912320c26d8c289bc7378c14e82991bcd378e6f1829b1e0553c660983e1182d243ea788915025a243aa78c1270252266270ace1529e216a474754f187c216a47594fb79f6e363aa63d0ef17ed49e602b86c10d861024a6351b7a36e14723aec0570eb9499620a84cb06761af24b8c971025a24aa74fc6b906920d1c196832f0832017c0194e318232063a6fdc0f525dd25ae6fd896b0b02254a6fdc57b0aee2542434c5ab24dd1f5609e88028f5b1eb43ea48618c9e3a7a424c1c903391eb63d6887110d22184424885584de024c0468091011e02647188dfb098205f442a4f5d8b0e426a2b3c1270acd3a7e221906c9d0f161c8524e758b0e1572041c3ed010539ce19286a69c1f0a7414d8e9e8f7f35543df4e0d8126024493c4e05811a024493244bf897e39ca6abce0d1eba06647434cf38332383a678ce051ce933be6788d5719de0a646794d5785360a746ab4d1589ae34526bac0831ae953be1e8830704ad53b6066825707b953ae137882e8e6f02440478736a1fb) (q (ReplayFast.packedGroup 6 0x3b7c0cb8de88013100491540078ca61402001c64519bd0006a7c8dcf00020b041328dcc80030034000950f023601946e04001a9f2046c6e080071b8e076c004870b22ce08c46e78001001a034ca798ce700c605941b48dc50f1e0fb40014009800e371ca798ce70076046c6e0800d246a05946e29231078a0d7ca808dd2800f097c6e740038112021c0048dcb1b86284411840018236370400694f319ce00046e680f705a9000600680d329e6339c031811b1b8237440e0801122fe466c3c7870b000203046e980031b920d748b6836d0592175c03a835f0791000e000811b1b8237440e094f319ce018c00680d300221e3c38580c11ba6001ca8e8dc51b9e09240018dc6802300046e8811b1b82003406480070112022c0048dcb1bae00446e381e7287a374c060870b22ce09dca7d8dc881830034a798ce7000e0f14918835a8023022c6eb811b1b8237440e0800d01a653cc67380c11b8a48c4a7b8dc906ba3c2491a801122ce374c38584ab2a1a540a060d4f319ce046c0b28dc080030004a7c4003801a5434a118dd480030d6408d8dc11ba2070400680d329e6339c91a81651b8a48c407b8dcd0022374c7298dd50906000c00080091ef24f12008c03d078a12248e8870b0012459c118400d801a53cc673811b1b8206e42488dc4801b00446ec80c1030e375400694f71b920b04a798ce72a0a0b4c6e9803d091247443da808b05790b4e06081871baa0034a7b8dc9058253cc673950500c6101c169917f0116375c23685d70f6a11e490a446d830e0f263a88dd485a7061c6ea846f29e6339c00694f71b9200446ec9199078a374c0c38dd508f2124c16943c5807a1224a8440c1a9e6339c08d9235220e37740c38dd51ca6374c0608dd9093209462f38474818353cc673803d0182061c6ea800d29ee372428184892a12375c3858251081d0da61ac800702a2542a0c3c187059300446ec4187801a53dc6e482c129e6339ca8294ff090614146ee86fd0bae061c6e5809105be03440368dc108da000c045879d11ee375a001c06322fe4744392919b000605541184187a9ee3724a798ce7001a53fc6ee82c929ee37240f080890a0a53cc673800d05825414031800706d245fc8cd823106ba061a1b4c0070382061a17ac29705e90d7e241950886b754746e242db8a0a11ec83442d38582001c8cc919b06da389491a42518582541403185d70f6a1e3c28385e71bb908de2d785d4830f056c6e040119b9e00446e2826919ce1664a8c40118b3e376ca798ce7000e15c40084157880e3c9208dc00702b5046632382ba8023056c91a400b85b247e2003cc25005e0d7c6ea80111b86046408d80070a1a14246ee8dd70c5e457a003c1871b820084013800701a20b6c0c38dc1001601966e281652a4a339a005c35f1baa541c0058ddd29e6339c0c38dc1046e01941b480070be60d6c23687248017001c01080111b86055c6e692011bb20d7c6ea82511b92176c2f98369030e370411b800b03723714a7985f682af0d7c6ea82511b92176c00385f306d2061c6e082370042009c00581b91b8a53cc6be8ce729fe3762003c36904a237241af8dd5030e370411b8157079237742ed80071ba20b5c16e8dcd1b961e446878dd90e9e1dfc92592690789055e1b482511b920d7c6ea81871b8203fc05e95272a0a37646e685ef05b20b4c0ab8ddd1b961ccc2ed866487930da41288dc9030e370411b80ff05ca0b7c6e88dcb03820d748f7436986be37540c38dc10aca376c394835f1baa061c6e085651bb60f240c38dc102aa0da46e886312a510da61af8dd5030e37041288dc900ca08dc1ae86311bba0d6c8bf919923361c8422f8f0906d253f46e34721846e09448b68dc88c6309446e4835f1baa08dc2ed916d06be37541288dc90bb6195c0178089011623346e58dd722be18d496b4251830e37043188dc502ca51fc1288ce68c6353cc67381870923166c91a446d83820b221e4c1b90e410f166eb84911ba50d6e01780890116372c6eb863322bd002e3be800b08d900461e280111bba061c6e08021004e0b641ad43c5830e3704a7b8dc9078a0d741e443c59b9a0f141e4cdd1002254a21e2c3c52a0a53dc6e481871b8206f4043835f1baa019411b8631235a1e5c3b685651bb6166c1e483e11b8918c61af8dd5030e370401080270a0a034416dcdd901ea48c416d43c5aa0a00446ee94f71b92061c6e0835f1baa00bc17282df1ba2372c1ae83c50a12375c33b915e802353dc6e481871b8206f41af8dd5046e176c28680110e563734a82872706ba18c46e8472b80220d7c6ea94f71b92176c0c38dc105a60b5c6e58dd10e620d742b287271bb61ca6a9385991bb100462f9835f1baa1434a7b8dc90bb6061c6e081bd010e019411b91ad0e5645743bf8727021200440aa846c8e4f0d7c6ea850d030e37040de8237010e53dc6e485db22d90f161af8dd5030e370404381bd01fe08dc39785651bb601941cd83c50e43166c6e2463185ae0b746e68dcb2a0a1f822f7c1871b82008401384dd01f637448f3835d1b910d7e017835f08dd0da61b4807886db4f141b4c00304610d7e0c394f319ce127c91a435b81a2544c07b82db99ce0b560b28dc484ef0d741184187805e0b6c3a5818705aa37741718dc904ee0b7c6e5835f23c909de0c382d51bba0b8c6e480670226) (ReplayFast.packedGroup 6 0x4e0ca2486f89ecf191c326938307ae09ec33d92609dc316bc9bc42c78a661a62139c1e1058e09ca69bc1b7037a3bda68dcfeb1a6e06e468d4edb82d23e9a0dfc1bf037a06e40e08f66837f3b6c0db81bf1de53b6e7708edaa3730a0c8dc47e5811a0acc3f247e981221fa2a3dc3a71c612e765a58b8f08522e7230fc4d50c3d51ce1e883aca8ab271c4d2899502e6244aa21d4430aee160c5545443952615f454e4e0f9c1e0002a1ec26106ad08ae84c8ff7212a42341159020a8730fd4a11d25507f50e0e1e983831b894f5e1c2913ca7a71aec29f854128be3f4a9d5c8b909f14de610d82d49d073a0c2b1536d87b64b7299ccd930bf54cb683086b720d524de1c689369ee305f49184f6b9ed634dc2428f70a2e304b492c4989813e45c44c4455f8dd215c42af530b8ce6337a973c017292d4afe0938946a537049c49e4d0182ce3402945c08d056549de38782b2a4d3072472e8d04a49718c437246758cea337a7c9c05d0ba63e4a7e7c53b1f9d48d6a5f8129024e292a08ec11d0b6d48c61dc8ea29f6b049c47191e09a470c846914f2d892a175275cceb91f6a057c796522b849e07b415951f39cc615828ecc6b50d5e1aeca90513b822a43a2896d3c12259413e2da904e82270cd40894277859a09da871d4ef1ae942ae6aa94b2a123141c8f941eb8b8207aa00fc5c1003d3f96329925e9f7f192ca4d4f538712528a74dc30f28e53a2601b8e889c8f19049eb4de58c9a3f923c8c1ab0f2119a632086689b770234a5e4daf87b24a2a503c33727a519b6320866c8f2b1b5c871468d8656281a276c1631f7d10466f2868c85eb101c20842db80b244ea115c1db0212459c385874f0efe176c28682db210a0bd4723822b08f211a4002835f095e365a17ac1db0212459c385804106be365c092826720c908ae0ed81090e9e1dfc2ed82db210a466c3af82cf03f208ac6d7909109da1e54832826b01ce19fc17a804a9b5f076c084874f0efe176c8ec927b1b2d1e562ed928122ce1c2c3ca800506be36ba3cac5db25021d3c3bf87951b5f099c6cb4da78752032c0c88e9b021a3ef26d1c2df0c663d4a105c20b1b761214240847d1b4d082e1058da30916121c6d74da3a15612346d1420b841642b2900d2bf211547fe09d81350b6d47be32993388abf1b9434d869f0b860d0420d811f0abd479e352839e8cc30bac3308682a2d30ee41b24a6987123712532c313039e0fea52ec3d307e9294e0948eca945f294c8f38a2f14ba14f45348a650af644fa534d1690c0a29a28f3d1690c2e29a28e6c5890ab946b62c4815b0216045c2ae518ba39a412a8b6c23d048219ea8b4d0d714a545762d6906aa217090497c51078d824aca87ec53923c10d96369815506c941d63298972a0a715f49fe4fe78252414a2bcc3db24c10f261e4857914a50f2630983c914d115e63098a690af24cb2382c1291fcd0f267c78a5284170f2485d42098896114402b84fc824b076c033829f008202143a3820b0e2e1c1437f9205024a0822834c099054d413e3398cdf0c7e191c1524faf8dba3e226f2c5850afa160c5a94dc18ab237026f1c05b21f936e66dc8de31bc938967d789a51c4a4d7c4ca417382aa05ca81dc28b03ed3ebe7d78e25132a1b6435f8d77023e1b641c69105068226d418e83d71f67056c1bd4faf9c4a26541c6811f1f660f5c7d74fb38d721b648e1837a9f5f44144da4fa99f463c3c0b28d669ef309ac792c2e104893896712811f138e27142bb85391e493db61c38f6c9e4b152c4e24f1b87263cda712c5891c493c061c88ddc9ccb07248a14e25872637761a786b50dd9376e2d287ea848f0f4c1234dd987a2371211bc643046d375e20d8eac9bab27c430b89c69ba7010c218947b0139374689583f89b9f3f647f6835d1e093736256844a9723510c5ae84251721372e09d8559275537260b2816719f9371e31785bf224e006c0a04dc587ee0fd46e1d0970df1002628580089b83016c97284509b7302546f18f01053e3c6a6c9c41308dd35f600d802d0285351e17083dc9a7b032c0eb4d0f827204cc2db4ce780b60f1a612c34d236925c64b88129024e2912508c0eb017124b6335924691ef11fc47b49278362014c0d748f79b72500a467c26f279522f61c9919e8fc30ca481d936c8f6b0c4411282d48f3b014c9854797821a062a3c8c0eb00a602d20b9c12702e51df61c3913c8edb104c239476b8c7a49dc15c47618d5243723a8c031051a0a4c16f8ce88e97191c14182b88e673fcc376811f0ae21542398c64d04324b9a397c139214d1cae33586f882270f34989811307120dea394c4450ac11c9ea22805928991bf60e483e48c631bf43184725842e5272390c6530575091e19494450706091c1fa46fd8cca1b2c3038b608ccb161437446318d961b245e8462f805e00740a045f78bee04a4096892c8bef25d40938a488be717cc4b68127148117ce094812d124d17be4c9812714d5126683a84991cca05bc693449982d2058c68544918d661aec1bd446d861e0fd21e4cdbb091236c21b6c5b50b5e18621b4c64d0ca614d21add2a31a8d0b5632885d485a715d498242c98d6a515215ec647050618f2111c223027e0d52124c1c905da3ebc7d9861d1f51061e07780b282373a6c7f980f7821a4de2060c6531b25019635c86b106f100460869438801b)))) (q (q (ReplayFast.packedGroup 6 0x241e308950491e35414465806111de0e244228275103d23be037806b04d6184430381f92785232e308860711f62404030838f00de01ac9b2826a91233f443e3485b911a0d52416c13d112120a609e94f31fa51f5ea7983548f4705940af8c048f3f11fc7e546ff80c201bc035830710591316038806d11de23c422f86591e9d1196036806b004200540a39515253d118e1959472884f15dc88b437f827a1582193cd451dde05a47d8422d99de389c0b48db882ef459c38593c48257085c853406182560184262837f0ae2109a095c37f105201863eb837f0b0e216c1bf87d70f3e1314483890b119623040958123025a207c1c2884508ca1b443d1800f00e201bc036806b00c223540aa81771e223bac69084630b3e3c540709221064e0d9a0bbc79f06fe13143eb890712162304465812d103e0e1442288d502aa14e436885710ade1e7c1bf84c50fae241c48588c1119604b440f8385108a08b40aa885b0256048c23287a30ae2003c036806108c61bfc38681772a124f1413284b11e4d11963d1807100de01b4035806102d6057c0e581c71a5a3484116822f08ca2352485c7d70b160dfa483c58b1201232e3eb837f0b165464460489784be429a448cfd3111b1aec2b047d7898a003c445837f0fae003c44b88298ae245123ebc6eb0f3d131600784c50fad201610b8fd2898b3eac1bfc00f06fe201444584c50fad20161bf86170c0e131448047d78c0a181c44b44c5801e0dfc86b88cb0c0e21fa213cf8f11950dfe8a5879f098a201430a826512160dfc95187fa86ff452c40284c50c2a242c95688fb00da01ac41481c30fae241c323837f084e39ba1bfc06d00d605c40b3837e9053452c40284c50c2a242c3cf825f04ca4ab447d85d7105222344488c5d1a624dd492f8973103e230495a88d49a6301c4036806b1a62047c0b1816f1cbe4aec6964d3183261e7c037806d1a6234d46b68e711e1a3c6479581ab00761d0c6f94d6d80da1964483864705761bc43c88c3a9a6b01b40358d6d1a6934c6038806b02d235b46988db29adb01ac32c89070c8e0aec378879118093176457890b0b4a175c62e8d6d1cb2196448386470fd625cc4604e5983261e7c037806d201241e47ad903302c200ec3a18ed90356396262ec06d00d64dd415d86f10f223084627816118b922462eb807111224a9c7e68c750bb63d547eb48918bae01c4037806d11220ac47a38eeb1dee176c77f8f55a6ea1bc27a3c07100d605a46a68d318aca2352448c06d00d6397468e81631a0922360648015016a1f5c08c89069053216c064807100d6008400a883f03ae1f1c41481430876148c25b482980da01ac8ce8e6f118204a493448058c2e13123ebc07100d61964340850f1bae12da262d2ad2296175c3cf800f019e03240368025002a4bcc443861307260e34132825f0b4a22444028829238a080c10387d729ee21fc0aa8d3128f220fc446867b099e113c29a86591eaa3d1c7ac9407098934c6402885b019201b40358021002a34c2a7bd3ed10094ab68a586110c1e4bca951c85b00da01ac829c2ed1a4a34e2807c3b9201e432a698c1d71a62050409392691cdd35b6037806b255a35c2459c659145d213e32b937c907f02c439048338ca23f02416c21704d5208ea7b86e4901f452c41f479f80da01ac0108015105a1e7c2a281470932166c81c479f8f3e203c86b88b2901f1e7c416950700da01ac2c38499023e208c6fe9053101d208e036806b0932047c411884f29ee1b9c41948239046435c407482380de0084882834110460c747d7479faa0e1e7c460858710b61e7c037806d00d64a8ca7c8d6d108953e6036806b0932047c416879f1bfa207a416d511105a01b4035835b00de54741bb94f8aa3b20b4035806d2a220d6c37a929129f315c4a7c55118f3e5444460882d253e047ca8cd26d11a920b63cf882d11aa1e7ca88882d1182546408f926c905b544441686cd2a3520b6a8c811f2a221e7c41692910d8e546e37185830afa22ca416c833105a510c8a0551980da01aca8ac59b09315446a8380c900da01aca8881d70b0e04f424c5511aa0e01b4035858706b5543e09e950d8ac21aec1a8550b8b061ba2a83c79f2a0b4bcc7dbc00f21ae21fa6b6cd6d06ed21de036806b1f6d1e7e302860f0c2643cc30b86bf019e0324037806b001e222c44385a526ca09ac18d85c321ba162443b879f10f5210641d8f7b108134366c28d0d1b1921ce68e847f1ded21b6326925e90b7216c436861710e521b642d914b10d9540e2da95018ce64b5aa7fc11f0ac521b6303886c94f3073c53c53ef80b64fba1d5c6bd0756523a6ecc3d127823762a7ec6db06da19cca7dc46f0bf553e637194f78d961b3441954f5a1123712a79c6bb0ab953be12592fea97f2de492789caa97b18dc31e82df291d52ce16e91d8a0c70edc6e24d578cb2187e30f8680897f355c25f4195832a06640cb8e98832b00040ca8e1c9bef455448d4d579aae066c0ca8df69c6b418c72280e71c69418e06c80db20c5125e203849708dd1dce20a86bc8ccf14843b98507058a19fc33354a3a17619fc839549b8dc61a742c98630a92f161c2b1547fa1a2158284cc53d162d419684c867f20c951265618b4107722bda9bcc3b91289047635b811ca173141428385032171148628385209fd715d48a24fa787ae) (q (ReplayFast.packedGroup 6 0x53f23d1c575159d1bfe3d886ff00e214dc3d1842b1d5a152440fcb810aea2d9240ccb49169616948e281f90e82288c19086a70d9e2d123a0c39306ae4b646ee47398ae24b2220bc1551dbd0f0e7568b6e80e301c425c83c30c0a105c5a38f871685105e26584170daa1afc049873928f22714378862722620edc3a08afb248e49941c888408e8333fc5ae47398e821ce45b647418e82206421594791089206626584170daa1afc5bd94791396207c58086f10c4e208c92392648e832b4c2c7cddb15a90f0e038910d012618642da867325ae094c120824f001e1b6c37c94231a8d01c6038880f103251e40098b47169e2d0c4e18b4b0a760f0c57c88770ae22d245a1854b023e47140fc8203072a0d5c51143c396924df48e2865703f2080c31f887f1445004e40794790e82203c30d83c310f62b345ae89c5110e2bec0078b5910fa1b548e281f904060e54512834f07060c741968dc514fe0edc79286d1073e004c2c791c6910f203c5ac82ed27ee3ab426d82a726fa07e41018657144a18fc43fc3930d720d3a43dc42b108921de36a9134908b211475689cd258a28b2422d2c90ae2239a1e1cad316ae272c5bd881f1602208c515853b27da0f0c8c88a849047003c44486d507060e4454290f31b8a0c942b883b71045210600794f5062650e2411c53b0a96047c1cf835702fa08749ee8956903f4fdc29d8b630b221354213481980e21864407c5b50ce618fa3d8cb5122962d2a038c0710f621afc9e791308fff14e494747fb8dc615d45a247b180e218641b0c6db06c11e8e5ab8b7d16ee1da67f58b628e832db45aa873996de149475646ff96be1b5e8a58b5880e30b7403886ef0c8e43aca4740719f821bc435580710c6d177e8a28a2c817702ec4268055046d17265af931f16f91316490820312ad119615886bc87d70ce419581408563003c39c422ba9862d7a0d2c673275105ce0078a4682030f64067c6770df103262dd84ca80e319cc30c406d959e15d4566406b886a156a030c791035605040a2811103e100961d4818c8047003c09c8e3c804339240ad40158b6a191c31f82a525f9003e0078061004600841c8801506ae3c042c4858b0ae2047c43f914110f500860118061072a01c4011858908c900560308023072a03249c980230c2e0084011806d00d6497c37686b30ab6174c20d86d7256207e40128015089e4b0ca368101019e21042e48155098a23d2067c741110d01ae03685890045008603680610046008400a85890dda01ac35981d302821572036c06d0193185c011406d80da003c43d853900d621ec03081d323c21ec2038d0f3004501b60308023072a01b2037c5ab0bbd01b6011857121e501ae8a7806080471bfc12d8023002a207c012890708a60184010806b028e0e3c158950500e201bc30384a70956208c3788101045501ae011881f2a0a009400a806b0c22114a035c06d00d6008c0b99187036901b603081d302e501ae0b9806103a61bfc030806b07d64a7a035c06100de01b403592f90192033c3d18c3d18da0d743ff40cf80de01ac06740238dfe099401140cf98ce059460740c980da01ac6298c3b02d6301a011c6ff101e032412d806102e61bfc18383df019e01bc036806b00460d5c87f8f051fb2356414681651fba3e741f781a51fda373c3b48f76819301ac0fc9505103212c440780610046033c37f830721fe0a3488486b908f205cc0648071004a074c82588771f761bdc024922324063ad497484d32172234442287fb08e23662422c07100d6364240cc06100d605cc0368818904705cc030806d00d615c440cc1d306b5203e41195050c22181c37f825b0ae2005440f8021028e0184183806f00da4a7c1f78377101e340c40c86e2901f01b403780610dfe005440f8021028e4a7c1f783771b9e203c4224823802a207c010814700da01ac24c481faa0a01840b986ff060e0324038806b1046207c2c3855b096e074c2918eb52766404a411d50502e601842c384a7225d1d068e2888a82e705cc036881f00de018437f801500421d040a0929f07de0ddc411481f84ca1bfa3e3c57d0acd05ce00a80210e82050437f87c711aa207c13286ff00c201bc036806b09324a7c2b881c307de0ddc0b988448e831bfc030838f0e82096c1ab474180c21bfc3a0825b28891fee037806d00d63ea23a0c021002a050c2a28061071e032437f8307016601c4036806b001e208c3fd87c711aa211497981551e62349c6f480371d12026438688af0e8210ec79787cf87fe10c2238c3ff08e11bfe44886ff0f9e3edc37fc6ff25e5224694680608dff1bfc40f806111de181c3088389120223ec42286d1063e2354474883b8a7a471a3e7c8190dc91bfe37f8061071e16741fd46ff8f9e224437f95048f7b089415d46ff80c201bc035838f0dfe1844135883b03f21ef4a8d47ed8c8a497a3dec06107f6070c8c4807100da01ac2c384b7083610ec2e487ed11461ef424c8099023e068a41dc6c72522206636686c927791f3e44895050f9e181c8a588188f9f2244a8288c10f9e01847a98607101d1f3e03088cb07121f3c308884b1075232e037806b002a008c1358611045123067118891aa0a0184038806b1196207c4778389108a241c47d88f11a06181c48085a5121612dc2c388c10fd622bc9678890921723ec3038dd71201) (ReplayFast.packedGroup 6 0x1b435f801304122d745ab822b05a7289486e89c5040647143ca422b80263f944e2937f15f50826036801305a608ac37f850b16da2dcc57f8a291392080c9be93170cae2dc432282088a17142c5bd89d1284228c2285c53b0a161d044dc942114291d069bf853b0dc226541908605139a471c3678dd48a172c044e58a2b0b224df419084b90cae44c41db94bf0a16386a37fc6bf21b908ae37f822b16da2dcc57f89c90e822a0c1dc8cfe8e830ca41c3925f069e19140fc8e7d16e108ae3a0822b160e27443b48a8b17c21fb45c14769a3d615c41c3853b0a96047c89e465b864a498a285c26d0c8a18ea115c22b064a14ec92f86450a1626e43f58b048a170c9429d83b919fe273c2d386a70da6271a115c53b04561afc29d84d314e2196c413937d05da164492f86570a1619148988a89076e09bc7bd865d243a1da491c474196f62c049bf89ca8dff0cf414b86ff0a761d02169c6bf15a62b4456c8ac50efa283c86e89b50c0a080c169477d8a761d049bf89b48e83085c3a0422ba3d64b643be406d80da08ac5ab8b5f0ff628949f08f53109627123fdcb5f10fa0e0c9f047a3801e0f4c534422b80da004c038858f0e722dd43fd8a330f46274c10188450456207a422c6db104747145c0481f903e1be2115c823151a080c41c822a86874f948d3422b84560d0a41cc00f07aa0edc0e98ea302f239aa411d247103f080c98b91c5170a19cc5c047a39ea62a340078a3311362dd43d1895f045605f440c819d05fa3b9240cc3b724b91fee5c3853b11361b141c18a8d064a43744e987eb0fda2e123f5c5a7289e493c353865710711e8e05883a08e73104437446ff93923f9451446698dba091a32dd0dd1349163e56d858f0d962b3a1d0c1d315d50b4e8e28ad480db01b40d04209a18a171413685a30c7106865af86e50d962d4a036c013041201b40d08b6d16e62dd457f8b7107ce3dec514841b1fca2724176826f219a0a8c768850f012a50da0d0c013041201b403884d305a622545c38b09170a3dec73e842f03f219a454681a10dfe194c93089d3076e4df4176826f243a0e8432d865d22ee0a8a37fcb851ef61e8c92f8a330dfe151c1a046ffa4be45c45194669864a0ee48659231249e09b40be89d312be15fe32980b105710b4e169857f0dd10b4e16982430dc90b4e0368013041201c429d82d307ce19a432986ff0cae49841db87390b211da6151842f22ed1ce6374877b0c3a0e7434f86e48dff4df44ca89cf1cfa07e4a4e466987ce1ba42ba876887cf154ca6a42d39c46134c54488270cd23dec543842f0db60b4c32b865b0cba154c502925f0ca61be44d283b705da09bc15183e722ee48e22a9d38125990b4e9be868323de2692038cb7d00e21ba2104c20916ea18c42a986e2841314ec00982d300da191437f87eb04121ce45c042098a761fec0078ce90c8a396c93083db28d6164425c820909f11fee3398e7b16c91fae322806d0a76452c3d191c70d9e2daa3d1c32124be28ca0d0c65726fa1a0c4e982e9107e1c844af80950e4a05f40d08a328ed3497c51346ff8a76191437f87690f462c24366857f0dc51e8e865826d1c4652bc5c04769950e1ce6a2c930a8dff14ec2d28669064a484a334ca8d0d921b8c2ba8a8080db2b6c03686e88b1f1e8c37142d396da0b4c5bb86452616149625c8f8685a72df436480710dc5005616e9401082a5222009c0150c26004a0c0ceaf0192391a00ac6ff002a2db41698b54802b060400a852516b62d7c26085910d3a1b92292c42b26122e143bd92c8873f13048ad4015802a004c1cf8b5f22962d64334866f1bfe12e41db826d0b221a941ce439f802618040c0842b25923ab440f418180262d5c29d818121ce2de20c0cb7d0a761da45bb94590cd101c65be857516c500565698adb15a22b34215806d2591004e00a8013168e2b2c5a18605073d004e009807103022d54292858e830301c40c087388f2b18145ac4181a612060239cc071002600545ad8b4d1d5a18145bf4071802601c45ab4015802a1bfe5a88b430ff61b2c5a24383801e1b741c14015802600545aa8b5b030313048638b5282ff05fc0c091628b1f3dec5b84015802601c42158f7b002a2e12038c07116f10f0e00786f103a629e449381b12112477c1fc407196da14ec873401380261bfc2c7807116861e545a3839f8a762062038c6ff00261e542c783c30e722bec5ab8b590daa05e40478395001e47140fc807120c60e7a39cc3c316ae004c37f879516b22d745aa858f02f251e44e29231108a4df453f86a50cae1fac93043c380261bfc3ca882308560f0c411842b0dfe21fc39c887690ff208c215858f00261bfc3ca817910fe3ab4581487f88563ab4964857124623e145434823802605e491c8b6c8fd70edc1cf458f80261bfc3ca858f15951e5636a86bf0b6a404c91186bc8dff004c37f861885a72dd41698b608dff19cc2da86db20260644911802f0d7a132c377863680e30c74190834f1449005677687ea802701c435686b30d6e1aec37f8415002619cc985904f002a104c3ca401380e21bfc29b8013104521ee53e93ed1445208e5a188191595004e37f8071082a1ab400994791045211675693f709aa1642411d3cf226244743d8c02d2835163e569858f15991bfe03886bb0d6e1acc35686ff0ce6105482785fb0826))) (q (ReplayFast.packedGroup 6 0x36da47dc00f28d523d6007936e91e3003c70348ef801e287a293c00f0a4d2376007945e91ab003c9dd48c1801e382a457c00f248922460079226910f003c8e94853801e214a43dc00f1d7d1ece0078fda8f5f003c7694733801e38aa26ec00f09b9197600791f88bbf003c89540d1801e0342217c00f21b100ce00780328843003c86840718246184c03843879bfa2a32115d1fd16e9082612d8698803f22748cb801e80e301c4104822b12be28cc2088fb4845740344908fe7144d01c6009812300e208244fa822b070e10845198b75025a14ec217422b801e32dc11586a90d5607ac998872b1c8e03441d49124885f17242a744218b0640342ef4387801e1b6c9988ed3110d082609180130d8a32dc038838700e208242e4895f0252153c29d8b748413160c7fd86e308561a74104894e870f1b1444e88390822007a091c12315f6004c1c381a112a210845128951084f049c0e486fd06824a940ce442196ba0cac0e48d39117a27121f3c12725990e1e0918afb070e004c7e08b5707ce2894210947911d2512c4e244218d7e15d45a18b5316b6169c5aa853d21b650ec0bc938714fd0f9e0098b5316ba22bc4e282ed16aa14f41f183b7286646ca1c3c1a10247048c1f38387128e04a49368afc870f004c58086bf0aea2bf44f1930515f1072e6fe8a8a82470e1c091895d1d4a2da2091c38707ce1afc09181cb21ba0e740e48129034649b4513830d138d0e764a992b51241072e1ce81cb11ba10ac21086a10a72505c2e344218a92153c094896a8397004c0e588dd08563dec21341cb91ba376c448412387ce0e1c1ce86bf002621ec86e86f10c8a1b543998421085e048c0e481291a7249b44e341238f661ebc489895b12a64fdc69c937d1cfa49b428381c7039619740fe812322c521ee1c3887b129e04a49368b4490f70e1c1f38013073a1b542158732884f109c5b3439d92ae0e7400981c9065634e443d4891850606949c18a8727da28b243dc8bd13950e1e00983e70d7e3f04460857508960e1c5c8887b14622244465d47911d2274498a8a8a91231afc2ba88cb169d21ee35f857516d23f0443d865511d22a2c0ae939490f71afc2ba88d5169d0e1e1f380130d7e23042ba8fc10daa0e1c43d9479020223a44fa889111b923a61eb93830c5244c246ecb45256a288a448c42b11ba3ab42b8887d0a1e18149fb89cc90f71afc2ba88910a7221ec1eb9387270644c40bc826d0cae164ca0e8b7090f750fc43d48dd88564c149c788dc870f004c46086d506560e1c00986bf0aea1b54399842b168a1ee453e473387261cca46ec42715012356a3c88cba6122e0a460cb6311824ad451548c196c6004c36a832b0f720e1c54248af865622f21c3c3d7070e0dee9c3881506f5228e0fc811f107e4c8c8e7489585623e62445c9d304060bb498a82a1270a2a321f3c88b07ce225439c8b6a912b225473d92b51465225636290dd1cf62e1c584889392be274c0e48d3891232d149848b669117003c038801307ce15d435786a91fc64eb4a3588878b1a21f600788dc8aeb437478981ea87cf01c42ba8b6b168a10ac9848b6710fa0f9c513487d802621fc7568b648aeb01c4443887d0aea2dd45a891fd1709221e03880130c321b6c33993a90df20edc43e8575170e2c2467f89d290ff0cac36286db0ce616d46c985fb04a6092c87f487da60a3e3c5a84845a42a17ea41cc6c5232d209e28790cc8f47090c37142ff8dba1e8a036c00f1cee14a432582ff0d3219ac9388fe88027004c309806c903f28148b48a268ff7498c5c2450b8d6a1ae4196872b223a391a123ce77001e192c29481d32256374437b86988027004c036864b048e2d5c5af850b138a212c92f8a248fd705f433783b723ce164a285c01300da091c566850b12a210445aa817d29362d7a3caca331bea274a2c7c6e916f9142e86e86a9061620fc45081e70a160a5474082dd0df1142e007830b1c0a2284325866b04fa517434c42478b1e01b400982470efa01c428584110a7614a432585490836516a3bec6c5196d1d060078e770a52192c33583030d310b4e2da9070848f004c036858f10da08ac208824716ea18c43714247848e3f3ca4642478a764484490422b8a52192c05880c10616495c71c42098b064782036c01300da1afc104822b159a2d5c169800f10fa1b541c883831b8a29fc1db83250dfe2714927946d16b508ae104806d002608ac5bd8ad90dfe274412387eb1461091e5b988930daa0e4412390f30ae247d43ca895c8a1728a46fa89c88457142c009806d0e8208ac1ce877d145227243f5c321025a50123bec01300da0824285874104560e743be90f30ae21fac8b891f512411fae825946d07a620e454489a5262e28123bec06d072a08221ceca2b256a2d8a115c01300da082428587410daa091c12b877d045627241ce87ed16e10e762d3826f0c4219643028b6e8457003c1c886d5048e095c6e283b721e615c429d87fb045624c4192854b0fd6047c322839d06a20d5c13686b903f218e48e2867312b11fae192912112261fac4ad47fb8daa091c12b8795801e0e4436a8dc507aa074c8c4815d04ce40e4735813303211df600783910daa37141238a85064a0edca3694be8e831d045694769a44606ba3a0d46d15ae26d49aa860515a9142e00986ff00d908ae29d91208413) (q (ReplayFast.packedGroup 6 0x2e0a32ec3870026162416d89730d86197458085751052285443f89b90caa080c474827514e121fe57f86c30aea2be457e853d12e6191c8738b048cbb0e1c009858921e61b5416d89730d8646b432e887f0aea1954080826504be09a444490531c49222640180d10f6647c443e487f80260e1c2c486d505b6222443f88e307b24eb435d83370ab64bec21a895c91c723ec43e487f85b60e1c009865d139622242c489730daa1954080887d0a1e4fda32ec0130b1225cc36190dd0c8e20a432e887f023e2a145138b61168a2d9c47190e6950b1b545428b711452169c6fe8fa715052a1629e859302f24e1c3028a8506823aa46fe86a3155e2a1c6ab8a7c950b288c445d1fd145d21fe36a8803239a1aec9d680d10f663ef232ecb4916c62db48fe8b78870f090c00982db070e19745808b091372212c50a914b16061b0c378857510fe195232ec2db070e004c361865d0aea01c232ec0130cba15c4542882915aa222c425857d138d2b56519857d144d20a609e88290ac6157402e8f9e950b2df42be8b628cbb19742c786e91115208e09e8ff28cbb1974009858f0d861bc432a832b10fe3f4c0fc86e9104528b65848883a1ae2bf2121cb8704861b9c5b4438791060b6c00986c30de2191c1c3833107ae4e1c7b3881526b90e1e16d833d072e01c45168571070d29e65ba857d16c1157e7118a82870f004c1c386b30d7615047f193ad21d221f42ce940f06b50e1e2ae855f023e0e1a516c6e916d62e145ba94091519220e16d8013110628cc86b8a2691070cac402483b8d9e20ea40fd481089d0b6e53c888305b6004c2c4881f158a28543028b030b4a170c20d94ff2209207e16d80130b1229e44418f85002628b430285370a7e404c40f8ad5160e2a141018275238a2a1a583c3210026162436190dd100e3a0a56acacf14da4ddc56a481f903e283a56bcd251f612a164d29169138d28b600985890ab6106c8e6813b023e43cc36a86c32902181412f844f21ba38943488ead145929e616d8b01002616245b18f8515a645a4542488385b6004c36186f1027a16248e688290ac614fc02e844f09ee404c0d94807a7de113a3b4c6e90f2a2b6a3b0c769146517863748ada85b7178444182db00e21d849308013026a056c30c85e90bce4b74583867306ee52e447787b301a20a44132826904be1aec19988070ab6168420d8c9b045a2d0a403c1350b322b2c07e80a709991d860098761072e178408f888305b604d40c8815b0276186487592dd160e1be447787b301a217a43398291100e1aec2aa842103ee09841ad480780261b0c2f2831d0676449422788069107226c86b888285b70b6c37b86f50bc21d84009813b023e1b0c30c8241160e317435e8a790bf60c7420388078ab615c41a0865d8dd228ca16dc6f70dea004c2f0813b0ec20e5c6a383dd01960b5c04081350d8618645838c5d04d61af419d82da8bc330ec40392610dba01c4009865d0ec21b0c30c85e90ce6178401083772972099413486bb0ac2106c5a18ad7142a28c462982ed1a112b5e101931723422b5a629ca151a7228c25a1cf7b139d201e61d876100e20e5c009865d0c324b74403815d0f6606d493d90388cbb25cc5a188030cba1acc37c82e305be314a61dc07118da18641208c3a98db01c46a38c3b8dee1bd400986c30c3231742ae85611876394c35c92d698bb1adc35d933898a71b0c4b9865d0d6e1aec29f9041035e06cc2cd918f015607dc48548079136201c42587d898771b0c2b086bd0836168c2e14b7f8d861bc4401865d0f662d5e82081ae9687200c47747698406274a3b0c0130d8604f43ea86f1169a19762ae85610b3606d40d784f700ae520c0c84159827a4f5c36186f10faa04f41ee80cb0cba2d342ae85610b3605640da465d8faa04f45a682170aba0d542cd8768824748c4546407196fa435c5b14013802601c41e893c102460e545a141a18bbe41ec4e2412382460682182cd7d06a9048e208812282271b7498981130315048e2c6801300e2048c08d830507a24f0418a932905fe0fe40e181d5138a1be435486c7196e22742258a1128aa097c88986e30b910c161e893c103a60fe4182858d0cb9118e1898a4682471044091439d8cba1684065853482470e7403880130ec2004c038839d08c6048c1e8858d028a2d5c0948c4f0de219145bf93ae972307542d04b7fa1d62d6e37c90d503160ce49d34b5792be24848d789548ec30f449e0876121ba0c1c35783f9275a0754068465d8cba21f21cec01300e2048c231839c8daf43ac566439d8b1a05141ce844b02523b2c37485c888c70f449e081d3252a0c042c6865d0b41048e009807102370f448d9846306560e3c98893b3233e0c0408d40718246184c038812316be180436b400f801e51fa3f4c00f0fd10476007811c96a7003c6ec42db801e0b6a5a6c00f27a52d2e0078dc2968f003ca1c4b43801e468a583c00f23fd2b66007918a959b003c6e24303801e0c0a565c00f1b951ed600787b48b6f003c2db4a8b801e343a3f0c00f0fc129fe007921e8017003c0054a79801e3cfa188c00f062129a60078e9e948f003c8fb4a1f801e42aa4f1c00f28d1274600793d485fb003c17e49cd801e42224e4c00f24a927160078fe892d7003c84b495d801e40f24a7c00f1c65242e0078db4920f003c7104901801e) (ReplayFast.packedGroup 6 0x4c0ac824706750f26a5891da86774d8c1e893c10d86465c9d785df235243540c5879723e5091e08d807102b20f447a9866f1c46452c543415982b201c408d824706760f2426285e1110a06822f0c013023617845418a29064a4c7232dc6c3232d1786361889d132a483448944c58676004c361811b00e222740ac84c5125a068473b87d910f21e8444744c58676046c0ac8013048e0f24361889d0bc2196c26291210a7a37d451344c59242131413a465b92622dc454045e192262dc44e343c980261b0c08d8071196e465c1e48669290a29e437143c98d86227433494850792178432d8b450f422d9a32dc3250a7a4484a15895a8bc329f43d08a888793244c4e389c3160e273a19dd0d7159d091e00986c3023601c444e8159048e04ac8cb833b0bc20f246fa89c7134a15f486943c9932a288c51487a1079117864da8a0f262a29b219dc7a703430f4c0d0924682b32b4c0ac8a2b0246272c190811b00261b0c37891970c962de45a4826f297e0edc3378b770fa613045b6415980e22b4c08d80130d8632dc8cb8b6316922de40958957160e2db2095c86d0d8632dc0e9813d16ae0cea091c01326a6046a038c0130256046c3618071024622740ac87611466163e09383448247004c095811b0d8621b4091877d12e6465c0ac8b0920b207245c28b5116d6064c5ba853d0982165c0bc93870b1e0554546458f86564d9c0ae8031099e37b45088ef882b3220c0e483e5076e435c8a5866f16c9048e038858f002604ac56d82c913a6046c3618b7502462e143d08cb716a1048e0098adb1612046c36181590dba048a2c7c12b0236435c8a58acf16ca1fac5b0412b82560d642c786e70026046c36180710bc21b0c44e8ad50cb615f498a89d28cb74c544e345e1913a0d6400f85e10e56196a2c7c12b06b2163c373c95f12a65214373458f8236004c43686c3027a1f5441c8b4d00e232dc2b0855d27e215c40bc801f06b2196c2c785e08cb7521c5b5458f8b1e48c432d8b04825704ac5a1801302361b0c0388769003e15c43e386dd0e6e4cc43a047c7951a15f45404769958a01c408d80130d86227436e87c70df219c43b447c787b61da63b485710e82415444d47418f5e21f2395c58f1bea3e3c519458f9f1e274a0acc66b0c821d0400ac72b002a0602095cb430236004c361813d196e20a42b8858f003e2be436e81590df219c45bf411b802604ac08d86d78b1221da2e2c391084f162487942c982fa2dd20e5c41b023e4e8208dc07102562bfc08d81cb1466049c7088345151a3d4c3b041cb8dca1a7436582c922422b3c8fd81ca85930f9c514411b8592046c56d812b11360e0c5468427076e0e3c095889b0dad109e1b28b6a859304ac03886e50d3617140fc94452909046e08d812a845719ec37c412b96060b24095822b21e6251c2138a15071a384453844279606239c115c12b1459072ea4286e482572c0c09590f3059208ac213893d0f8e28c4093838d039524f61648b03127a04ac11584270f8e43cc1c6860503920f9469c83b72262195c340850f0b4234f433d8abd132a38444d247c79606239c0954427a1e6254c4aa853d11ce2484302838d12b24924498422b82562c0c49e82c912ae2d8c5b681c90a7a239c515812706820f949528592825704ac57f822b170e28c43e38b68845724f40958aff0456109c56a4aff85922d0a095c24300260b2449e86c30de22d0c0958e2315fe1b9456286470d361b1c3658fa716cd04ae0e483e51a720edc4e991b3025605e49a74ac5951a435c540493d927a2b141648b4f142a4afc8824b4f9606239c516893d96060b245a788e721e624f41c68b7b17060ee437e4b83a41a28125bdca0f14da4a6c6fe493da1e624f44a9838d22d224c25b9c4210ab92d3e1648b43169e2b6c5b58b7516e314f48904b4f8dca1a74365863122422b3a5a1c95f21ae254a57fc6e50d96521457f89c6960f05f404b4b0380262c0c2c48fab16112c0e00985890ae22c0c58385710457004c36186e916d6072469c89d321ba1bc45a8864704562e12583c57105925232581c7a3170d2c06010837695ff0bb49be921107c52bf617d830901a12be63748a8c950b1fa437c42db8dba3e9a164c2db135a0b224dcc55d0a82201a4aecd1f12ba3e840b48ee892bb347c6a048e99bd23c1414e8f1c87df0fbc5a544d981fa27321e1c3c309b2135c26a8e3e89b3420426d8e428787391484784d921050e761e994ed13990b2600982db05920f0c09a839c91971be416c83f8873b074c1ce887f8f4e029c06889cd060246a21e1c6c307861bc2403c19103650f0e0e99043035e13dc8098560870f15742b185410a7e064440342c985b6004c1c390eb05910e760c881b08677410c2b0925101962dfa164c2c90d861bc432a81d3073a04d409d833b032215540d891650b410cee3d382b10de241f40e9948f0d7a21fc19d922307a60f0a43fc7a70562074c90192230dee0f0e0d891df23510b2609e82c9073b41f45bf438780260b6c1e183870f4e074c1ce83f90cbb0f544774387a1d60e1a1e1c7a707a60bf48d44387870e1b0c32e83a10f4e06a41e1465d83a61b0c82181af015641042b0948120290e1e3d381d30d861bc409e90431f7a0abc4e683f885b70b6c009838712e61b0c2c4865d16f62da45b9857510522d3c51891fd1196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec59240b38426180c2c58b3923d61d84588860f166a376c0598b1c8ec3084c2c58603167a21c4291934b1a7a22bc33d83930ec1084e4a5860f160a2cd41098b1d0fef10a4a3742138b1247ac059c7f716ae3c6a02acfc510c2110c3279005276201540078213016603bc8af91188dcf1b9c655852924d520de67f883726f92db68a680b30a561682170c2e116cf0b8c37c4b4583f23d82567ca830dc92a9e1789162954b2d9c2b14a818122023415c4a0988ae2b3a223c32d106110de35c832f065a175421b8447006520c635a8e811b6e1be23e1c53d24110c0e181869885ab4d045b642258f86089416a90c1200a112448347678f2e0eca366c72906a119be374866f1c4615f455241f1a33a07c421d852312e614fc2d08f3b0c4919be71186e90dc2510c3748e230cde16142be8a810dca17f4541466f94121ba42be8e2314ea16142be8935150207245a288310d9a1b941f2841b0d3a2a0c1db949727f20fa43378a9f023e195c1618aa70b26164426181a3289e05ec3b34a098dd2388c37094430dd215c4711857d0b0a0f246e88a811412429408f92cc9ba31ba42b883c91c4615f42b88a090d9a518c9664dcfa1fe1f6c0fc93689b9707e408f8fc49b8f10e44834dc5827604d418840c1a59e253c0604d41a01e47124cac99502852bfe185864d0f692486094812d124117864ed845f13c10dfe2f0837e844f087c11347b5856a0aec864947485ab38b43da82d50d72088a55bc6e10c312ad655c8ab5156e01bc55047298d761ca2480c02715fd05663258158873b0f441ce47e581221f92290c0e70a4103960728d40844f24043ea8226958b1f545624dc38a52515a6dbc3a529650dc61b8913a9b6b14fca334acb8aaa2b2a534c6bb14d11d0e01b87428fc31b143f04d9986523bc2503c029140d236e02088da91ef00f447b40e381c645820e6c0e3039935b632394e29ab3256474a4455859e11526a0c50528ed1ed63e187b493a34f044e8406f8d9e01ba098c57f0262127269ac25b231134c602d84a49a4f472c95090e899371cac183838f0f52085c3038d03094a07b61c787a9027e1cac18381ed193524063ea890098bb1acc62e4d1fa13a41bc0e68fc89a1f08ec0fb4d0380a60134915826a99370c1c19d838f042e20ac09f8c9b245602d407583fa99e7194c10b87a9233e0cb468184a5015e0aec67982b89a0715fc41f8cf385f60a520f6c2170eb207b464d4b7b8d760d245bd4c9ba33e085c135927b01021eec06591d898db42cc837867f2169314e205845380b6114a61dc7b3035d24f636d893c9183155c4604b778bfe2dda5c8c6bd0816155c96a4b49969239825c1ce23288524f62db893c96e7083c10e834d16e52dfe120836b06f12df610e805b06ad2deea33872896f31f5454384352a1d2dde30386658cca004a5b8c7fb11ba0d5a394c32d0ff61ca4483488787b2221a5b6d09916292da61c786bb0a8214fc0b94b6788361b325a4c44108661fec2108e748d9b1b9434d86cb0d9a170c5504a7984762d22416c3d925b9089e09e882d0ac2089c53c4b618caa497a156c9cb055a47725adc38f169d2d5e87491cb0a8215725a7c6db10812d3602984a4969309fc0fb45838afa160c5d74b458afa2a8252ac57d14a92a9e2be8aa6968743541d94b0385824aaa4dac64d136a3a6a57fc02f0032274413d80d095f3384c6fc8cf31ebd2b662d58e72951f2a3c3714ad595061b8a547c69d0d9a1b249ec8a8f26062ad2541c6c915052b4ea3d8acf82960d42562c13d2a1e0d4455ec4410866241a543ca89043a083c5434a89869e0d5c09c8906950f008c48383508ccf039c3334305865a0c12541c6cb0d9a2a8a518c099146129f64da82b4856f03ac15b4a79842a1082538c6db07a22d6c9d74a6d88720cb43fd4a3182520002516c64f24bd28ae0a28000945320548334a278d961b245284a23a2ca06c250ac4cb0141283e3648b94939f35dc0a142fd85fa41ea4e5c05500b206d24e3c6dd070208f4115467187b619c493042118a8208424e1c21f29391376183918884230884108803287ef0fdc26e85a08f7b19443de49b5a61e0ada4d2c52d01a10ed636e93831a9e0ed24cad1271aed256e2be8583175125662c1857d1755255e219890a879b0f34a324955803202da4a9cdc72921251ea00863a86d70dac1be493d88421af2498c203121d244e0be90da91cf01342b048a787b603421b5c32906d6056c08583508ff704fc3fd489b9eca1572447c5830afa28fa442c815114d220e0948f72908b10bc5c880d090534db43ec45b1888216c23e3c1370f8d1fee09b80328fd707541c4831307e50ed619883d7070220540ad83b5005a4a1a3ecc42f10f91f4e33c80d086f70f5c1bd47c791ba51123cac1d522911da608681428ec3419484a472b86560e3c8cf46e78a5216822f0c7d516990f2609e87d50791131605881b087932d342ae4387870e02c44dc433b871e1ea2164c1d30f4e2b62123cf3d1b4205947e141f3908a337a095c1f30525048e96983808237398c00740158cd6190400a40138236184c08d801300e204ac091833a83430f4436e83c9248d056618c91328257056456d889b00e2046c00986c30342227454689d3064a04ac4af82c90d86465c3fd412b82b22b6c08d807100261b0c44e8b7d02561e520acc0710236) (ReplayFast.packedGroup 6 0x1b141a585e50c7e0fd433ac795112117ae2ac87ed0fea4b9c47445c5884e002a12bc48d0906394211fc4811a5908560f6800b042a0db412b82370c320d3c1968357027e51143df800d0d6a1aec87f925f0c8e08fc1358ff9163a106431385fa847f1e5411f4257842a002c10f836b0c321efc5b4855b0016087c36285eb2a1a0d2c33a42158b8a002a0f6c215069e1ad40f6944504ae210210ac00b03da1b1410a866904ae087410794b516d2003439589410aba0d2c37a840a928308542cd94468ecb2ad46b3472b842a19a400581ed04ae2da4a23859b0ab5123e4f28941091d1ca63b2851e842b07b4005872b00ba2ce412b821503da2ce412b800b0e56017459a872916c12ce639585d300161cac0f6805d166a47ac1b54b358ab251341a88257120e10d492f84390ca91cae00581ed0e56156c3348b6904af355412b472b8016087c2c485eb2a1a0d2c36286190ceb2a5c571436b8c32092c1b545eb8b3e453a247cd651a59085610a8439001907b60f6800a86771e44159400d920e0cea005c00b071e00341ab919329a10036130800b801a1b148cb800b071e003424785eb288a0c143958b35046e18622f5c38f001a087c10e820f042e17ac33a80128e8b40840b48f0e8bd7112c22884090c8a33a401785bb0c7a0b7c2f54675891e19d423a838f071519d6005838f07f6167c247847504271d1410944a59ad611f46b4448f80160e3c00685b5091e0d3c87f835704d61ad425285ed0bd200740298675054a48cc16946758c8e430a247c00d0bfe0e3c10e820f042e19d424780128ceb16d422584510812191475b802f0cea17ae14681431fe5123e2478217041e0874302858d001a002c1c7820b242a16d436285e70bd618fc4e7941107e9123e006838f0fda1e5429a400b871e003418a8313060e096ca2283050e560d3c87f8357046e1ad435c8ff9094a007459c800b0c323c041ce848e80171efc302858d0026082c127800a967348546d2863e847f08fc0684b358c0a24fa58ed2150bce18fa573c237129e0282571c38b00252ad680d8483203d097616f828c801b003412e8ab5288e0e3c566d19306ad2ad612e8305288a00341c783150c0224fa4bac05b139d21c66b190070906400a3b0c05b08a10976006876104ba53748124761871e1d82433c1d513891d86433800d0d8a1d84631860d0c02087492f864b0932112c0a1802f08e6082c0094867801a184c2c6477b8ef635bc2408d6a8ef71214246902a87ef2b346b843ef9ae240b42419030801b00341c7826112e902ce3bd8866801b0e3c006944522121efc35a832d10e2163405985ff127e0fbc1fb40b38f7e0e3c474400d87be0cf4006821f156a02ca56fc02f003a050a569c4a506ad003600686e108222ad45bb945115a92b36814847f20592ad63708b770c311d8669383290ec1002e00594fa86d70ca436f837906521b7c1b54a9b93ce3e044fd4a978bd6364a50fc475041527266c2847b1b0d25d61ab804d0949250e23e8d2c9283122423f8f4a927f3de41fa49199c3a120c70c49158af62362366d23d010204fc1ab438ba4020e2c96d8d94886b156421a86cc8e532da42ad855d086a04dc39481728f8b076c09294ca891f166c9ce433b8ff60d42006c00d0ae210441c890f2801b003419d883c87fb2ec40aa8a9c86770e3c19d438388be145c211848e8677003419d8b5b0cd21efa19dc58d0c32087c3fa84a5003a016c026847304270ff4842400d917e00341c88a1f0f8a1814307833b04263e045eb89eb119e2b9a109c6d50722084c3df8acd143e0cec8ab860f0c0a003469383831f022ad21c1c1551e3a3e04752894104de2462006ca1f0f8a003456f83910c0a0cec5d588cf13b500363e283910426349c36a8391143e084c30287bf06762b348ab838302aa3c74006893f04de24521c1c06f152d003650f83910daa084c3df8acd15a627241fd838329ce096c5a6800c917f183c00947c5917e1f144bf91f517a51f161c882130daa287c75289390f8a250c0aa86d3159a0c949b948bf8722084c69386d5143e25d454d8baf117e2b8c0aa8acd15a63b7c0be8bb8907b2dac4af90fd16bd1f1e13789e68b5325dc5728bbb113e44821c5d2b708f6363a1c1d39d0b520fea059ca2f01660e0c1c54761869e0d4402c90f48707185c1c783828e4f0b6433d438397c624241c18ac102aa349c393832b1fe64ecc07b910e8e4f264457a8bf102fa282476f470782aa1d822d4cff306ae2b4c8d885a887fb365c23f908c871702cc1fe883d0ae20e2c38343fd816621c41c783fc8b97016c6f1802f02850ff648485cb0fc2497c1fe861919362da432a855d0ab610d43e3872687fb17442e783fd069d1f864c88bcb21fa2f8a393cac117c6349c9fe45cb921216342e59445289a1c9c2aa81370fc2497c2e886188b9716340f68a0112121b145608be31a4e1bc40aa85cb11d32d3c30c45cb8ba2173c2e5834f21fe0d5c1968293027e48644744b1188ea1062395cd3106ad0cee183833b0e56085c68184a4960b10a42a486a10b8521c61c8887121e50e2e1c886ed0d6a0d443598f010716156c09b925f0ba61efc0f6820f16e210d432a494b88be11d479848718b12084c3df83910daa21023b0cf391e6a19fc791421387225114a2683290db23664085943481672cfc30b80b3160a)) (q (ReplayFast.packedGroup 6 0x380270cc2550715384e33985b50db6191c303825303e535161ee86f89a1334247468d4502c23bba006c00d0bfe00344e18ace830f4ec4029818725c613e21afc03b06bd38060be8e009a0710e43fd4b778d8a259632186f090af383c74e42098d8a08241aa47f18816215a104c6bb0d6a49d4a5e41ed851a19dc3e0400d801a18045bb820903da0ca436289650fcb1b747d791271ca91f7e2df91728fbb389c3f287df0fba4c143f849658496340a3d7c42308522592104c00d0c822ddc338866b1002340c3d782089a0752745bbc00d071e20e43374a8f802a132c681400d96ee07b454783290dba36740068e131c32092ca524e198dba449c55e400d951e07b46ce86dd0652384c107821d001a009c55ec24b1f11003619486c5157a00bc0064d9d96ee3672709d49d151d382e36e83db047a0de26cec6e90dc2452c6ac440d881a16fa5b9c6cb0d922f5a55ec6dd05621af4a528239084128a636e938707ae28a2547c1ed071e1b143378b731aaa0cac87f8a8f1b3a2a1a547c1ed16e643fc1078ff31aaa2a3c55e8b73065607b41c7866f1fe61b1456f8e0b159d36767038ace951f2dcc19581ed21fe083c6aa821d1fe61b843628a8f026e36dc49e8618962315645884a8f96e607b41c7866f1fe6384c19586c515be382c5474b73871e19bc56ace21159d10cea4486f883db38641c783850cde1b1470e81ed0ae20f242198d5506562dcc3eb876705162af66db88dd8b0a004a219c5710cde2b3c36d86730b6a4fe46a386070bf631746ce423b8faa0dfc09e8433157a23741aa41ed870a38641c7866f1c4a2b541958d550d8a1b6c2da825f047607b435e4e3396b61862712c385071e3892715c19127e138963378ad51c431b6c33985b527f20f746a382dd0bf648944074e1d870a384e1c787ed0cdd000e32286db0ce6384c0014e1b8a524b1a70cc38517071b845c186e89c2753841694dc99aaa04e409982b1069a0cac36286db0ce63724209825325ad382e36d85b522e5381e2dd86db0ce6104c12592d69c0b45a44f84dff88760dfa2a8d2590aa210ac5cd41f58ece07d4683c79726cd1196716813f03da11923cfce691a0e12243cf4d9d8ab6226c6ce4ae7970a2d442608b7483ef16bc0fb8ae69bf32cfc9aa89c084c7098c93b4de98b7229e26eecbc317b23a944c54dd99796279c5728a9d17c22c7a6ebc1c91239352604c82a29a5335240b881671a5135266a481691de537561978b709ba3251437e8ac89b933554011823b8b6a08ea2c1c5830d1508ee11d903a9b8f2fec67f8b369a5f3d047a4847f1a5d2dc63368057100d095e12b8cfc8cd3465423980310cd101fe03f84ab16e2524a03fc07f095a43b46dec1d70b4136de09f8b5a9b4304fc4f145cb8b12172a6ccc4491b8d223644683529b2f2e7c5fd89fb27c62cda6cac6e315ba2c4c54891691731363e578826f13f5361e30a858c9ad735ac56e487390e63bd2511c59f1445361653d89c104662ca2336c32f0cda06449ee4d6f979a45045f24d6b96262a444ec8be1174535a67568f7b17f92bfe3008afe8f8f2f2c3e38ae495ff085c57f4d65843e08da3a8c5bb0ea2250257fc61515fd19a62dd86689a6b0b6418d4c9b993612042468db2993736f424290bc96fb2df464d8bc29a634d142a74d21a4622eec0be89769a071ac43344ce9a7e62f2a66fd1c5246e2ff264dc42308522e7a5bec42508522e4a5b8cd3d21e209ac303824496d3148c322850096b710845a44b4f958605545f24b4d9e2212146904b3d8b0a1b8a59cc3c3159b1a544b44ab5a152368424190a2948f11d4566469595ba2e6c7328b128bd71b1434a927b01e6032c2f5466d8656241c3a88ab48cd319043368636871f19a41c747bf9cfa47145fe438f871e1efc3ca8a46966b25dc57289e717262eec1fe809902fa377a58ed3450a95291e4e68a46959b133420c4a899512280a55ac6b91282241a382ca0113222f2c3828ba2948f291c1fa4a9b979a264c8fa8bf295132e945e68705132527966ac87f493ab2b0c4c98bf324ba2bda4a0c4c91d6d23a62dd863e8d9b1b345d14879931e2f248fa8bee90172e945fd8bff1bb62f323facbef24b22f22395cbcd260a2fea366cbcb17fa376c5fc4695a47a020402683568bd70acc15d86472a4117a6049808d078621e22f2c4250852275212bc2571cad17162d080fb0d2a14d2277c98b17d647d45e144358b0216144bb4391901616044f342ad805e114212dd4dd1599002e005825b055a0e4469a83910f4e074c54490ff069e1aec35c8fc1244606c427b84ef0c0a2c42156c00b04b60e4421a918903a60d5c1569042886b002c09c825b072234d41c8918903a643fc1a78fc123be488c0d8425b84b6002c362838f03a61e9c8c4858d027a543c0da8b7d0de210d48ef43fb9eae48b4699436d953628021b5cd8d20ee120c83942c99be2372470f425b871e0b24005c38f001508ce0aa8db8842b4a0411982c120f107b635d853f0ff60d52005c00b03da1b3418980f107f507b636281ed232e07b4005821516fa171412d8e2d288a0d3c87f83570f7e0cb4536894f0c320dac1b6904f04d50db630c8ff9101d0dae323830719be17a4135425b801607b410a85c50bd6087c1b587bf16d2157410a8b7d001607b42e2821f06d61efc107800d08122da430c825b06da) (q (ReplayFast.packedGroup 6 0x143c1db81be860b00341c98015021204f41c78385239652841a486c504be09941298269023e04dc0c781f5060a4ae2223c893170d10764e0894d14f62cfc5898b29166202640aa84c11bd90c160c5854c850f30045d28bf3169e130469741bfa19a0c120c7c18f2816184437885cf08ea1fd40df8b09170a0a1c56d41bf8fea13840df8d8504660bb45d68694837f0a448ab80cb1a7a380429a82ed091e1e7c6c581651391042600a825f214e06fc08487a5088e0d52084c385037e183430a801304d20e4c006810916fa0c8e225858d08223b2c6d4816102ba3d12084c25f214e04241bf8e2d1c5504261c281bf0c1a1854009825f214e0054134825304ca0e4c006838f0d8a36b435d832d106238c42ae856102ba25cc6318475109a1a246c2859b1a1208cc6758af9097e33c40e4891903b6049424181091fa908ce49d891d04662602112d0e522ae1be20f6cbeb13162bc47b88aba837f0e3c00683850726005412f90a703da0d5435a832f037e0c8c0c89107035e070c20e868b288613446ac82250c5a2e4c2bb8b988c5b16941f28ead0772355c57a441d89de089420e8b131652144e9828b1e89df2e943958be4883b089467483e5076e1be432b868122b63dec7ef84d5298e1b3c6ca422597862e7c5f58bf9268a439a0dfc25f06aa1aec1c98225037e1862191c25f03da0d54196831d0d76429c00a8265070a0e4c006838f10620acc19186510c3239d465584331bba0824a218d5924521b4428791c70d02227c9a28659176d082667485a71ef6531c6ab89691726220c6ca41ed84be429c00a8269070a0e4c006838f0d8a08241aa832f03da1bc40c893dd0caa173c0d7801d0c2211cc2c6859d04162c245c28adb13a60a1e5f08a8c849303343e488750ffa2424486867b0491082612f8355065e1ad4853801504d209941c28393001a0e3c0ae841d041218441438d3d08cb0f74115441d8d8a1bc432a85cf10b5005600a864724bd10661ee8a84850f16342088e6e804735943088d0322290056129825f0d8a00546aa832b214e0a1c3978fd302660ac481d8023083210743b784650cd64902232c3930656097c7e9800d071e202c70e883713b227fc23289e688331b148cb839304be0054853832b050e3554129872f02660ac481d802316ee1b1420c861888cb376c4fd44198d661bc420c86f507591066144862d085e21f4255849f08310a1e12f8015214e0cac1c9800d071e1b143b3828b050e119456f828d232e13bc4054465a14e0cac6aa86c508c90a1e12f8015214e0cac1c9800d071e1ac41438adf051a13bc405866b0c82132c31b44ef9c3a0e8c1db8797075d0e8e67f83059bae0f92146cd650c224b52143c0150656097c85387670516355436287fb0112465c1c981759b6e1862044c4391ac90056134826504be0e141c9800d071e1b14044801502ea0a1c1a4813d027204cc20e8619002a472c4058e3d051a1af42de83a30562023467787fc851b047c00a880b0a6e43ec018802b0ede033c47486570cee0a342b887d8851b38749be854b13cd0a1e044817504be0d54134823b065a033c35c801d050e132c31f4287803a005c33b84770996375453480a301a1033e146911d019d08ee401866c83db089c11d861882eb0e3c006838507261b14044801503da047c27087f529420d240ba826904ca097c8e58287060a2b7c87d8e3d0d7a33bc1d1d11d07461be2270c99315ee38945a0428783da097c1c291cb071e00341c9811f0fea52841348265050e389c6c2428783da04fc12f8e2d070a0e3c1a486c50112024415886bd08420a1c37886291a8907b61c986c5070a022400a81750c320e3c006826904ca097c1aa832f03da0826874843304123872219c68b153508260fb820903860f8468442bf8c5210ca104ccff1ba238144d941ed84be0d5435d81bfa6861f5a0bac6c51aca18442d7817506922e420bac5af04be190c1048d6481130e4c006826904a6099412f8385071e1b1435a83552396022400d801d027e04e4547811f00b608dc4058e3d03861fd400c818f00a6006c3638db90fea09b488e84ee8113097c35a8355070a472c1c9800d04d2094c132838f0d8a275409e813303da465c40580891c7a023c04687aa8113047c4058e3d0386186436386b10de606440d88eb5012a03bc06580d324520f740df87d9093e0b2c70e8e3f1b2a022413682bf0c7e12e427084df0a261e3c38583c502ea2c741fe4e3f91c226dc86589b29c7b07dc70ece1d166d07de1f28d39136e0ee44d941ed9aca18440fb92d527b610240f649d584be1ad41aa811f072600341c789d51c731f2442c88751cca23b24eac839071e00341c2839304be1ad41aa811f0fea52848e5826904ca27546dccd851b722d3c713ccef1a71275637a826d24be190c0068393071e0e1412f86b506aa047c3fa814b2942472c36382531c4e0c144ea828d1a7a13ba3fac9c1136e247473289f689df380417686870a1e48a415187f509de365426d8eac9c4f0e141c9925f0c86186412f86b506aa052ca50811f23961acc129800d071e2d6c14385871cc210bc2d0841b0386389c4ff8ead13f5389e7008d3913262bdc712ce6517e52756a2489d49c3b2cec5898ddb163d032631c80c90c7510763628d650c221072677ccef02ca36e2700cb13129a29ec5648b310132) (ReplayFast.packedGroup 6 0x10442258013263e294c21a4119897e1bcc247854d039204a49934109819e008c00a86c5084e04244368615002604640f683290dba1f94705876d238608e41948255294200341c7823301a2075c3d687c90ffa22c447e84250aa108ce36280c70a661fec205838a83db046408f80cf071e042430a8013001a0054213802304122b3421281ed03f2337a0f6c38f001a04244368015084e046408f87f51c72008c25f94a1027e033c30a80130f761aec35c890703da096c6fd84cd162216820f6c11f159a08248e586150c5a34f426681ed0ab6167c59c41ed9daa1564122826b0d2e0c5c6de4119819e042430a801500461b1408c83290297424c095c24b0fc904661c7800d021221b400a8427004612fc08c93190f4a1aec718855d02ba166c81c8259247a032c1ee8eb91c2a4de449d4119871e0034084886d002a109c01184bf06a6223435d86b51c6221342ae822502ba166c81c82670fe608cc06583dd1c29042600a8427019e00341c78109233e1ea435d832d023e38e45a486188213008c0678b6080ff0e3c1a9888d065a01fc30c40cf8c1a008c0678015213e047c006860f021213bc3088410819f441c306860f00460054006838f019e047c09b813f1c720c443088f9b0d7629b45238906819f087c3078015001a0e3c3628353200a223435d86b5099e3664095855d0b360922011c14b0652033c1a5832f0046050c02981ed02320c2417d864705721ad41c78418851b10cc9758b3883db052c0678015071e0ca4197802302860134504805315be0a3436286b90d6a25d408f90e9001a1ef430b90f308ea216a067c14b002a1ea40118329019e087c0f6861721e611d413081758896216a067c01506ad008e00a8427004502266af913080471b1450e8089071e00340a5811f1c720cb4011850b02e90226006814b065a1ad435d8015071e1ea428580cf01120d5c0fc8e75002615842738d968113022450a414b802a1e9408f87ab15be0a34229814b0dba20f430b90f308ea470c1be825510b720dc009483d802a00346ee89e5285a47120a5c7a50f562b7c1468453002a467c0a594a1023e00341c791cb0f7a185c879847500261eec13088378b320e2a3decddd166a18fc56647ab802a109c3d587a5002a467c3dd81f9041e196c1c7800d023e38e46db80131b2e461456647bb802a0d3a3d5c0151f351e9600a8350870737748e28d5910f107b698c838f001a20e41c181ed08651e7e6be8d068f3b0f940fb94488637279c5c9809912ed092606380cd06360922397ce031cfe000221ac977130e262c21a941287fb2c745dd83fd17622f2444f86cf0ad913be58e8bbb17962e4c9f48bc8888f13bc22382868e572a745d8916915c91c1653d8b3b15920b5459f86d115b11bce54e8bcb13ce2f8457246cd965249b458f4695a52e4a62131c83104c519b61228f2516cd18fe9a293368c5b10942a88f7b132115460e480991bc233b470b81690ab2387a2a6c383039215343828bbb17262b9444f89128a9b04a400087f501321a5225fc94d16262ca45648b31160e2cfa247c91d1322263c9aa898a8767264c0e48a88870727044a68b1314622c7a104c98b166e2fac7328af083db07dc0c7c1c9127626048b48944821330045d28be513262fcc5838af6802b063c4368209070a04240f68393031e0d24402811f002a0034362880b07061e440d486f105560ecc1b6c287088e510c6ac92290da21694287939f06d9111e36685a71ad2531c2a88d57172510769a28f74870704240c782650f7609b41c98209069207b4402811f002a0034143838310150db65f88af5113e39ca143cbc317b215dc99a8bc28413063c36292b283db063c084826904ca097c1c981ed0412183430a864d0026163415d879d050d0826006839303da04241b6880b071e2b7c2298619002a0d241348385083a1e7423b84b71bba15c4104838304da1d9a20ec00d072607b41b68015031e09943dd826d101637741c1c6cd1ad2507432c94c686db00341c981ed031e042413482650c221ef42c684110f3a0a1c41e41ed831e21b41b68109031e09942c3838303da1eea1c1c7910f3a16820f6c38f070a0db4308800d002a0e4c084813f031e047c136809116b609fc13c84e103da3984359846483db106c0f68b37167e509c59d41ed9ad207b21b6c18f072607d636292b30c31063e0c7860d0c2a004c084801504d2094c132825f072600340fa844b16fa163420890291b523ffc837836d032604e43a18e4f22ca287a1b6cb7d2942444c1b641f5870a063c30686150212472c006801507260d24134825304ca097c1c786c5027a318ca50801303ea27044a68b3714f62c4c5948099084a15ec0aa8df10ab237aa0fac013070652840fa8d07083a03f4503441d838603dc81b83e4870707b46b58f631156169c5fe428795be4454239820a831f063c1c281092396003400a8393069209a4132838f0d8a1bc432a85cf0c2216342088305050e2cec5898b2916120e0c58f4305882216345d28b87179a2d3ca204287850e27644ff89f113a60e0c4f3428785da2b5c69283e301ee40dc0fb41bf96822cdc6fc8b3a831f0054362940b0c221b1437885cf070a0054084813d06921b141c7800d0726097c132825304d2047c8e581372942063c683803108e6133c20e8447050e0c143cb820b075e)))) (q (q (ReplayFast.packedGroup 6 0x8c71c417580221b6c006838f06aa047c09b813f1c7216dc95c4173871e0034008838500fe04e4362817302ea181c6ee801308221f847c085a8837f181c2c641758d8a00441c2838f001a01fc09c8355023e1b6c71682231c7213842db893d0d7a4ae40188d0f0aae09e41ee93f90cae181c009846f04d2499c10541738db6191c2da8773261504e6710818f097d01fe2ff8010802b16247c2401180fe0e4c09c8ff321fe083c19588bd1aaa005436294190daa0a34888810d02e629fc3b788fb002213ea09cc07f072605d409c83290db24f5c7b68133157904e600a817500fe0e4c307861721e611d4009925f037e04e4099859b0b32064489281b1010213dc1c5421d8b3607de0c881ae82eb0a340ba807f07260ca430786c50fca092c7b6417580fe0a340ba86d5072643cc30b860f002a1b142cc81bf0b96265456f80530c4906fe03f839321e605742cd81bf04c240e20dfd18300fd05d603f8393084d04ae47d84fc80ff00543628cb700fd033e44b8ff280ff005436290dd00fe04ac067800d051a00541c781eb166e2fdc5fd89fb17f216ac176865907c64fd4310412b802a1b1486e81bf051a01fc195879f019e06fc1c7800d051a01fc85381f902ea0cac853911102f207dc1a9812a83ef264c5e68129109104ae195911102f21f6c136812b2472261c7528bd4837f033c0df821d00fe35541078e32837f01fc00a80cf03ee429a095cbc9179616ac5e48bcd27922f2a03fc22700fe0054146812b042e20fc1328cf282571b140df8329293a0a344e18385025506fe006828d002a1df4113838f0562033c08f8249037e3764163868b1add0b1e1638af3136e4d5457a42c7a68a152c42194431a823562158c00d002a01fc146838f10060b1c158835703f21efc12442c7843e193c21b8354856336b400a807f0bba0034146877d071e0cbc0c881af03861e740df428d8fda0052113c01500fe1df41138dff0c31096e325866b10022694181407f802a1df403f423b84b62cda119c317058d01fe00a86c521ba01fa0faca9d1a422c7a0bacec7166d01fe00681f503f2087c1c181f502ea01fc19486dd227a04dc55e41f5a93a01fe006838f003e033c00a807f043a18642c381f5233901fe0678175002a01fc0fbc13f0c3207d621d858703e22db45b441758d8a05d486e801482eb05d41c78385002a003400f864b1c3619ac3258d870dcd007e0c7801f0d99063e0c7879c82eb00549b180150d8a05d40f6c5871e2607c20bac619019f28b400a4023811e023406387c903ae15a200fc94d02522c7a00ac01f0046005406790ff043e0cac6aa8a8710461b1430b82610daa104c0ba90f2803f003400a80cf0656467c87f821f1fe6047c01188230d8a07b434686f1050e195400f8571213610420f6c023019e0cac00a919f21fe28a47f9800d043e047c411838f107238741fe88430d160bb4a178dce819f07dc00a838f019e1c9410b919f04761aec35a832d03da185c2f5866d04d60bec23241ed8046005406787a9233e0cb410b882b04761c940fb800d03ea184408f8831088e07b43458afd06760db20fac015019e08ec0fa40cf83ee1b14067823284b3031c040423383ee005436282330652270c095949c84671b1401186f103ee00540068233043e087432a828d027a3fd40fc861508961044188858d209a337c12c428d86a24f7419781908467005401186c506ae0d3c415813902661ad4196866d03220a342cd859d04661f3430a844b0026464c50f4233871e00340fb8015004620ac1a786b50d8a0d5c09c813303220cb4336828d0b361c142ce8d270de219543088655232611d42e7820b04660c12146c6f1069606c211dc72515fd07de01186c5002a1bc4323823b026607dc1948faf049652720fbc023002a1b143788647047604cc09c811f0c86465c158800d071e0a341a786b5065a0644336834b0362070c2cd90f31c3a07dc405434b8096477c135428d802a008c00681f90696185c14694c7238a0a1a146c28d050d0d2e22580130c3243cc23a82610322288c1c5423b86a20d5c10e823a8563008c00a882b027a543c56287d5044e085c1a88e6316e1008e01180151fe643fc107821d0656467c683834b05621d9c36286d5139e18ac37842b186563554362813708420ac436a86bc86971b14011801521fe083c195919f1fe6341c8cb834b043a087c006838f0ed238741d783b306a70edc1d1434b8696005401190ff041e08746aa8b5a8697005401190ff043e0cac8cf820f1fe6341c36291970c310c465be85c8851b171c35085a50a9e2f2212dcaf107722aea124c249166d09666c78bf884932aec5fc8af117c227ea119cb8113a64f9c5c241ed9186240c4588ddb11f9052e31e86370cee48fa08cc6dd1f65042648487c910b21ff4458885511d9033e307940c8047046436a801521e6033c30b80130212112c01184750d8a16640a58995009a0e2a0a5c119002a185c8798599019e004c084844b08ea50f41c541198212033c01180150d8a046419486dd0fca08e40a58adf0fbd052e36281190652005401180cf029504660068109019e008c00a838f0232047c6be8adf099e114c0f68217233e2b4c41880530e620acc174828c83db377425f8acd0c7e1bca08cc38f001a033c0848ddd004600543d484bf0de6046421986150b1a) (q (ReplayFast.packedGroup 6 0xe0e435895b1096223a1bfc55d1136156c73181408517170414543378b720cda1b6c5bb128101ae29f806a82ff021c0bf43578d8624f217ec0c705f90d56006917886a70c3c4da4337866e29e20d0c1a126250d4636e94ac80c3014c030434f832617ca1a5cda700490d2623f8cd6868f36241d0433b81de4594146801903210afe985880f0dde0afa197d4530dc90cb66b68019003a0c8c35c818b20ad0c8e26582bc86071b0c50e428b884a004a10fc38b0bd103362ff8611065a09cc131832f06761ba42b89055043e03343d9828a843f1b743608323089210e448588f1005a16cc5c8821f032207440d740cda20e1b743608323044a03340658303043e133423a86bb06660cd41a483468517441c36e86c1064608941a3830308ea133414586bb06660cd41a4cacb0ac10a2e36e86c10d7a0a2c809892708410d1e2b1855b02761aec1458420867709cc19686710dd215c482a8740865f1b8439c41858fa2061432b939a865b098c13986c10c1a0c8c19686e50d96283a196c6e50d3a1b2c364863112fa2ba44898bda86471b7419883d7138e2214010431787ae4984990822a86231b9436586c914a225f49928baa860b161c03f43038d6e37142b042e78aba226c97b42c7803204ec40342b192aa0e82146c1d31d690a2e11c93b8850f0e2435886b907a6382c11542858956524a113c5af044e540213cc2830ed509ce2ff8ace84c7190c9684249978e2ebc22f8b5c84770a7c72842278bce44343e0412382460eba111c0a525c1087e36e802101a20f6c4e3421d8ce64f7a10bd4e50271083e36e8a42841347948c6827283eb28448d285a083e70c4484241f18b6a07ca0dfcb9f17d613045fc418f87b20a241734173827218ea09fd0d526cd04e633b80d0826f190492b413387aa4b72067c58703e101fe21785a08047008c55486cf157d008e36886d317bd007e4f880991731004626c83f8801b004400f800d070a4002006c0110c0a1b1400f80110db60cac0118d5500fe2a2c35e8133027a00341c787f10a861dbc0678217093a17fc14b81930db62bf49d680d10f66034c05281b1056647b40df87d908220c4468f40cf8d8a007c19580110db61dbc0188d550c021bc49d68137043e381c0674137803e0cac00886db275a1b143788d550c0243fc2ff8dc9019f4d9c32a81a911f613ea03fc01f0656008c3b3807f1afa004436286db15be43ec35e85b51a0e09ec8cf82170b5a472c6aa85d7001a3f946298afd0f2e0344069860722be16342088d93062242b47ff8f451f2a42c48378509037a021c9658253205101fe3628011003e35541958023027e04dc49e8031041e37a43b3828b050a4dac2aa85570bfe1804378915f0caa23ec5b684fa8047033c00fc0110c0a007c00886df0652008c5bf401f802201fc2ff8023003e2de40068fe500060e3c09c8b3714f62ca45648b3f05aa0c949c44139802201fc2ff8023003e2de40068fe500060e3c30082490e5604e49a285a702e6063c4d98847155209bc543926d005e047c5618e3f03224e320c7cbe1064a475c4f8417382ba007c011800d10b22bb45378a870aee0554936802f1e6e047c10e401f80fe00447f2800d071e180400f80110db6057403f85ff1fca000c1c7818d001a08943008023049205cc20d950d023e1fd40c7894d14f62ca45648b31167e05f4462407f871e0044011800d00fe085c8cf87a90bfe0c7408f822703ea20ac14382230272169c3959345163a34c4353944308561b4c5cc41f58022008c03f838f0f52047c0068209047607d4572423b8bfe34c43038310844f19cca5b93f904fa0f72104c00d004601fc8cf838f002217fc3d4811f065a1b1437882091c72191c6db8013159a10940b9cf7b167e04e657a8aaf22d22f8a03fc38f00fe0042011c023070a04e43be80110bfe00341c786c50de20574789865302e63764131822704760cbc4018191043a201c61d84f709ea4b7433c82d70c0e09a4009841108520fec6368b4e847727ec11d8dc684c736b4113c38f001a04e401183850efa1b143788f1302e6194c6ec811f163a15c4208884309a21a2c69c852302eb070c2d041738d8a1bc409e837f079213dc2cd81b48273008c0088385001a04e48838173065e0d2410e83c90c0e09a40ba422396262ca4268851282e70e3c0068011070a008c3628139220e085c4028355023e04cc143817315162364458943f118505ce36d86bd0a8600ac209817327f2351c2fd41738cf223ba09cc38f00220e1403fc6010d8a1bc471085ff0ca9008e0118385002200341c786c50c0201fc7898fe5027237640c7894d1d4a2ca209ccfe50d8a3c4c1a38349001a2dec3eb87c90ffa2164484859b1d1501fe1c78011070a1804011834706920cb4006807f0272384c13181730c0e05d6188832282e70e14011832d068e0e3c00680110c0201fc09c8e1310620cbc87483490d761f5c73a85610b36004c20d92e715fa0acc72580cb07ba4fe432b811d02ea05cc4c99449169e0724779417596262cc41cf8b3e82e71a047bd8517174504765cf8bd917f247f45f540238022180412f800d02e60e147f2838f003e0e1400886db031a05cc7f28003044a01fc0ae800d071e181c0098175004604742b1855b1b421adc687411d80221b14222811d026e230208ec55d023a343c2104023922a) (ReplayFast.packedGroup 6 0x2f2408294bb06890c2e1468b3b001a299c1a1830b157e14e61dc82be86170c2c1a1c98f001a4834533430b861600345338321051a2cec1a191a111460d0215fc2bf07c90d0e1a18bfd0d622e821a1c343076e003453391a103f2518429c4343a4c20d0c3508677001a299c190890323560d040bc811f18751a860068a67131e46ac0be8bee868709b41a1800d14ce12f429cc30b0c8e0a349a88b3a86870e6c1a1452f814a0c421a1cbef22722f7a185c00d14ce0c2c5fb810523410c2e30689ff051a2cec5ff8cff076e0ee455f884f24c10afe0e1834280db01b45ef864d12e62f245d08539057e19ac5fe90e717dd0afe185864d12e61a642978529057d149e48080d103164a72060c6530a4e0fec060428d851a441c14686d117920c0c35046d18c764ad45ef46a197ee2ff45f7800d14ce169c3508abf280e2f7a146c00d14ce0a344c786a11c222afa366cbdf001a299c95a8bc8851b18ec4ff86a1157e1b343508abf063e074c6fe811f0c22410c0d7927b17be481c89b9039076e0a32366d31517ed1ac65f791fd17bd1a8648182fe8d3b18345fb463b801a299a304c609002516ce55a863b0b651a362e9844a8d17156481f467586b20554336815d0cb919b623c84748cbb1bac7a64447888e215a31fc01b293118ee246848521410fbe3bd83ee8c6f2b0c1808ab88c67539417f437787a60e2417f802702b60dda316c3311fc60bfa210c13b0841090e45f82428c5707e4312d0cf0dc909e632885af04f208da310c62116ca18948a58b6a8c4b18943078b628c4b170400946218bfe004a2fdc8711ac212342408d5c83c7078c76745f3a6da034212cc01704b107b636181ec8bd70b0468945e9836a06c408691588bab0c0433745cb811a024c27e41319ef639f420d81f902610af682b86b905791726101800d141916ee08f86908b7313ec8aa8c4a83d31ec40f444ed9cde39742dc84ed02da34722dcce5d1a023412123cd29048d16ce6cd84811b3d16a60b7848d02d239b22b4cd8120a211fc82645538ce607c22a8cfc91f9a11fc6a942ad80320ab22a7c76f0995153616b913088cb1b54232454b9d3235440b08efa8a8712640ad8019005e045c2ae84508a271b6437642f585ea11ca1e3c019066a0f1a220c2c108811446217826a86b7042c1ad4441824a344a03ec6c300fa144411c843708811446210800f095a157221bc6b3086d07ce20881f28a1700b400c822889ff3b0475d847b1d7913be04087f311cd06563978cf108f606547b781951c123a1215bc2b714f9139e13085d489c32e044ff8bff27c62e8215fcb8117be2f242b98ba08227044c37782be842301ac996821120c113664a784fc897f2f24097898e893b19cc1694135826a06d2223c0011c1e0a7c75542f58c5e0bd21bbc44706ed1246093891c891f05f453044498042449c0ad4447849e0fd2222c62f1b6911062ae84ad0ac110f609d93ef0ac110ee10194a6886f1adc35d8e54857f090436e81132a0619cc3038647242a317415f443580d6242c222813b0ac50c5e1988433062d10ae90a8f7f09fd0c4e1898bc4823317045ce842b023110ce19883d71f150a1e92383d30fd6271414380d0885f016411444198a66192c053926a86f71b74198837a858f02ac16343fd802e00ac228906c87070244945405f8156086403e84410276017a199c02d066608e47c4436d92ae278a13ec3010cde19144b983a307061ba4180866f0b8209f429188dc84fb396c00692cf04fa02c48e7836d03610e0e180866f0c8a25cc1c143fb815a10f21c1c6e9001a17041c1427d8f662bf413e88a087cf132401943c990fe0e821b6c10d207d0d261a48cdc86030e8c1b683b30746074c18091a9073a4a5405383a086db1ba41d1857106da0ece18381d30f4e46a494a865c86db074c8978301252a0cec1d0434386864412158d1c119f606ba146c265235102be14682b1032102a6141874b015e02a41b6808d11aa221c4e843a3801a0e140e583850746388c99290d715250e8e711950b12650aa678986a90d5e19141e8910f28e64eb437c85110c6623ec0ea812b09f20aa41fc439fa1be39821c9ced528e10e3e5a28071801a0334038838f21ae0f9c527438fa1ae25ea188c139114e4982038c00d00e1044e36e86730482181c0f8407180e2044c0e590d7146d044e006807129aa044c18892cd025e1b943658b88862328d473d8a368227248c2a9896080e300341c794d5084a072c08980cd0dc20c4403841cba9aa4b340e586e88623181c188438fa9aa044c06686e1084a01c43728607144d0dfe30a80128627191c0c24119884a2d62089c113071e0e24a22837f0d860f4c36e83930626161c1438845002e009c0a081190d7639d2143c3d30dba0e4c92383890cee08f41438b0087270e24120910b1ae6056a1bfc38f288a03347a983830dd1044e1c79445019a044c1c4831507a619c41f981d50b3618548ba849106fd044e1c78315071251140668145022624a430a801307a616141f9859b1d85044e1c79445028a0e4c1c486e1022618542c684111d8624c47fb4113871e0e4c18a8389288a033444783d30dba044c923892d07e6166c1128a110fba219a1c9c3891d3619d4783438f97060e3c06692cd023e1ba42b88aa4871f00341c2d3c70dc90c4e0668ab686030c4c18090e301a1))) (q (ReplayFast.packedGroup 6 0x46dc04e40219c52036c00284db004211e423d84892036359c130808104ce3f6400e9011053e027c6d2871d20461d8c1629516804338a426d80430836143c027808500420134049901d09f61004218800d0a8a009c00b8809028e04b4753404d9ace136c021803f1f4601344684021809e359c7148777004102160278d67202238a418684db0e321e0c3c48793013e424414b829b1fb2408c80581e71b460b7c147901d0c36131a027ce2901ae007402780851fb103960ad8f0e810b136c06d808504ce404404f871f0f1a42448118da52036141428d40d79c5200140408085896a128c810886320350136283896b204500fe002844f1ace0214787816702be4084753804d007d02162278d67000a470c753816d2042056c00c803f896a0202010c7131d1100160e7803f02863e8c00280e91c5200840cb819b1efa3a9c718804d07d500fe0e781930043008480c800502863e8c19582ef0772407c06980f301d2404471484db10be1c6c38f873f0f1a424481186f70ea6405a010c00502863e8c19582ef0772407c06983291ace03cc0748051202238a404280212042394c256901b00d214140a480e501ae3a9c0d6803f021e026c38a85c70f1e405c16284e081cb050c7d183291ace01440748e29004240840a484ad01e60014177833d06e20394787433da0223e8c80b83f323c505260028193032e066c7be8ea708ae15640a4432b837606e480b83711e1d00860a18fa3000a1ae435a8c9302ce0084787432980e6073a185c11502b5073e0a180050d721ad464980211f51050e00286b90d6a324c0788d670042166c3a2410f800a1ae435a86bb0196324c14b829b0756402a072c005021e03c40728fa2821f00140658d6706c60584753810f00b615640a18147039e0cac19483dc81cb057c75380d7801a043c34540c7880e12542374005800a359c0638047a0421d140b7833c800b03a40788e291f4600140c9819b032e0cfc753400581d238a41dc901f008e406426d8005203603cc80882ef10be1c7c3c690912046128c1284047800a125c80d400581d238a406390210772407c02390190cee0ee480f850501e23e8c0748e29018e408417780e50f121e1c8be871701ae3a9c185800508ce15941df430b81d238a407883431f45011e0788fa301d238a417783b9203e034c26d804301ca1e243c3917d0eea1c5c94187cf008e027478785451d4e064c76640c7897e406c31d8e29018e101480c83b9203e136c079901105de0f6c81190910f0e1c5c18543db80d20ee480f850509b60f6c0788fa301e6404404280e30e2a0c2a202c63b1c520ee480f8677018e12b407990110c7638a41dc901f097e406c17784151fb2027c38f878d212210148114415818e12b417785d30025031e31d8e29097e406c6b380c70772407c28282ef01a61cf474440c78c76359c71482ef061a031c065869d1f4622bc808878909a618ec71483b9203e135c80e841505de324c290902311a617e234ec1c306c519de26984d724ea40721a1c0d301ae0d0c04e463b81d203ac1b145c7876e0f8407183f310b9138637b902286c73e8c1b18d66897f324c24f8a9708e9113e03981c306c50d7e6b3835f1fb10c368cc8e8885df0ee480f847905de4084243848120323dfc80d42ef85de11e412882ef20460c347299018861b0ee480f850701a612246b380f301d24044714867f09b650c418542ef88f20ee480f80d30eca406c07980e901e201a4282847b202238a47d19019010a0bbc38b840520460b1418691bc880b03cc80880690772407c28280f11f4603a4714808505de101438a42ef80a20c2c26984d7203a1024177844d0ab23a9a185c09f04c23f62177c30b05de174c7ec440581c60f6e37b9016877f470c78743b981ea359c07c8fa306c73ea40b5833c86873a9c0c98197067f1e5c7be433da3863a9a186c1b703723df440a8f0e8617113c6f184d301ae3a9a146c6d51a8906ce0d9826d25e1088610d80cc811334d404441e5924225440938a24822f1b7406886bd047a0f6c08b81e483c722445424153a46a452c4b8410583c6345a022c66f167e2b041dc8af4801f1b34361830b15e6003c0068a6717de28748838bdf17fa2fdc29e85a728760b6c55f400f801a299c4ff828d167601144c7800f097e060c022898f051a072459d400f851a2cec4ff800f05da2ffc34e800d14ce0414a0f400f801a299c4ff828d167601144c7800f17ee0414995400f82a62e840068a671206193c22193cd061a07e411087ef001d0c360a98ba1001a299c4ff828d167601144c78fc5023e077e0e48183861a068a0a9c00d13fe0a3459d8045131e134c834810517ee184430684e0826309b41db933a80db169c09840458c762fbc1858af317be14f48fd806d051a2cec55f83bf00462fbc5ef853d0616064c47f88cd063e054c1a08591080a0cfc2c981df008a060a036cbef051a2cec19e8343174219dc5fb83e503860d8c5ff806d020a0cfc35185c721de10947ae8b8086c70d0c5d0867717ee0cf41b186f10d862f2487793fb25250d8e1468b3b19fe27fc1f1830b15e6191c5fe84c10b4e456c33f82db09be507c55f80230f8a0c7c1b14677851a2cec36087cd17fe33fc95989fe86870a3459d834317fe33fc4ff83e507c6070c17491cf273220fa1a1c33d00da1f3465b936317ee) (q (ReplayFast.packedGroup 6 0x18fc977842f127d006e0ae9515010213bc00d813e83e738d40a2830b08963acc7608ec500023aec1e5850709b61ca20f2c60d12e61a640a2830b065104de82d860d0c8225cc30980c9828a0c2c2704029862a00a482d81370c2614a429980c908da22441a940c980521854306801320b6190418a868f0a5214cc0f2826121da4bbc03880c90b3e158c0f940c98102006c1f9911d0191079618a80290c82180430686150cd21a3c29481e504d60e4c109859f204907961bb90c90c721aac3784029a0b6079430a8293204a00a4306859b0a86158a0f2c6130c2a0a4c01481e503df10442c68ec283cb180430a8613246a25c40f286c9167900a6300860d00524ca482d83150c7e051449f8fb926c60adc2174029862a07bc01483f483df1b0c10f40298c1a07bc378864d085e00a417f41ef862a09ac1b783750c02185430686f118c6192c0f7821fa0b605120f7c23903de10342ab82ff0eda087a206c6bd081a156a0f7c5590aaa1af40f78ae28527409430a927b01e21fcc6e182610c2a49ec6f280f10102006c14987f32326184c3068013062a416c038848f088e268c4ec89fb0922109475d4447905e111c0938e40891f264448e94eb1289104e51f87f712490c3e88088ab14690b3634a854a856f193418782b71d910a062478a12849b262c5f58af1059a450a018c0310c8e16f412640918122146a126c2810a3507be20981ef049a16fa1f3c09307cd146e265863c86e30dc437c44218ac6156c944842089c3311c37844d78922268a23bc47708dd0b9e86a82e688ef180c23b44c79dee05c469644bf82aa117c2bd866d1e9a472c76744a58c2e090a1fbc3f7094a122c2429026897b12f485f90b508fe36fa25ec4bd215e12146d544bd88fa122c6d944ad801a2942166c11f0ab908fe246823e83830b340e0835d241609da24bc8531695124e132838a88cf1d5c9078d3a88af1b9431293c6839715c40e540cf819e161422b41cb8c560efa067c49308ce033c0e58571092e01c437286cb28a62dcc4648828892f00340fc862526b1124e233800d0ae20efc0fc86250dca17f451341cb892600340e58a2e892717542e084670ae200347bd86e51ec2106c36581f90ac6047c9668a27102616149b685f300260c1406781d100e1072e0e584678dc2104437286c90c0e356222bc57d0c41113e79481611b190b6616c854c887f221c1d640bd817a3baa21bc17102ce34aa218cfc91a9605a477a44159dea352c0b08e92880b04b498343eb8c0e003a1f4c00d14890f763aa8d0c87b7191c1cf43bfa65a03320a0c929084a10a44b08127146900fe02d862f028200fc9b043918d5a317206dc0db245d0846430821080472a0c0114337841a0cda0a1c14314d508560ed8214827f1aec09f404388f20e42013c043004d0ee613690c482ef00ec0bb85ea87572c2417689d2873f3d8c21285a303090c5e36a8316872f0574798410f8ce61b6c929810e86e30f5c19893a721aa4e1a1b1c6eb1b050d7e2b88b048687117c2bd8674867f0edc89b401f803e260219eca010cb2280a195c9a3025a279a194cc4722510c360068396861748d41d1892885a729841698a5685df22cc53542d3911628f2157ca61130e384455941b3836626ca155d06b01990a96a40936082eb1a1c287817507d10a3e21f8e870b0e0164026427997b62f442608b948453117c33a421d977616045ba41e7801a28ca091c3310245073e64d90be8367172455d41a983aa04cc0684197a46a28aa0b6d27b0bd1043e360867302661b6c0874149843609e20a1ca550f45045e2959146822b05e4942405380a604340d48140822319c432589a50d31043e2d68643043a0b4c152948f247e3cb462e40f39302117c4af40e9816206cc2bf40e58062007411440e181be485c01d872c81af14dc2cb40bf897a033205ecedb1a850216306801280cb1e64071875a809f04e444a40278a0a136c23d8026808f181423a403f8b9a35da010cdf709f500160028d6701ae011a002c021203e00fc7d1859f0042407c25990210042407c0028dfb01023a9c00c816301c901360a281410222156a010c04f004200fc7d18c93010a359c0708005009e00fc7d181d700ca02f405f83df19260084042804d20360a5c378918f055e40448e4835e80cb013c010803f1f46324c0428d6700ca03868a693331d4e00640b080e480cb324c010804f010a359c07083df009a406c2828069231e1bc47ec82ab055e0192042c70f21ba246a03ec2ff02b9019680891532015013e010803f1f4606ac753804f004200fc7d181ab1d4e49ec0328f0f02c612d48104065804249ec25a9021004249ec01f8fa30c2e06ac0468005192605740ad807d022a099c30a90110b0619fc81186f700ca045a026c021009a128c93d404d8042143c01f8fa31ace01340428ea701e6485407440f3804200fc7d180851d4e453402981ab0f22359c02680f3073e43d2079cd67093e1d12074d14d22aa1e42042cd67009a40640b0816f1e1e4084185815b005e127c649815d086e1224239921b00250136010803f1f46324c0268ea702c205bc78790210616124c0ae84370bc6411a026d1870f21008602680212032001404280d7807e166c7d140858e8a1fcc6b3404d8042406401f8fa323863a9c026804f9ace05bc2cd9020809b00143f9402781b6) (ReplayFast.packedGroup 6 0x1ba436489590dd20c3c37281cb16e50c3e00686e9019e1b9436486cb061e294419686e50d961ba4067800d0d92044c528430f8dd2033c1878327065b19cc1eb93f8864f1ba40678113061f1ba437286c90d961a7c34d83410ae2047c2e1841b0a8e158c5d5430782f24e3217dc64f2069021e35586c125fd0196043806485e3021c3b840e3810e038a15bc08722c50a7604391d0852b021c37d423f810e45fa117c0870e01073e0439150837b349419341638dd60e2a0a8d5210f620a520a7c61300d503de0358075165501de0e4897880eb017c23c806b0d7e183c46f8bcf072a18141438be708ea2aac0ae935a80d701d40068a5f00be01ac0a78bb880eb01d403580f700ee017c5d39479176e01bc9a340f781ee017c0a7c429080901de03b814f01ef003402f84291d5a03da0a7c077029e017c2148ead0c0a27ca0a7d23b00bd01de9bf89dc80eb01ac03a805f001a01dc58b8a1b247626fa03bc00d00ee29044ee860526f62ed203bc05f001a01dc8808a4c80ef21dc2b8805f1f06017c101910113d101d603a8b2f10ee15c402f806b177210a496f854880eb01ac03a807700be2c5c8808b2080ef01ac2e08f53056e3d4c03b92b5153d01de02f842910ee15c403585c1120a21dc02f847902ba1bfc225933d02aa25e41ca84dc80eb017c0068a1b10ee0e5430283070ae2296c8c486ff061e104a035c6d700be01d400682fb149a15ec2c488170daa109c50d814f13360bb403b850f0a2e168451c849700d611dc134836a829f0bec03a800d00be41d451c851700ed03de3028a5a80ef162400691ad00be29342bd842714361a1c1788605071a097c1298a0b045e19d203ac427072a0e340a7807305f6017c23c858916ae181412f825304ca11d403a848d090a05a4263859d1e9501d6043805f08f211d40b1807700c601cc0a882eb00ea400c32e902d03fe05840b28ecf1f9a03dc2ce8f97294642ec0de81cf0a2a45fc37b919b04ee16ca03ac08705d6017c03b8075090608bc54f8bd1238a117422c868103fe176c5f48f16845f021c02f845b08be2ab40aa8f0b1e2e3d5c965859d038e3bf20b1cb2114ee0d0c5964151a0e6120c343414f871a09a4375839505f6017c23c860504a609940ae8475065a181402f847902ba11d45e88a9f1642471410381ff029e05445a68d2d047e176c340415182c637f20a7c087059634cc6d88d71053a053c0a8845d08b208bc553432d8af634cc6d8815508be2ab217dc58921e6017c5e9857b071a1814558822917d9017e02f924b05f612945f942fba4960dfc305860916e909ee01b8b02848b18341bf405fa496017a060c6dd07ae10cca55916d24c102fe06588ee80bf02fc1a9805f001a0ecc7a982ae80bf0d4c5ba80bf06c6017c06081f9048a2bbc1908341018207e43238b31048a2bbc13d826d05f60aec9868ab3065a049c4c3432d91da14ba17dc8ed0612432c1888ab284f70914577864711da40bc1848311261a2aca122c61117d60a0c0d2886f270602a417d8031048a069400780a917360a0c4768ead1bb6106c5dd858708420cb2060d1a101820a0c577405f86a62dd405f836306ea017c060d1a104ea2bbc9c18ab280bf2fc48838beb11da017c5dd911b1ea22e6c4c391a104ea2bbc559827f04f64e1c0c480c080bf161c476839300be0db413f83b48727163c4c3437586a62fc45ba837504da0f321bac35316ea441c5f581f917e2169c303800f1d5a1964341861f05d21d645cd40bf86a602fc1ba8b750c220d4c4fb8b3107260d8c5f5937113ee080c1dc938286eb02fc1c98363079e212c1ba83cb0cae18449be8b2a87970f2c1eb92608797212c3088e2315550e4e1a9836307960e4c30889f717d62bbc598820305da09d432491c515662fc4089800e87270d8c1e58611079e212c1c943cfa1ae27a21e6d3cb07d50f2e1a98b7506eb004c8a585ff16dd02fe1b1835306ea2dd41e58ad10026177405f43cb86a62dd4316855e876b468457743758c220dd45f583938c0e452c5f3437586ea0c044fb8203238a0faa1bac3890dba2d4c1ba89f71bea2bba1bac84b0c0e452c4f9436386a6003453083630d9629321b1c00d06a61b9453043538c2e22fa14ec3631b190a6e14d829d053e328a14dcc7b053631f21a6c3f91f490ca636186bf0b190c8e2f38618862b30941a68c70856f2ecc1808bbb056e185c5aa42b797660c045dd83950c0a2ed49bd89dd237e0c1c8e281f910ee11e43da86531716112c21285170b3e420a149c617061909060bc913884734f042934213a38a084a10fc6710769084e300800e83e71b7c12094ac83cb23940f240e9823e03a20f2c5ff001d04de51e892f0132268a086c4f7036206d4086868a810f021c37286c9119a17fc09b80870dca1b2c00688c71096204209bc0870dca1b2c3f1808703ca1b9436488cd026e10cc08941e5810e388c04386e50d9620d20cfc1450d86524209bc0870173033c37440878172021a045c58706d9021e47580b9010e022c09b413fa0ae0ce402740b98d7e02e437841378b2e14f446b40b9801a067a019c6b70a8214fc0188323058e00ca056c64509f2140405683e680533134622867f18a1006e0149329079e184c00d912311e9006e01483cd026e1e5482d860d204a0c541ef867d0c2a18040f2864b0c9a1a2405c81f30036))))) (q (q (q (ReplayFast.packedGroup 6 0x32636086bf0d861bbc36280c8827f1b0c6ce4131982a05946354085981e306c2ed8c22802733142418cc0801722fc00980b90015004e009800b0396002c00685af010a28141878d9c810b388c005c1e70026441c0058b09010a090c4e9813f075604c40fc8279170a2b9c0f24131810a090c0058b09234233fc150813115b504fe2ee801282330f5c36e83708017002c519813f15b60c8408c88a912bd04fe0058a330232257c3168e111519046608c8263002504665c289ad15b602141218013220e17745ba89d316a22b9c1d0809504de0a8c26f88cf0cce438207dc0d9053e0bca055c6050156053c309858b002615c407d8baf029a2f1a07dc58b01f61bfc00985710156053c09f828b02322e240a6c53d227d04fe7568b8f0b863dec2d1831281f70034309858b002602ac3028475027e064440680fb0406053422585e520fd0536055860513c216940a787cb13b6162c03784750d7e003412489a90b3205340ad844923860f1c18886451d7a451c487414d8d9e1afc0a68f3104320c74353424986b205541cb40fb8c0a00341ef8a4913320fa417685a520be170c133808901f6106c24941918b16181423a8013001a3fc413080e5267e20da09fc24926fe1782076c1451fde050475040ad8cae15e2055cd9d178618143098bc1177a36745e18617002602ac1c68513175211d422f813f015a2e3428b8599211502b66ce8bc30c2e004c5d4845f071a0034798806f066622ec35f828705aa144c5d9867d0b32053410c833103222b847c6817d12de43744ef82ed119e417c5df808901da02b40e88dc103590866009806f1f5e09546c8838b02c2339c75e414d802601bc19a83c71c320df209fcbb31b3a2f0c30b8bbd002602ac5d4853d08be1b3c1c685130ae205342b740ab952a004c5de8d9d17862ea423a815d08be15ec0aa82291e61023e1298cc6809f0a0c32380ab057246e41848219009e0af4049813e809f0a0c32380ab057208648dc8309011e013a055c08d014a02ac09f804f8312013a12dc67104b610620cbc3fd0a46172a037d31b001a1b541268197147a295c03782ef14c615cc3088a3285df093400686d5032e28f436d800f1bb601ba0cbc1970d523c4a126d31b05de09340cb42ef85de4ad4037431b863e1f0c0aa83670bb215ba177c6d51e861b6c00786dd0d8e2aa49578bd8832f01bc17786d50dba08840cb8f430d8e4ad45548be30fce2f62177c00d0daa1b74110806f14ae1ee45064221819a19ba0cbc60d001a1b5436e86db001e3d0c0cb8c0102864af456141978daa1b6c007860d001a065c53082ef145e17744348a3c832f1b5436d800f0dba065c5578ab327d2177454841978daa3d0c36d800f00de0c7c74b92b517c501be36a86db0442183498d800f17622f3418d8bcb00de065a18dc221049b1aa44b24239803e2682110c00d0daa1b7436d86c72636003c7a18a4b153a4abc5e141d5803e4a520cbc61116bd052e00f93b2816b16942d58bf8803f0f449e081d303aa007c6d780d0803f074c11080cd07a2075400686b30d6a443c0c58019016a052c91a81970472033418d841d003d052e3cb859b0ab9020e04186731c1a06a2041c1d303aa052c1c4815d072a033400783f107da020c0e1800d02721be435986b50d52166c2ce86f1232e0cb40fa8643049a295c0a18a0d026e05546f98def0cfe379a126c0cd06be0334126836f957606cc8e2424d819a003495a836f17860b9c887824c86df4dec708891c86bf2aa44f8931517b10a065fd94292389052e066800d02960884007801b0c3211e40e181d306ee017c0ae828107a24c446ba846285030334006818d0502262c4978981256a4dec4bb830312390a061af8a57141a0a0420b435f824e450c7088a6e8443166c43b42178bb600120a5c1d506be074c10b82210c6605742d78643001a3b841b782372622052c265859b0c5e12621afc5af0fe60dd2066c0cd06bd0dd632184e686df190c9d2436383a608121afc1cb06bd0bf609983d127820bf406841598df205644e6435f86020cba196c6471d2217d409c89cd0df1033606692d0864f1b6c2a940cd8c9e17440664129924604a451a4279846e4df432b8221a4ea1f02088c6970d1e0442011c32700462f5c13c832d0442003a196c02306c509e6193802317ae1b0486e4023804609e40e5800e84f3008c1c682791756185c289835f0c4109e600a8023801a2944193836f172a008ca3c94e904f22f7430b84610c41008e551831f065a0c9c00780230dc619bc1a0904514390dbe37f827d001d0c9e25689ed064e50845eb43278c1e0c9a1b1c60f17ad0cb61968327864e003a196c8770ae20034528858917a245c45d543278396388c551431785aa2c7c0e5836285ab0b543028b1a85ab0d8c18b832706c60b5418bc1cb163d0b560068a17065a175c1b182d5062e0e4a16ac00d142e2b1c1908b1505aa4a3a1b1c37f16320d8c58f837506de2c6c00686ff142e0e4e9bd89ba86eb0dbc58d837f16320dd457d88ab16150dfe1b1860f163d0dbe302836e86eb185c1b7cb1f06c7388c539432d8c022c6c309914b163d0c9e3078b18861f18ac1554227a7d652aa0e5c6e50dd21b1c36586c9019e003418781cb14a2089c52741cb8dd2033c0e5836107ae044a113c3610bba19cc36087c1044e0dbc2a741cb8dca) (ReplayFast.packedGroup 6 0x18642eb87c518061d7460d84810b1a3082083c0c32991038600480c3183e11e424380d586523082061c4790012030c06a94cf01c103960d5814481ab0024061847901aa336c24280e18652338a06ac6c10d8600240098c9d013a101c3ae933f08e630dc64485d70f89030e241848d091211e435f86c30186163466b40c38d7e1b0c04f858d19b9027e36186c108961bbc04f409d8262002465c8c13298a030c386871702620274622816f02d632ec2cd8c68813b04c436086c30d8a4b940a2819301aa30bc01b885f013a32cc269845281ab1b0c362814502624ffc0d5810b18d2059462b40c382621b0436186c5078a32cc061873b1d1201e463e8c2f00723114658831525ca05140588452818704c41e28cb30d821b0c37784790906112c65a809f8eba10aa009c0090026094c662401384a6092c09880090432531400986c10d7e186423c809f219232c463f8ca501aa0384664861b05c619ea04fc1cb0d821afc30c86bf001e31fc0988cb1047a11e436086c50186039404f82ed045e2cda072c13114b9027e0988cb10cfe332435f800f08f231fc39d87110ec61c3438b86c10d860394a69810913f61bdc4f381071862376c04f41078262041c6584109826232c437782bb0dee041e65e83e110f631aa072c131196219fc66482c301b31bdc65e40c38e761c4c3c6803b0d821afc36186c502862f345fd82032556030c6ed851c8027086400485ed0025035601d86bf0d8a19fc0a182c50d821b0c95582031b3a2fea009c60704a6004a047d4db1911004e009800a808749e42018c1c808304c414d8c2f18520a646164009801212c40048479008203940218c8b094e126c66b80d5011e327a06accdd08e21bdc67240438086002402080e501b20424253804901aa167423c82350e161de48b3821508f204c40838cb5192232cc1ff81ba820f11e4a668107192e0ffc234850d0dee328206ac0e50012010402180d90212129c02480d504a607740b88c6a846b04c40b893c518d1077607c889081ab07743858479278a03520eec4a708f21de410a81dd194e32a41ff84690a1a1bdc657421588f2321464183ff08d2143437b8c8c83bb1de403184790262077410a8cb519660ffc23582950aca03fc62b837321d1085623c86bf01c2186c30380cf001d042624d800881b3039402080090dee143c291853111221bbc355863902121b0409882b5076e1afc36186c5019e27347a182810d020cf467f93b48087010437b80090936010c10c80848087002435f86c30c0e367400740098082039409886c10d7e002c19486190bae03646098c21181a010c60c847d1836179c2f68c23181e53343e2874718061e0404680ef09d214d460e84d30012304416e80d08087303461081311826002c36086bf0d861bbc22584f30576010c60140d98d821afc07283290c32175c00580d9046a002c02083290d821afc07286190bae03642f385ed042a1b0c6ce85810af62ec210ac1311976339464f82150f8a1d1c61c878101de13a43ae853519c2335c2698009112232b206cc00b02621b0436182430492036210cc2531829041e0988cb5299a3262062c131196a332c63780c51869010602084b10651010608386070081035623c81310d8a01e40b880d518d205bc0308c448377076c93e40418432041c2eb80e502621b04361800b0486010461080d99976337423f8cd7089613cc61c8cc70f8a094c64f40418016039409886c10d8609246098c1718360b0c034847d1832112c27284f309a6307460185090082036414f916b037616746054249801604c436086bf0d861bbc245848519a632d422584f3057630d4021c29f0085090e6068c85090a322a11acc8b09163dfc6414219820e1aa42f386f881ab04c406f80d5185d04263578fe302620e0c36086bf0d861bbc362819713ea01c40844107820e1b0435f86190b3a148c10c422f8406288210cc0e500921b0435f861908f2126c2588219049204c4121823504f230646058c1718363034a78806907fe30541298c0f03b60a0c3af919b045e3c24a9180ff06b243a4603428385861d3407d8297293e300a13cc27902e2319213cc6c10d7e186423c813107f205c4635825318ce071c0bb4249991630846678cdd18ea037c16181bb00f20a74388850d0a121d8c6728ce1230238dc6564243848630840b58c74848704c41fc86c302de3064605854729e20c5a11acc3d180a05c46274219826212c46098cbb02e231a20e3c3591f4901260c88c1900923032083c6c10d7e129c30c40e584be092c0838cbf182a018c0988cb101be1b0436186c5000a0b042538f930d1a002c99f8cc109a613940f2848501ca330c01b8cc7052e14242cf916b18d607140e388b483cf0b0411a93c4820f305408386bf0d86092c00281e70936002c24592f483cf04c465880df19921b0435586a90d7e53bc660847908a9041e098824b03ce1aa43578cb1182a001466080df007a11fc1ff800b278a181c258870d0dee0de465e82191c6e32948b7810706ba03fc8748c588433331c60a81311962037c66188f70aca057462c41e78d821afc24d832283cb32fc2798c30832300f401d8c82826304c41338265182a166c66386ef02d205bc0c88c58826309941338c6b0dde3054098816b0323470c2704131826231620a6c6ef02d6059427091cb18b1)) (q (ReplayFast.packedGroup 6 0x42c0b893ff028e40fc1fd8f03008645145894049826205dc1ac834d056201240b286f718ed012637b8c5e808304c436186c5193a31cc6268c89028a05dc1ac834d0562059462d4039807a009c061809d0026002435f86c30d8a010464e8039189a05140248193035632243a18c368073027400480130082327401e8131004e531406186bf007249cc03c870b04be459c644817706b20c341f68ccd2a4601f462d40498262531436086c30d8a051418a819303560a5c02c8c368083030c0058607013a00ec33f803d0262002401394c50186002c00986bf04be019403c870b22ce01046508c8d02ee0d6418694d907da3344a91807d18bd010609894c500f21c3438b86c30d8a010463c80530092310490281930289014e63c81310d7e1b0c37786c524e6014c0c99205185603ac04d8c8f056a0a6407040538d7e1b0c3628152808304c4a6280790e221d8c38586bf0d861b14029804100ce30a461f815301d602348b387350326069c6308103012631ec04dc2df01a1024e35f91e50e920d6464083ed0619019e1608131298a1afc0bb8359061a0f7c17982970532074c36086bf0d861bbc362830b0002310c0758a111c6e4eaa020c2c100f21c443b1870d0e2e1afc020817701f60d641ef830c80831b0435f86c30d8a30fc020819312523d8491a4041812a026c06d80670081014e03c870d0e2e1c2c8b381310d7e1b0c36281450326014c3a1809b0536036c033ce37190d014e36186c5028a06ac35f8c2903b605dc1ac830d07da019a01ec03b0262002401394c5013a004c36086a90d5e1b0c362826b198a19fc66480530e1a1c5c01e86f706f203240c98093236a06ac2858c31052e5252049c6ef09c205740b08c58807b014c38887630012004c04e8027007604c41358cc50cfe332400282c1298a1b0435486af0d8a00f463582f3052e142c37b837921d2059462c40538012030c013813100163314a6286c30dde1b147448079078a30c401a8039197e1384255814700c20d6a021c6c10d7e003c7b08b32807b0bb43888763198a31ac33f874d01b2332201dc02701860274009804300760014635803d029900ee02186bf0d8a050c0988009004e5314061809d00261b0401d82c100a60f7c1c482f70c6e1d7c8cc873b00f200e49764053813a002400980c3004e010c01d8fa5007b0d640bb86c31b3a1afc362814329be0d1201dc131298a3274633803700f21c4438987630f1a1e6464a86f70a42328201bc6c10d861b1401a8039007a00dc01d8c41192e30ac63c8147028a014c18a84c510a1019e36186c5028a472c0d58c2704ee30ca024c6c30d8a30ac0728c408087070c0988009004e5314061800b013a004c02186070092019403c92ab0e220b0c3b183e505f101963628191007200dc01d84ab187e018461440498d821afc362829700ca04fc5fd94290091019635f86c502861b0463c820317f6452c5fa404384be010a02cc03723763a22024c6bf0d8a050c3608bfb0092016498a81e680b300e434840498d821afc8e28bfa808704c401380c3013a004c13580050d861bbc021809309c1010e36086c30d8a01640a381450a1606ac14b827b1861009e07f8c05008630640048c1f0d861b1497280271846141c08484d309aa132c60e402780921b0c35f80270242160c61040278012307c0098c0f00ce02740218c19009203fc60286c30d8a05140c98c1b0a0a009c37b8c03182e06ac0328c0a8243030c24f800a8213305407f8c05009202740098c0f0582002460f80e701861b0436194150a3a0a5c3c4878b062a466c3b18c0d05ee17ac1ef81c681ff012436180939b3a537a042cd9d179901260048c1f008630640428c1d09aa100437784f90186002c04e86070cfe308c0098c0f02621afc60a825f0092303407f8c050126302c37b83f929e22c3c8a58b1281ff076c03386c10d7e1b0c36280ff1476041e6ce94d681ff04b409082f0812730340048c1f0086306460e84d508021bbc27c809d01ce030c09886bf0d861b140a2879103260aec6018dd3053e27648068996810b030c0058607010a103c60d40858dde010c00480850a02030c005809d183e181c33f8c231c6e3044a648c0d053204c415a80930026303c03380e70d861b1428280ff01d645343998c05182e243c0c981a71e66302207fc04318320ffc0048c1f0a0a1bbc04285010186002c04e86070cfe308c71b8c112992303414c801302620ad40248c0f03c20b0403380e70d861b140838c0527fe014c07f810b1a360ada083c6bf0d861b14070cd9d0655021604280c3001602740048c1f0c0e19fc6118e371822532460682990262004c1358c0f0d5e3e941ac82090c36133c33d802f05ca083a042d4c9181a030c005809d0012307c303867f184638dc60880e707be1c8c30d84cc808753240048dbb013a004c60782c100ce307c07380c300161afc36184ab092a308460d85050086021407081090aca041c2c18c0705da01f42684109a4f23074610800b0d861b148229403180a45f481f805300c208fc0858d1a820f04c435f86c30dde48a442180eb0fd20ad2070cc210262303404e86bf0d861bbc15d8c03053e210a021c0c30016004c24a8c1b181e30340ed809d29961f143a78c030efe010a061c09d0026002436086bf0d8611e40618c1f181e038460c8107181a) (q (ReplayFast.packedGroup 6 0x14152403f800a00fa064c0051b2503160028270818700140f440b3800a0d1a04fc00518a5027600285c4813700145384099800a0682049c0050ae9023e0028f12811b00148cb4087800a17c203cc005113901de00293a680eb00149264073800a13aa035c005231d01a6002840a80cf00143784065800a1af2031c9ab1541018649d86d31301017e52b812713010166006805903f2115a02cc665044216bc1558d9c80a700149a6835480a3001437881d30219009e0028a1c8013009c006800900a22962004c14f0011009e004814f00a6009c02880590012053c02f8bcf0af600240a784270c0a08a45f340598012053c9f68bb280a700243078bcf0012005495a8bb280a3183c004d24b0011010e0898e20805316c4045400980be01440048beb17e6010c5cd842500523dec1ed8bf080a3010c5cd800917d61094002800917d6465c7bd8bf080530034530800900522faa009c42504890026004865100862e6c0098bf10b5e1844770860d0016106c0c28bf28027004c00485ff001e086c328865923d209b441282b4801327dc3068bf300122cc4176804317362eb402f400980a218345f980430012098c1d0833b13ee2bbc5f8826f0086012c00481d31736017c28b800d14c202bc06582911afe3eb40b5910480a3010c11c80511566010c5cd860d17e6017c28b8bd502ba0c340aa857b1e6a166479b405184c64e0c36e8d4f2959010e02185dd000a003486e89f714c22fac9bd9317001e000c5f84049919e003a021c005001215d42ee8bea8083145c005403d8852002a01dc005196d0026004805e806f1bf408a88488013001401b803d0086049c01d800917d601240288041173622742128bf3220a2eb47bd8aef05d221bc5f8404180a2194c4b9804080a300dc01d800917d600f402181270d2227da024c03d0086049c7e34009807a010c0938fc7000a002401b803b007a2cc40e48043024e010400680491736068c04c92b313ed012622284430c9e3f148358237220e061a021c00d006e010a020c037001a0104021c03b14c1010601e800d069e00dc23c8d9d043a23cc5dd403d806e261c01dc631167900de01b803b12f215ec23c860508ea261422f908d0cea24da01dc037007618147c281270c26183c0358aab179e12fc5f34037806e00f42c48041039225b4307910113050106309860f01ed00f60048077164100de01d8589006e00340a286eb08f23a3c2cf803d1a1643dc881869309fd00f623c807324863dfc3db403b8c260034307806b14b100e600290dc801300e406680088073184c03a4037824e04b44b64009801200144768286805350844fb4009819a002400682ae802718345f94009801205740a78013004f183c5554013829e185c00581550c0a0e54307894b17cd00260068a4d153e38444bc40058012004c01380050d7e1b0c13484a30c0e09546648cc1042e3562009c0130016009c002800902621b043618cc919620b1401b8cc50072330423e8cbf00520984225867d18fe134c4c481e48073002401b8cc501ea001466480270d521afc36186ef04aa11d490a81f1198602cc30e8ca50d52078a01bc00b004e12042438cc1013e32fa013c027006e001400481310dde12d401485990d3100a600280090d521afc014403780121afc36184a10b1900a612a8086804f00241348cc6800b0014009c269001100160028013198a04c465880090d7e1b0c37786c5094612d42578cc10b42331c65f80f10fd2329409f88631862018413084e118fe0ad414c832a8027002425980058012004c0988cb10d821afc130861918fe09542eb80050f8a49ec61840138d1e002400984b5004e094466040278262002400984b5001632c466280e70cfa1b0436186ef00d2141423d8cbf1b9a43dc028845109a631ac204851f09fa1e1445280e31979004e6628cc7004e004c66040278012055c2518cbf090e002a009c481048900260138029006e002c01c84850916123400480130a52336a01cc039006e002c00486c10d521afc36186ef0076306423e8c1b0d1e11d490a91d503e23efc0678b7c807700e400486c10d8614a42254039806e002c00481310dde1a6460f8481090e306c0ab8c18806f0354014800b0d821afc361803700261ba45be401380161b04361844b002500de0058039006e00ec244847f0b32336a01dc00b002700dc2cc8012807300e466e8599001204c437786990d861b041fe800b0b3631bc01d8cd9081249e43b0933f01fa30d4624808f0e66066c062403b8b3631bc66d800902621bbc34c8cb501be134c031867d0a0643e43c280e30dee332a01cc6c10d860ab437783fd0016002424180390a52166c639816502b6316a01ccce300121a3c672852d0d521abc35f86c31b3a056408886f9110e351c3008c9f0bb6003a01bd4c1069100a61688008804f1854004401399a633542418c18801300f401d8009004e030c04e8013007200a412f803702d631ca01bc1310cfe05ac6338c65008631da014c03d04be00e401e803b0262002401394c50186002c04e80130d861b14303802918ce00dc63c8c4100f2051438681930e2e481461593ff0216059462a402982621b0c3628041028a00a461f804382ee0d6437b834c8083010433f813100161aa435786bf0d861bbc362804918ca323461f86f707f20d34640838107c2) (ReplayFast.packedGroup 6 0x18140ae8253007e016c003852300160fdc295806b09a60094004800d0b3a13b44ae807b01261e5c0268035018a015c2a8843108fa033a02bcee700ae030c21b816702e2250a061c7f905820b2c2b482c91fc245ac46d84c3216d024e0498aea80f713d4033406b8daa078a01fc00707ba009436a81e3007d008e307867d000e0094879800100d6195c898917b0c2e18141c6826504a6011c066800b002e03bc07c83dd07ee00ac02d84ed12ba047c01188ab134e12fc4eb406ba4ce001c02ec017008f185c023403f807e017403582991ffa12147ff406ba09212142b4405d807e122c23f85690532400a01fc05d007e0a646c0847d1af501766ad82991af100ae1ee802b00ba356c14f8cf480bb00fc14f8cfd08fa33da01fcd5d08fa358a015c02b091611fc11d90028057444c2428ffd053e3932003c26921e500060008007004b097c8794017841612dc0054007800209842cc858b008e000403580010daa1624061858b001620cc0b1844b00ba0ab432984d8800300041848001000e099487940078002162c0058589000e005c015825908de00fc2268024807f194c8838196800f0b6406840018daa00fc15981e3007e0e0c30b800101c603d403d800700020e0c01f861701c601ec307861305663f0432380f101961b542c480db252a003430b816d028a133407a857100161bac30280ab08ea19ec115834b032a1ebc1e18cf9210e417433f896681571624055831680f703d403d858901ca183c6e640e58196194c883812b24d6132422840e38002162430b803f0c1e011c07187210895038e0008617001600962cc81628003185c00580cb007e0acc36a90f30c260e34134860508ea000410580f9004a009c5758223075208aa067c87301c61542012d0f304d20e3400086170016181401f8475041603e412983f702ba1b5430980d301960acc14b800d004e08ac33d8025097a03942b1811f12ba06f40678aaf1bfa28ba067c2cf0596008c32c85db0cc6033c0e78d37038a3daa011c7c5004615ec16440e5828a13b201fc03f0b1600e42c4860f0b32002c93d844b01b3011c0b140d58b16002c034c01d08de058a01fc3830daa01a406581e3007e15fc03c80bd019b43cc30b860504d2002c29a8a1e817b43cc1c6800080d321ec06880ef0b4100fe43b803f01de0d4c23c836900cd015e0dc81b71dc500fe65585a0800301a443b86d50002015c69e887b001a184c3028465051a06348798293208e16740ae825f04d2002c2fd825307de070c132860f0836019c0478627007e43cc004800d017a03a202bc87721e60a4c00686d50002183c06c844b01aa033402b89b881b3019c879887704be099441f80690526181482386d50b3a07440f1815d04d2002c2fd825307de183c20d84f7045a016c06c857b1d5a008a06cc36b04ae3ab43e240018daa00040ae8fc100d20744879887704d2094c12f826505261814309860f03c6036437f82b3087e112c79d94f281b3002c87980d925ce19540c780d081b3024c27b822d00b727e44f58343135d0006034887721e60a4c005800d0c0a411c134825304be099436a860f083634f40eb887b01f20fbc2fd815d0002047c01f805b007203640cf864509fa18d411680eb01ca2674756899e81d7008c75689ea81cb15ec1b582571bfa1102000c06910ee43cc149800d0c0a411c0eb80f902ba097c134800b0bf6094c1f78d3d10f6070c132860f0836002407284d3007203a4000870901d615ec114836b04ae0a7c48840eb92f624d498a89168003049c000819d020a05ec2d492a911b63442074c0e901d6008c7568a4e81d715ec12b8105033244e2072c06910ee43cc149800d0c0a411c0eb80f902ba097c134800b0bf6094c1f78d3d10f6070c13286130c1e49d422582e7017a0394074c925123e0d0c49540e581ca15ec12b810503323b8c0b08d3e81cb008c51b88ab149d02f605e80cf08ce049c00081050af616a468a8b96819f25fc49c8343131902f60ed80bd019e03942bd844f04ae0b043e28125045208c2072c02312c622ac4bd40cf820a15ec2d48d1912c502f643b8127000204142bd801502ea0f940928dfd1e1101a62d0806909e2019a034c87721e60a4c006860f0b42181413486d50c2614d406580ef019e01a433d86f7036a003443b860f0daa064c87982931cc643a42258605208e09a412f8265019a0e644b98629017a091c0de822d039a3f3477b80e382d2353205ec87721e60a4c005826904a6097c132824712ba06f411681cd017a076c0e08efd090a3472034c6d522620a340d881b5074e01a49b040cf9cc643a401f84ec802b00545938613019d005606780e90016003450c80e5161a038c59180eb137a080c98a932f14ea005418b40eb8dfe033a072c0e31646003450c80e9001610947bd80e5164903a630b80ce81cb1c0c1cf86471379038e30780ce80b3072c02c40cf819e2ca206fd1a1220a07e407440cf8396033c1398b22819f4edc370827d019e134437140cf8dc2033c3748b28819f037c4328571019e1614005800d1432038c019889b00620db2071c9bd0b0a002c308884b1645037e6ce80e312922c8c06f81ed071d037e005800d0b0a037a071c94901c615c42c283bf0016003414740e3801a037e2b38a18800b001408c40db800a054206cc00512a50356002881e819b)))) (q (q (ReplayFast.packedGroup 6 0x8442c4071804226ca035c021158501a6010894c80c700844a2405d804227c202dc02113450166010892e80af00844c0404d804224ea023c02112ed0076308801c806f00840f585dd000d00ce0108212806300dc0198030807f0f5c93083310dba0ebc6d7812321aa021c115403180422b040188991001a38445174037804200245f1853d004200c44c8800922422bd2018c021008e00c459f85dd00ce00fc01b804d23520e8405780a323bd0136010803717c600c459f8af5076e0f4c1b28ac080630084023860d180200fc500803715ea0bb401894a91581011e010803715ea0034517803f140237d4003404580ce2bac0538654807f0084004800d145e00dc57a832112120ecc05f9107167e001c15f80450be62f8c41d800e806f00fc8838036807f0084500800917c614f401f8021140200345178007262a008c560403f804226b459f800d145e0024306803118022b0418f8341023e164c9c58d38806f00840068a2f00662b040038dfd023e0084004800d145e0c7c4848be30da614f489c91c702f2003c4168c3a806300cc0108af50042003451791070c1a00245008c0105da33fc882811f1a7200c40e1817907364e440d6403380124e1c0bc8031804244e45f1402180b2184401081cb065d00963ec810105122262010c1cb1b3a00c429f86b7004a00842ea83a30c8e02440194031839600fc0108025168a01c46ce85c10cca17542d88031006d00fe0108b451502191c05c40378b82022c33240218042072c180403585d64efa010c02103962b542ea40218b8200340338021070a3d8471190d700c500960e5827c8047019c010d38307ae0d446a7801f8c524982008c87700161b5c0e987a700a2412c8c4816d00220b5c47d401d8846002a00bc1c9024e060a003c00d14c6001c4c58127003e001c00e800d14c6262c0938017006e2cda00ec00d14c6001c012898a800f0034531801d15e2001c0108017006a4b0455d831f166e27ec0118bfb05da019c32a88fd17b205740aa8f23226e0edc01f824d0db6012201fc6f916961c9c33c951326be40e201ac30d0dba0cc41eb82268047007457880070042005c011821f0619008e00e8af1000e00ec2668bd9037e0dec55d815d1035008600e8af1000e00240c9800d14c600e40118034803b00240c9800d14c60074011803e803b27ec1cc8017166e00fc00e8bfb05da011c021804900421b74a548aba809307b430c4047803a2fec01f8bd913f60e6400b8b3711fa2fe48b48abb0dba0084024802b8be607440538aea8043005c59b89fb05da00841f1401d80122f6429e8017166e23f40468bf922d22aec33880d121ce096c5cf4017803a01344c580170791007600e802a802f007400b802a803b0074026898a805701344c583df0056011c5ec404d801a298c0938025001a298c316801e808f001c57888fd05fe2aec1b283b706c500967088aba8047262c01280230b0e002c5ec853d00722e7c023807917f6145c0038b9f17f206fc86d830709bd011e5cf800b11fa0b1c0238807012a4d4c0138bfb037e49fa023c02d023500964c588fd009a157401281ed086a011c1c3404d9316008e03c811f1bfa008c55d80c115e1011e13f820d0afd007600e83df008e2aec0068a63063e02cc5ec833f2351011e1bb8b36807f00345318bc3256a2f6201ac1bf1f0e2f0a015cb3711fa074c0338655006a00ac57840358bbe4a52015cb3700ce19540068a6317f227ec1cc80af06324e8c1db8f20804b23f4019811c8047047c09e910514c500861db8b3707760ef40068a6313f646840fd8201220a19f45cf88fd11f225cc00486f90caa2f6409c9139218e034c08184ba803f4414578401d87a200e400f8880802f003453188fd0c5a2aec047800917b214f400b800f016a50ea00bc3d103520812003c009009e27ec0068007166e2f64531808d17f634e40e1913902f24e1c54c81ae800f023c041929511fa118a000c0070b16007400080170016004602381628003001c2c5825900020b64a8940018c26183c0238001000e0984375858b003a00442cd8017001616242b8800d004213fc0b680ed125205042fb820319f2145c094402182da0512000c0070dd6162c93d801d0022005c005858900020034307802109fe05149729189099602ac1e189d7256a265a010c0070b16166c2c48001001a05b4487401d800e00442c585890c1e112a008c0070b36005c2c58589000222dc01280cb05b200ac00e841b117251f401084fd0c9e00443758022804301cc00ec02b004a001c2c480170b16166c0058001003a140427c891b00690076065800b0daa19146d7818d004248548af801d0102058a010c00d028a002c01080690b7100ae0038589002e162c2cd800b001a00ac0b680d8806b48540b1402b800e166c0068034804b001c2c480170b1622dc2cd800d01a200940158035821a3f02015c0a709f606d408b92e50c8a457a012c0070b12005c2c588b70b3615c4004860f0dd6011c0128267168e02ac0158525004100ae20d92c8804b00340a2800b02c60ab40ad90388047001c2b88009259202aa00bc599000f02f4003802521e6000401186170016184c302838d04ca011c00b8035005603bc01f403593fa26c41a189ee8047001c02e8047000221dc33e80230a560224291800b000e43cc1ee8f850c1e) (q (ReplayFast.packedGroup 6 0x166c3d9888926be03fa031c029220e0f6401983c1060a03440528fbd026a06c409d83a70c320cdc1ab405181c64fb40724029807200a4025800d0152441c004800704da169c76884c1009f038ca0380d280534f0488380070096169c1d883ad1ed205e400486bb0d6a013c45086f90cae49bc071923901ca034c014853d0da6053488f404fa7822bf2025c04f0061008632c8020808b01bc37c4011800200440068045001600e47a981d500a101161d9815280370004009c00d00260ecc02581528027000400d8389008a004c306800700161a4403c4013800200ec022800d0026183404640458076006c1c4801100020034031804b01b202d400481d502ba03ac05c804502aa0164091818d160e05f401880bb1bbd012e000801100360e2401d804b001644140ea808080c7000400d83890022002c031807303a64a540284073801637f40929105001e026c040406380360e240ae80090002001c01d8011001a040c06c805b016a03ac29e8155008a016409187b90166018c2c381f5108a0b9c6ef90e704a605f4018818f0171018e06c828b0032138a022c1d323524a541db8365017100ee008800100c60ecc0478037235200ec2ee83b303a601141ce40638002006c1c4800d0016018c05a8039220a020404d85dd024a003a031c03900120004006804b02060164075913902f205f405c82a9275d006e00883f500c60044000801b001a002c01c931107a60f5437b815d29da23ec028814301d61c1c05a40638f2a0044000800d07ea018c08189cc80c7000400883f50016441437a814b00e6210202ac14503dd0146098834080230044231404b801637f2008c37721c5002e000800d0022002c088402f80de273446580d0802300443d382fe8033050c02080d88023047c0e981af0022481c1d990430032012c2768571001a002c070858d001a1844003802f025a03ac0839116805f02cc98a80aa8033047c43f9042802300341d99043072a21dc30b8a650022166493d80b724a20352005c033023e015400580192086074c93d81af102a40e2005c02f00160e240ae400b823e01842cc805500a2158435986bb019209a41668063082a053c0058d4c80c705ac0af8d2b001634b2028c11f00aa0184006801907663dfc36b897300a2173c30c82532a061952030c5630b4243b4a4584ec80ab047c73a85410b0e525c01785a102b612a4276402f83a6006636b811f001a00cc004810d00aa040c02c82ff016a0184018807d0242018c00780830032496c05c40198dae00c432c805900fa00241e893af031643544348019005e158406c89d1088609b409b40838cb2002436b831d064a02e4887947321aa09b4434856101b2110c09b40638dae016403e806100be02d40aa815d00c501f600486d70072025a031c0090dae016404d80b902fa04cc1488119031a3b72030c6d7016a0164004806101360d8440c80b880c31b5c02f80b502aa1b4c004853d001e018c0f6806080c71b5c007811f00be02d40aa86d3001214f40418061050a525a030c14d029215ba02ac6d7023e003402f80090a7a049c07e82ff009a01840aa8157000e1844883814d02420154087831b001d015688390050dae03f430882ff001200c402a80c3099e130403e86db013608940ae806304de3c7a03ec6d701fa003400782f501e601f47a441578dae049c07e82ff009a003402f8157262a04820abc6d700120c0ca048030802703643068013000d054e004803900b2025e05480b902fa03640138a2f012e03aa005c47b00150546241800a829f1224005414d8af6002a0a4c45f001500fe219803e81370bf404d401b801a006a0a3c033138d046e36d849c813704fc04d40a98072046c05481a50c8e052400780071d5a25cc08340a9834a003c88380a926ca001a0a0c021000d04fe33986db24a5009605e805b020600cc01181430012057407580b5061a34e429e81550da60f8c0e18f23076e046c2b68571004a027209ec611000d04e66fe80e2825703649bd80da811b001c046812a826f50740034091801a001c04880731bea040a098c321063e020203ccdfd00e100ce01d8079000204c43068007001a036406d8203006504c60988137000200240188115898204542c8413780021834003800909a600344b986410c9a00c42d390e70a6e1a9429e811b26ae0172098c66b0c82134c32d806f030208cc0f1412b9ef600c2094c2ed175a002a010c5ff001d001e010800680c30084030412580420dba02fc02100bd048e01081368243008426b411d804206ca08dc02105a503ce01080f2801f0084007411980423e4208bc021285104560108f42822700843e34111804248d2086c0210bdd042e01093d08213008444f4105804222c2081c02110410406010881c81ff008442340fd80421f2207dc02111b103e601088c281ef00845d840f580422f92077c021155103b60108aec81d7008452b40e980422b22072c0211725038e0108a9081b700844ec40d9804228f2069c0211731033e0108b12819b00845d240c5804222b2061c02112d103060108992817f008448e40bd8042288205cc021142502d60108a0c8167008452540af804229ea055c0211539029e01089e681470084501409380422702048c0210ff9022e0108adc811300844db408780422bda040c02114dd01ee0108ae480e7) (ReplayFast.packedGroup 6 0xc400e8007064237d405380210025007600e85dd000d0086003860700ba1ffc007401f80c6019a00cc033001a002c0a14013807a3dea005c01b001a004c088800b000a00e402b801503be0172009c00b01ee001401c80211a4603b2005c0050016004c01c80210c22001c95a80a71bea01ea009c00500760034088801f002245040238317002e029a008c0390009002e0088005003e01bc006858d0b4214ac0f1800b0222051402a8eb100260c3401180390031008e1eb8737009a0cc49a48311102a051a00cc005011e23cc089400b800a00442d0852b0a1e007c01c800b00321e9c01740199bfa450400280390066021400c80a68043023c01b4019800a03e418b80ab11c602b4342400b80660034005812d01c2021418b8cff0d0a0edc32b8044802300cc0e18019004204b400880848043003400f802103a2001401c858d00de16740f18dfd116e238c24b80231d86464c0d582e10bba144471d833300e1008e00288e303a200e40e9830d05c2008c453936d001e11d40a48ecf205a428c82880dd0f363e5a010c58d000a003408881450b3a3b5c0108d1701e200ec6de402182a2053c76780c71d95006601992b50032021200fc005006615c42c184110aee399c00cc1c3000a004401c80a7068a080c09e4011800a002c18b80391a72029a002c033002200640518009001a050c002801f00620044019800d0032050c00291a1022e098c003401f81ea14f41908df500e6050200cc033002200140068143220a00cc00880270062441c00385a7001a050c066811f025a02142e1841b292e0a2a008c0210022008400c8031000a441c0038025003e00540189107000e002429e802521ce002200fc009098200348ad801f076e47f42ca80eb02fa0afc02b4025819e001400680d9004a4684882820703fe047c01a8029005a14e4071402d800a031408280090be6003c32c8ead11ca4e7c34184010986039c0bf913901a500a60e88fbc804b003406c8005241a030a010c019003600c4004802101b61304863805c804300840048031000a09bc8d58f21076e007c8708623018a033c26183bb11c234e410091768043003405e80090062036426080050732046402d862319fe0edc00fc6570cb201e437c401d8066003403580bc8033009c00d801d000a003401980bd00d6001c02d86110031007600e801f004a00840674025803e0094176864329ca00141cc9105234252a408f81f90c2204a401680e2804b036c010c0210d021844020401f800a0e6400680070086003c9bd812b1d5a44146ed841b0516047ca4b80a6803b00140068263000e44148d08203024100160048005001a014400e8059003600fc0068029004a016a00ec051000a00a401f801d017e030c02b91fd0062007c11c800f26f6001c03486110251007e09f867300d233fc1db93f8803b00fc0258031003a003c2d580510cb221a416d804e803b00fc0258031003e014436d85ad003a130487391fd0b2a14dc08480fb02f2019421e88d508724e5a00ec03f0052012c00e810501a6013489c80cb03a205e4980912d285e033a028c005007e00cc06680f5018214f40258050800b00fc030819300660012030c01b001a00a4030805b017a0364075853d001a00cc0a182ed1a9209b42c890e7097200c4050880f000e003c75684d52199018600d80291c2201c400b80ae809b1b6c3e980d107b21be201fc00d0172022c01480890066021c00d80e91a7203b40e18129007e4ad403d403f8c22161c00385bb00c100a60138029011600c400491fd01d900a601480310066013401f800d0152020400680a91bfa038c8fe8008809b01fc018808300520034054800912e6194400385a700be049c29e943b0099020e0148033007d01fe03f8008810337f4077407f805200340548031006600fc08a813901ca04bc061407d809202e2039c6cf1cf100b618885af046e032c0e89275128e18f412e802d03ed00861318021006101ae02480d90286016c08082ed00d6003c6ed8ead238a4df434386610166106c145841f085a13540fe865f0a320024730817f01ad01ae02480d900b60f7c1cc800900861e840184049803602f41cc85c100e60124018805b001203ac29e8143119e01ac03cc6db001d01260f686450ea211bc08d804880e701bc004810900d6006c05e406b80b600242c9859102f212e4035865700e64484892805880e7040c0f180d10af202d45f080310c8a05ca035d37d0285012e131801e800b00fc002401f801a019c0318007005200cc039801f0096019c031801b00d6001a00fd38307ae007a035c01d284200740148025817a0bb401240198032433200ec029003a01ac00381eb00e700cc32a806680d70024014805d0a7a007401885dd21ce036a00ec01d02f200a4004913900b90076014801d011e036a00ec029135a024c00484d3003a029c035811f035e4fc40e18561284a0f92035c029001a016c6fe938700e10076006805b0a8a14ec0709337260e007400340638052191401b4051a1ce00c2025c06b0286045c13a402980524e0c13686dd07ae441c003804b03b21be2014c03900521bd41ec83d1220e012c30d800d01521334039806313ea03440528fbd036206241d483a7013e01e42cc830d0786014203cc0d1014a1bd437b803300fe027406482b3139618642db94ee80e7))) (q (ReplayFast.packedGroup 4 0x21c00884b9218d0046001800b104e4462003c1c91a72005c0a140038066002c00281ed0c3200640028033001a001c00d8011002a03ac07680f50042000c02e843b00610086076800d01d6008402f91048043001400680df01d5004636d800b000a07b401980110042194c058842b004600c42da8673064e53bc127883e8047001403680068043001c00c8005000600c400e8011012200ac98b801b012602248b48070803b0014006801b0039004600d8019000a003400380110042508400ec01d0171008602d80890242441200cc005011e001400581ed006618640068005003e00841bd801901de03ac02f8dfc8033002c002801f03da00e401186f7004a00646a78390804b00c4010800b06f60034002801f088a00248af803900461bdc01286db048201d2012c3d9001a00cc005800503da007c36d815d088a11bc00386bb0d720e9402992d71c5e093c08b810b023a23ec38340238db61be496e912d21aa062c19c80768043006c0f9830c80331aec5a14013829215aa005c0110016006433e8013001a001401080250172026405a802301d500962ee8049000d008e005800d0f7202ca010c005001a004400580190cfa177400f807d000d004e009800d001602cc02c8ea501d5004e002801f001a004c00580b88027019c32286530c9e) (q (ReplayFast.packedGroup 2 0x12003c009000a000c2ff8033000e002c02e800303da003c36782110ae2004a003c011002a007c00380c0802b000c0058443002a07e48ae8237001e4f9c018401585da000c00582a7219a025428782fa80230044044805b002a0012008c005003a004400ac3210006002c1a08dcb234100460768033000a) (ReplayFast.packedGroup 0 0x40019107001a006c0038005019e1774001400589a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36922 : (runProg 6 (evenMask 217) (s36922,get4 s36922 0) p36922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h110 h111 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36922 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4256,Z7547,(R u1 Z4 1)⟩,⟨Z881,Z5308,Z881,Z881⟩,⟨(R u1 Z1666 1),Z5869,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6923,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4479 u107 107),(R Z7742 u28 28),(R Z189 u76 76)⟩,⟨Z1056,(R Z5445 u107 107),Z1056,Z1056⟩,⟨Z1823,Z6366,Z1823,Z1823⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7061,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z389 1),Z4702,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z5592,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1976 u110 110),Z6731,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3321,Z7203,Z3321,Z3321⟩⟩,⟨⟨Z618,(R Z5027 u107 107),Z618,Z618⟩,⟨Z1393,Z5700,Z1393,Z1393⟩,⟨(R u12 Z2257 12),Z6825,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3663,Z7332,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4308,(R Z7593 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),Z5350,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1720,Z6014,Z1720,Z1720⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6949 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z271,(R Z4524 u109 109),Z7777,Z271⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5475 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1853,Z6446,Z1853,Z1853⟩,⟨(R u57 Z2945 57),(R Z7085 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z443 12),Z4940,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u57 Z1242 57),(R (R Z5617 u107 107) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u48 48),Z6751,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3382,Z7234,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5204,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5745,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6852,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,⟨Z3966,Z7407,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4354,(R Z7647 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z5374 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1753,Z6118,Z1753,Z1753⟩,⟨(R u126 Z2800 126),(R Z6994 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4582,Z7833,(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5504,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1879,(R Z6542 u28 28),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4973,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5650,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),Z6779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3489,Z7266,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),Z5245,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,Z5776,Z1564,Z1564⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,⟨Z4107,Z7455,Z4107,Z4107⟩⟩⟩,⟨⟨⟨Z88,Z4428,(R Z7691 u28 28),Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5395 u109 109),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1776,Z6238,Z1776,Z1776⟩,⟨Z2832,Z7041,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z341 7),(R Z4631 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5545,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6658,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3071,Z7179,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z548 12),Z5002,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1361,(R (R Z5672 u107 107) u109 109),Z1361,Z1361⟩,⟨(R Z2187 u110 110),Z6801,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3548,Z7295,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z823 1),Z5272,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,(R Z5811 u107 107),Z1614,Z1614⟩,⟨(R u116 Z2640 116),Z6902,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨(R Z4218 u107 107),Z7506,(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4272,Z7563,(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5318 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1692 65),Z5966,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2703 116),Z6927,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4492,(R Z7748 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,Z5450,Z1064,Z1064⟩,⟨Z1831,Z6382,Z1831,Z1831⟩,⟨(R u116 Z2905 116),Z7069,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4716,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1220 84),Z5596,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1990 7),Z6737,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,Z7210,Z3328,Z3328⟩⟩,⟨⟨Z631,Z5042,Z631,Z631⟩,⟨(R u84 Z1425 84),(R Z5708 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 Z2280 112),Z6833,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3691,Z7339,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4322,Z7608,(R u65 Z29 65)⟩,⟨Z915,(R Z5355 u109 109),Z915,Z915⟩,⟨Z1726,Z6046,Z1726,Z1726⟩,⟨Z2749,(R Z6961 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z289,Z4540,Z7787,Z289⟩,⟨Z1105,(R Z5479 u107 107),Z1105,Z1105⟩,⟨Z1857,Z6466,Z1857,Z1857⟩,⟨(R u121 Z2949 121),Z7101,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4946,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1265 121),(R Z5623 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2070 112),Z6755,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3388,Z7244,Z3388,Z3388⟩⟩,⟨⟨Z683,Z5212,Z683,Z683⟩,⟨Z1487,(R Z5755 u107 107),Z1487,Z1487⟩,⟨(R u57 Z2515 57),Z6859,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4064,Z7423,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4372,Z7660,(R u1 Z45 1)⟩,⟨(R u84 Z998 84),Z5379,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1758,Z6142,Z1758,Z1758⟩,⟨(R u126 Z2809 126),(R Z7000 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4600 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5519,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1903,(R Z6566 u28 28),Z1903,Z1903⟩,⟨(R u57 Z3020 57),Z7145,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z491,(R Z4982 u107 107),Z491,Z491⟩,⟨Z1317,Z5657,Z1317,Z1317⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6784,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3501,Z7272,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z770 12),(R Z5250 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1578 u63 63),Z5781,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6888,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4116,Z7464,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4440 u109 109),Z7699,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5413,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1788,Z6306,Z1788,Z1788⟩,⟨Z2852,Z7046,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z361 71),(R Z4642 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5554 u107 107),Z1182,Z1182⟩,⟨Z1954,Z6714,Z1954,Z1954⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7188,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z555 12),Z5010,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1372,(R Z5677 u107 107),Z1372,Z1372⟩,⟨Z2209,Z6810,Z2209,Z2209⟩,⟨Z3609,Z7299,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5277 u107 107) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5824 u109 109),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2646 116),(R Z6907 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z4223 u109 109),Z7516,(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4279 u107 107),(R Z7578 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z5336,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6934,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4502,(R Z7755 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,Z5462,Z1073,Z1073⟩,⟨Z1845,Z6406,Z1845,Z1845⟩,⟨(R u116 Z2916 116),Z7073,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4922,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,Z5604,Z1224,Z1224⟩,⟨Z2031,Z6741,Z2031,Z2031⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5052,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1433,Z5714,Z1433,Z1433⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z6841 u28 28),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3823,(R Z7358 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4333 u107 107),Z7623,(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5360,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1734,(R Z6062 u28 28),Z1734,Z1734⟩,⟨Z2758,Z6976,Z2758,Z2758⟩⟩,⟨⟨Z293,Z4548,Z7804,Z293⟩,⟨Z1121,(R Z5485 u109 109),Z1121,Z1121⟩,⟨(R u116 Z1861 116),(R Z6494 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2955 121),Z7114,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z465,Z4954,Z465,Z465⟩,⟨(R u121 Z1274 121),(R Z5630 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2074 112),Z6759,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3427,(R Z7250 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5219,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5759 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6865,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4074,Z7440,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4388 u107 107),Z7669,(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),(R Z5385 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1762,Z6166,Z1762,Z1762⟩,⟨(R u126 Z2816 126),Z7018,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4610 u107 107),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u7 Z1149 7),(R Z5524 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1923 u103 103) u109 109),Z6598,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u57 Z3033 57),Z7158,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4992,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1337 u94 94),Z5661,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6788,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3517,Z7278,Z3517,Z3517⟩⟩,⟨⟨(R u112 Z799 112),Z5255,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u127 Z1583 127),(R (R Z5791 u107 107) u109 109),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u116 Z2599 116),Z6892,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4196,Z7475,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4456,Z7713,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5431,Z1044,Z1044⟩,⟨(R Z1814 u103 103),Z6326,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u127 Z2860 127),Z7052,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4678,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1202,Z5575,Z1202,Z1202⟩,⟨Z1962,Z6719,Z1962,Z1962⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7192 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),Z5016,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1379,(R Z5683 u109 109),Z1379,Z1379⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨Z3632,Z7303,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z853 65),(R Z5283 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1649,(R Z5833 u109 109),Z1649,Z1649⟩,⟨Z2652,Z6913,Z2652,Z2652⟩,⟨Z4232,(R Z7524 u28 28),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4294,(R Z7589 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R Z5343 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,Z5998,Z1706,Z1706⟩,⟨(R u116 Z2713 116),Z6939,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z267,Z4507,(R Z7765 u28 28),Z267⟩,⟨Z1077,Z5469,Z1077,Z1077⟩,⟨Z1849,Z6422,Z1849,Z1849⟩,⟨(R Z2928 u128 128),Z7077,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,Z5611,Z1228,Z1228⟩,⟨Z2046,Z6747,Z2046,Z2046⟩,⟨Z3375,Z7226,Z3375,Z3375⟩⟩,⟨⟨Z657,Z5198,Z657,Z657⟩,⟨Z1447,(R Z5723 u107 107),Z1447,Z1447⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z6847 u28 28),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3866,Z7383,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4340 u109 109),Z7639,(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z5365 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1746,Z6086,Z1746,Z1746⟩,⟨(R Z2767 u125 125),Z6986,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z297,Z4566,Z7822,Z297⟩,⟨(R Z1127 u94 94),Z5496,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1871,Z6514,Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z7128 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,Z4963,Z483,Z483⟩,⟨(R u121 Z1280 121),Z5643,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z6772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,(R Z7256 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),Z5235,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,(R Z5765 u109 109),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6873,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4084,(R Z7447 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4416,Z7678,(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R Z5391 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1768,(R Z6194 u28 28),Z1768,Z1768⟩,⟨Z2826,Z7033,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),(R Z4616 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5529,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1931,Z6630,Z1931,Z1931⟩,⟨(R u121 Z3048 121),Z7169,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4997,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1341,Z5667,Z1341,Z1341⟩,⟨Z2177,(R Z6796 u28 28),Z2177,Z2177⟩,⟨Z3524,Z7286,Z3524,Z3524⟩⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨(R u127 Z1594 127),(R Z5805 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2629,Z6896,Z2629,Z2629⟩,⟨Z4208,(R Z7491 u28 28),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4472,Z7729,(R Z164 u20 20)⟩,⟨Z1050,Z5439,Z1050,Z1050⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,⟨(R u127 Z2869 127),Z7057,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4685,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1208 u20 20),Z5587,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z1971 u110 110),Z6725,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7196,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z599,(R (R Z5021 u107 107) u109 109),Z599,Z599⟩,⟨Z1389,Z5694,Z1389,Z1389⟩,⟨Z2250,Z6821,Z2250,Z2250⟩,⟨Z3642,Z7314,Z3642,Z3642⟩⟩,⟨⟨Z864,Z5298,Z864,Z864⟩,⟨(R (R Z1656 u94 94) u128 128),Z5858,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2659,Z6919,Z2659,Z2659⟩,⟨Z4243,(R Z7530 u28 28),Z4243,Z4243⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4260,Z7548,(R u1 Z6 1)⟩,⟨Z882,Z5310,Z882,Z882⟩,⟨(R u1 Z1672 1),Z5954,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2700 116),Z6924,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z194,(R Z4480 u107 107),(R Z7743 u28 28),Z194⟩,⟨Z1058,(R Z5446 u109 109),Z1058,Z1058⟩,⟨Z1825,Z6370,Z1825,Z1825⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7062,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z392 1),Z4704,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z5593,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1981 7),Z6732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3323,Z7204,Z3323,Z3323⟩⟩,⟨⟨Z620,(R Z5030 u109 109),Z620,Z620⟩,⟨Z1421,Z5702,Z1421,Z1421⟩,⟨(R u12 Z2258 12),(R Z6829 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3665,(R Z7333 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4314,(R Z7596 u28 28),(R u65 Z26 65)⟩,⟨Z907,Z5352,Z907,Z907⟩,⟨Z1723,Z6026,Z1723,Z1723⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6950,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z284,Z4530,Z7778,Z284⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5476 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1854 116),Z6450,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2946 57),Z7089,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z444 12),Z4941,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u57 Z1245 57),(R Z5619 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2067 112),Z6752,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3384,(R Z7238 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5206,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5748,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2507,Z6856,Z2507,Z2507⟩,⟨Z3967,(R Z7413 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4356,(R Z7648 u28 28),(R u1 Z42 1)⟩,⟨Z958,Z5376,Z958,Z958⟩,⟨Z1755,Z6122,Z1755,Z1755⟩,⟨(R u126 Z2803 126),(R Z6995 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4584,Z7839,(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5506,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1885,(R Z6546 u28 28),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4976,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5653,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6780,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3491,Z7267,Z3491,Z3491⟩⟩,⟨⟨Z758,Z5247,Z758,Z758⟩,⟨Z1565,Z5777,Z1565,Z1565⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6885,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4108,Z7457,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4434 u107 107),(R Z7692 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),Z5406,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1779,Z6270,Z1779,Z1779⟩,⟨Z2837,Z7042,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z342 7),(R Z4635 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5548,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6674,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7181,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5003 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5674 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2188 u110 110),Z6802,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3550,Z7296,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z825 1),Z5273,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5812 u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2642 116),Z6903,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R Z4219 u107 107),Z7508,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4274,(R Z7568 u28 28),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R Z5319 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),Z5970,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2704 116),Z6928,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4494,(R Z7749 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,Z5451,Z1067,Z1067⟩,⟨Z1833,Z6386,Z1833,Z1833⟩,⟨Z2907,Z7070,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z415 65),Z4722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z5598,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1993 7),(R Z6738 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,Z7211,Z3351,Z3351⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5045,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1427,(R Z5709 u109 109),Z1427,Z1427⟩,⟨(R u112 Z2285 112),Z6834,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3694,Z7347,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4328,Z7613,(R u65 Z30 65)⟩,⟨Z917,Z5357,Z917,Z917⟩,⟨Z1729,Z6050,Z1729,Z1729⟩,⟨Z2752,Z6965,Z2752,Z2752⟩⟩,⟨⟨Z290,Z4543,Z7798,Z290⟩,⟨Z1112,(R Z5482 u109 109),Z1112,Z1112⟩,⟨(R u116 Z1858 116),Z6470,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2951 121),Z7107,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z455 12),Z4947,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u121 Z1268 121),(R Z5626 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2071 112),Z6756,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3390,Z7247,Z3390,Z3390⟩⟩,⟨⟨Z689,(R Z5213 u107 107),Z689,Z689⟩,⟨Z1490,(R Z5756 u107 107),Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z6862,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4068,Z7428,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4379,Z7661,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5380,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1759,Z6146,Z1759,Z1759⟩,⟨(R u126 Z2812 126),Z7003,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4602 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z5521,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6574,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z3021 57),Z7148,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4987,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1322,Z5658,Z1322,Z1322⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6785,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3503,Z7273,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z775 12),Z5252,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1579 u63 63),Z5784,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2587 116),Z6889,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z4190,Z7469,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4447,Z7705,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),Z5415,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1789,(R Z6310 u28 28),Z1789,Z1789⟩,⟨(R u127 Z2853 127),Z7047,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4643 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1191,(R Z5556 u107 107),Z1191,Z1191⟩,⟨Z1956,Z6715,Z1956,Z1956⟩,⟨(R u116 Z3117 116),Z7189,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5012 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1373,(R Z5678 u107 107),Z1373,Z1373⟩,⟨(R (R Z2210 u47 47) u171 171),Z6811,(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,⟨Z3610,Z7300,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),(R Z5279 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1637,(R Z5826 u109 109),Z1637,Z1637⟩,⟨(R u116 Z2647 116),Z6909,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R Z4224 u109 109),Z7518,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4280 u107 107),Z7582,(R u1 Z18 1)⟩,⟨Z897,Z5338,Z897,Z897⟩,⟨(R u65 Z1701 65),Z5986,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6936 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4504,(R Z7758 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R Z5464 u107 107),Z1074,Z1074⟩,⟨Z1846,(R Z6410 u28 28),Z1846,Z1846⟩,⟨(R u116 Z2917 116),Z7074,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4925,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),Z5606,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2033,Z6742,Z2033,Z2033⟩,⟨Z3359,Z7221,Z3359,Z3359⟩⟩,⟨⟨Z652,Z5054,Z652,Z652⟩,⟨(R u84 Z1435 84),Z5715,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z6842 u28 28),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3824,Z7364,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4334 u107 107),Z7629,(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z5361,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1740,Z6066,Z1740,Z1740⟩,⟨Z2761,Z6978,Z2761,Z2761⟩⟩,⟨⟨Z294,(R Z4554 u107 107),Z7808,Z294⟩,⟨(R Z1123 u94 94),(R Z5486 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1863 116),Z6502,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2956 121),(R Z7118 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,Z4956,Z472,Z472⟩,⟨(R u121 Z1276 121),Z5638,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2076 112),Z6760,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3428,(R Z7251 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5220,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5762 u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z6868,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4075,Z7443,Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4399,Z7673,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5386 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1763,Z6174,Z1763,Z1763⟩,⟨(R u126 Z2818 126),Z7022,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R Z4612 u107 107),Z334,Z334⟩,⟨(R u71 Z1158 71),Z5526,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1924,Z6602,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z7159,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4993 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1338,(R Z5663 u107 107),Z1338,Z1338⟩,⟨Z2164,Z6789,Z2164,Z2164⟩,⟨Z3519,Z7279,Z3519,Z3519⟩⟩,⟨⟨(R u112 Z800 112),Z5256,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u127 Z1586 127),(R (R Z5793 u107 107) u109 109),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u116 Z2602 116),Z6893,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z4203,Z7478,Z4203,Z4203⟩⟩⟩,⟨⟨⟨Z141,Z4462,Z7714,Z141⟩,⟨Z1046,Z5433,Z1046,Z1046⟩,⟨(R Z1815 u107 107),Z6330,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u127 Z2862 127),Z7054,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4679,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),Z5579,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1963,Z6720,Z1963,Z1963⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7193,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5017,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1384,(R Z5684 u109 109),Z1384,Z1384⟩,⟨Z2244,Z6817,Z2244,Z2244⟩,⟨Z3633,Z7308,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z854 65),(R Z5287 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1653 u94 94),(R Z5835 u109 109),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2655,Z6916,Z2655,Z2655⟩,⟨Z4238,(R Z7525 u28 28),Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4300,(R Z7590 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z5344 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨Z2719,Z6940,Z2719,Z2719⟩⟩,⟨⟨Z268,Z4508,Z7770,Z268⟩,⟨Z1079,Z5470,Z1079,Z1079⟩,⟨(R u116 Z1850 116),Z6426,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2939 57),Z7078,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1232,Z5612,Z1232,Z1232⟩,⟨(R Z2052 u48 48),Z6748,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3376,Z7227,Z3376,Z3376⟩⟩,⟨⟨Z663,(R Z5200 u109 109),Z663,Z663⟩,⟨Z1461,(R Z5730 u109 109),Z1461,Z1461⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6849,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3868,Z7384,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4346,(R Z7644 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z5367,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1749,Z6102,Z1749,Z1749⟩,⟨(R Z2769 u125 125),Z6988,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z298,Z4568,Z7823,Z298⟩,⟨(R Z1128 u94 94),Z5497,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1873,Z6518,Z1873,Z1873⟩,⟨(R u121 Z2963 121),(R Z7129 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z484,Z4964,Z484,Z484⟩,⟨Z1282,Z5645,Z1282,Z1282⟩,⟨(R u57 Z2089 57),Z6773,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3447,Z7259,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),Z5237,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1555,(R Z5766 u109 109),Z1555,Z1555⟩,⟨(R u121 Z2550 121),Z6874,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R Z4088 u107 107),(R Z7448 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,Z7684,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5392 u109 109),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1770,Z6214,Z1770,Z1770⟩,⟨Z2828,Z7037,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z338 7),(R Z4626 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5530,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1937,Z6634,Z1937,Z1937⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7173,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4998,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1352,Z5668,Z1352,Z1352⟩,⟨(R Z2183 u110 110),Z6798,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3545,Z7289,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R Z5268 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1597 127),(R Z5807 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2632,Z6897,Z2632,Z2632⟩,⟨Z4211,Z7495,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4474,(R Z7735 u28 28),(R u84 Z179 84)⟩,⟨Z1051,Z5441,Z1051,Z1051⟩,⟨Z1819,Z6354,Z1819,Z1819⟩,⟨(R Z2874 u103 103),(R Z7058 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u71 Z370 71),Z4686,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),Z5588,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1972 u110 110),Z6726,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩,⟨⟨Z603,(R Z5023 u107 107),Z603,Z603⟩,⟨Z1390,Z5695,Z1390,Z1390⟩,⟨(R u12 Z2251 12),Z6822,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3645,Z7320,Z3645,Z3645⟩⟩,⟨⟨Z869,Z5301,Z869,Z869⟩,⟨(R (R Z1658 u94 94) u128 128),Z5860,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2665,Z6920,Z2665,Z2665⟩,⟨Z4246,Z7533,Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4266,Z7553,(R u1 Z7 1)⟩,⟨Z883,Z5315,Z883,Z883⟩,⟨(R u1 Z1678 1),Z5958,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6925,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4484 u109 109),(R Z7744 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,Z5448,Z1060,Z1060⟩,⟨Z1827,Z6374,Z1827,Z1827⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7063,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),Z4711,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1217,Z5594,Z1217,Z1217⟩,⟨(R u7 Z1984 7),Z6733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3325,(R Z7205 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z621,(R Z5031 u109 109),Z621,Z621⟩,⟨(R u84 Z1422 84),Z5703,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u12 Z2262 12),Z6831,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3689,Z7334,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4316,Z7599,(R u65 Z27 65)⟩,⟨Z908,Z5353,Z908,Z908⟩,⟨Z1724,Z6030,Z1724,Z1724⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6953,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z287,Z4531,Z7782,Z287⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5477 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1855,(R Z6454 u28 28),Z1855,Z1855⟩,⟨(R u57 Z2947 57),Z7095,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z446,(R Z4943 u107 107),Z446,Z446⟩,⟨(R u57 Z1248 57),(R Z5621 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,Z6753,Z2068,Z2068⟩,⟨Z3385,Z7242,Z3385,Z3385⟩⟩,⟨⟨Z679,Z5210,Z679,Z679⟩,⟨Z1484,Z5750,Z1484,Z1484⟩,⟨(R u57 Z2509 57),Z6857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4056,Z7417,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4362,(R Z7651 u28 28),(R u1 Z43 1)⟩,⟨Z969,Z5377,Z969,Z969⟩,⟨Z1756,Z6126,Z1756,Z1756⟩,⟨(R u126 Z2806 126),(R Z6996 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4592 u107 107) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5509,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1893,(R Z6550 u28 28),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4977,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5654 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,Z6782,Z2136,Z2136⟩,⟨Z3498,Z7268,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z759 12),Z5248,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1574,Z5779,Z1574,Z1574⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6886,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4112,Z7461,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4436 u107 107),(R Z7693 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5408,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1782,Z6294,Z1782,Z1782⟩,⟨Z2848,(R Z7043 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),(R Z4636 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5549,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1951,Z6698,Z1951,Z1951⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7182,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z551 12),Z5006,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5675 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2198,Z6806,Z2198,Z2198⟩,⟨Z3551,(R Z7297 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z827 1),Z5274,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5814 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2644 116),Z6905,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨(R Z4220 u107 107),(R Z7512 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4276,Z7572,(R u1 Z15 1)⟩,⟨(R u84 Z891 84),Z5325,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),Z5974,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6932,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4498,(R Z7750 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,Z5452,Z1070,Z1070⟩,⟨Z1836,Z6398,Z1836,Z1836⟩,⟨Z2908,Z7071,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),Z4724,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R Z5599 u107 107),Z1222,Z1222⟩,⟨(R u7 Z1996 7),Z6739,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z7214,Z3352,Z3352⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5048,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u84 Z1429 84),Z5711,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6835,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3696,(R Z7355 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4330,Z7614,(R u65 Z31 65)⟩,⟨Z932,Z5358,Z932,Z932⟩,⟨Z1731,Z6054,Z1731,Z1731⟩,⟨Z2755,Z6971,Z2755,Z2755⟩⟩,⟨⟨Z291,Z4545,Z7799,Z291⟩,⟨Z1114,(R Z5483 u109 109),Z1114,Z1114⟩,⟨Z1859,Z6478,Z1859,Z1859⟩,⟨(R u121 Z2952 121),Z7109,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4949,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1270 121),(R Z5627 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,Z6757,Z2072,Z2072⟩,⟨Z3413,(R Z7248 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z699 u94 94),(R Z5214 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5757 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z6863,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4072,Z7429,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4384,Z7663,(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),(R (R Z5382 u107 107) u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1760,Z6150,Z1760,Z1760⟩,⟨(R u126 Z2813 126),Z7009,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4603 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z5522,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1921 u103 103) u109 109),Z6582,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R u57 Z3022 57),Z7153,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,Z4989,Z493,Z493⟩,⟨Z1328,Z5659,Z1328,Z1328⟩,⟨(R (R Z2160 u58 58) u170 170),Z6786,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3505,Z7274,Z3505,Z3505⟩⟩,⟨⟨(R Z782 u48 48),Z5253,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1580,Z5786,Z1580,Z1580⟩,⟨(R u116 Z2589 116),Z6890,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z4192,Z7470,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4450,Z7707,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5419,Z1023,Z1023⟩,⟨Z1791,Z6314,Z1791,Z1791⟩,⟨Z2855,Z7048,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z363 71),(R Z4644 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z5557 u107 107),Z1197,Z1197⟩,⟨Z1957,Z6716,Z1957,Z1957⟩,⟨(R Z3120 u128 128),Z7190,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5013 u109 109),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1375,(R Z5681 u109 109),Z1375,Z1375⟩,⟨(R (R Z2212 u47 47) u171 171),Z6812,(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,⟨Z3611,Z7301,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z849 65),(R Z5280 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1638,(R Z5829 u109 109),Z1638,Z1638⟩,⟨(R u116 Z2649 116),Z6911,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4230,(R Z7522 u28 28),Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4283 u109 109),Z7587,(R u65 Z19 65)⟩,⟨Z899,Z5340,Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z5990 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6937,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z247,Z4505,(R Z7759 u28 28),Z247⟩,⟨Z1075,Z5467,Z1075,Z1075⟩,⟨(R u116 Z1847 116),Z6414,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2920,Z7075,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z427 65),Z4927,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),(R Z5608 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2036,Z6743,Z2036,Z2036⟩,⟨Z3372,Z7222,Z3372,Z3372⟩⟩,⟨⟨Z653,Z5196,Z653,Z653⟩,⟨(R u84 Z1438 84),(R Z5720 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z6843 u28 28),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3825,Z7373,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z35,(R Z4335 u107 107),(R Z7633 u28 28),Z35⟩,⟨(R Z942 u20 20),Z5363,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1743,Z6074,Z1743,Z1743⟩,⟨Z2764,(R Z6982 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z295,(R Z4559 u109 109),Z7814,Z295⟩,⟨(R Z1124 u94 94),Z5494,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u116 Z1864 116),Z6506,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2957 121),Z7119,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,(R Z4957 u107 107),Z473,Z473⟩,⟨(R u121 Z1277 121),Z5639,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u103 103),Z6763,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3441,(R Z7252 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5223,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),(R Z5763 u109 109),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2544 121),Z6869,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z4076,(R Z7444 u28 28),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4408,Z7674,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5387 u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1764,Z6182,Z1764,Z1764⟩,⟨Z2821,Z7023,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z335 7),(R Z4614 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5527,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1925,Z6610,Z1925,Z1925⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7162,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4994 u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1339 u94 94),(R Z5664 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2166,Z6794,Z2166,Z2166⟩,⟨Z3521,Z7282,Z3521,Z3521⟩⟩,⟨⟨(R u112 Z804 112),Z5258,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u127 Z1588 127),(R (R Z5794 u107 107) u109 109),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2611,Z6894,Z2611,Z2611⟩,⟨Z4204,Z7482,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4464,Z7719,(R u12 Z156 12)⟩,⟨Z1047,(R Z5434 u107 107),Z1047,Z1047⟩,⟨(R (R Z1816 u103 103) u107 107),Z6334,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2864,Z7055,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z367 71),Z4682,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),Z5582,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1966,Z6723,Z1966,Z1966⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7194,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u140 140),Z5018,(R (R (R u12 Z570 12) u28 28) u140 140),(R (R (R u12 Z570 12) u28 28) u140 140)⟩,⟨Z1385,(R Z5685 u109 109),Z1385,Z1385⟩,⟨Z2245,Z6818,Z2245,Z2245⟩,⟨Z3635,Z7309,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z856 65),(R Z5288 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5854,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2656,Z6917,Z2656,Z2656⟩,⟨Z4239,(R Z7526 u28 28),Z4239,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4305,(R Z7591 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z5347,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1713,Z6006,Z1713,Z1713⟩,⟨Z2735,Z6941,Z2735,Z2735⟩⟩,⟨⟨Z269,Z4514,Z7772,Z269⟩,⟨Z1082,Z5471,Z1082,Z1082⟩,⟨Z1851,Z6430,Z1851,Z1851⟩,⟨(R u57 Z2940 57),Z7083,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,Z4935,Z436,Z436⟩,⟨Z1235,Z5613,Z1235,Z1235⟩,⟨Z2053,Z6749,Z2053,Z2053⟩,⟨Z3378,(R Z7228 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5202,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5738,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6850,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3927,(R Z7401 u28 28),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4348,(R Z7645 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z5371,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1751,Z6110,Z1751,Z1751⟩,⟨(R Z2770 u125 125),(R Z6992 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4575,Z7826,(R u7 Z304 7)⟩,⟨Z1129,Z5499,Z1129,Z1129⟩,⟨Z1874,(R Z6534 u28 28),Z1874,Z1874⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7130 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z485,Z4967,Z485,Z485⟩,⟨Z1288,Z5647,Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z6774,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3469,Z7261,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R Z5238 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1556,Z5774,Z1556,Z1556⟩,⟨(R u121 Z2551 121),Z6877,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z4098,(R Z7449 u28 28),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4423,(R Z7689 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R Z5393 u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1771,Z6218,Z1771,Z1771⟩,⟨Z2829,Z7038,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z339 7),(R Z4627 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5540,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6638,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7176,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4999,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1358,Z5669,Z1358,Z1358⟩,⟨(R Z2185 u110 110),Z6799,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3546,Z7293,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),(R Z5269 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1600 u79 79),(R Z5808 u107 107),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2633,Z6900,Z2633,Z2633⟩,⟨Z4212,(R Z7502 u28 28),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4476,(R Z7740 u28 28),(R u84 Z183 84)⟩,⟨Z1053,Z5443,Z1053,Z1053⟩,⟨Z1820,Z6358,Z1820,Z1820⟩,⟨Z2878,Z7059,Z2878,Z2878⟩⟩,⟨⟨Z386,Z4688,Z386,Z386⟩,⟨Z1210,(R Z5589 u107 107),Z1210,Z1210⟩,⟨(R Z1974 u110 110),Z6727,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3318,Z7198,Z3318,Z3318⟩⟩,⟨⟨Z609,(R Z5024 u107 107),Z609,Z609⟩,⟨Z1391,Z5696,Z1391,Z1391⟩,⟨(R u12 Z2252 12),Z6823,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3649,(R Z7322 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z871,Z5304,Z871,Z871⟩,⟨Z1659,Z5864,Z1659,Z1659⟩,⟨(R u116 Z2695 116),Z6921,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z4248,Z7539,Z4248,Z4248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4268,Z7557,(R u1 Z12 1)⟩,⟨Z884,Z5317,Z884,Z884⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6926,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4490,(R Z7747 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,Z5449,Z1062,Z1062⟩,⟨Z1829,Z6378,Z1829,Z1829⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7068,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z401 1),Z4714,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1219 84),Z5595,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),Z6735,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,Z7209,Z3326,Z3326⟩⟩,⟨⟨Z625,(R Z5034 u109 109),Z625,Z625⟩,⟨Z1424,Z5705,Z1424,Z1424⟩,⟨(R u112 Z2279 112),Z6832,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3690,Z7337,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4321,Z7605,(R u65 Z28 65)⟩,⟨Z910,(R Z5354 u107 107),Z910,Z910⟩,⟨Z1725,Z6034,Z1725,Z1725⟩,⟨Z2748,Z6955,Z2748,Z2748⟩⟩,⟨⟨Z288,Z4539,Z7783,Z288⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5478 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1856 116),Z6462,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7097 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4944 u109 109),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1250 57),(R Z5622 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2069,(R Z6754 u28 28),Z2069,Z2069⟩,⟨Z3386,Z7243,Z3386,Z3386⟩⟩,⟨⟨Z680,Z5211,Z680,Z680⟩,⟨Z1485,(R (R Z5753 u107 107) u109 109),Z1485,Z1485⟩,⟨(R u57 Z2512 57),Z6858,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4060,Z7419,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4364,Z7654,(R u1 Z44 1)⟩,⟨(R u84 Z997 84),Z5378,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1757,(R Z6130 u28 28),Z1757,Z1757⟩,⟨(R u126 Z2807 126),(R Z6997 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4599 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5511,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1894,(R Z6554 u28 28),Z1894,Z1894⟩,⟨Z3018,Z7139,Z3018,Z3018⟩⟩,⟨⟨(R Z490 u76 76),Z4979,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1316,(R Z5655 u109 109),Z1316,Z1316⟩,⟨Z2151,(R Z6783 u28 28),Z2151,Z2151⟩,⟨Z3500,Z7271,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z764 12),(R Z5249 u107 107),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1577 u63 63),Z5780,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6887,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4114,Z7463,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4438 u109 109),(R Z7696 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5410,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1787,Z6298,Z1787,Z1787⟩,⟨(R Z2850 u63 63),Z7044,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4638 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,(R Z5553 u107 107),Z1177,Z1177⟩,⟨Z1953,Z6713,Z1953,Z1953⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7184,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z553 12),Z5009,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5676 u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2204,(R Z6808 u28 28),Z2204,Z2204⟩,⟨Z3608,Z7298,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5823 u109 109),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2645 116),Z6906,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R Z4222 u109 109),Z7513,(R Z4222 u109 109),(R Z4222 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4278 u107 107),Z7574,(R u1 Z16 1)⟩,⟨(R u84 Z892 84),Z5328,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6933,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4500,(R Z7754 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,Z5459,Z1072,Z1072⟩,⟨(R (R Z1839 u52 52) u164 164),Z6402,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u116 Z2910 116),(R Z7072 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,Z5603,Z1223,Z1223⟩,⟨Z2030,Z6740,Z2030,Z2030⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z650 u109 109),Z5049,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u84 Z1431 84),Z5712,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2313,(R Z6840 u28 28),Z2313,Z2313⟩,⟨Z3756,(R Z7356 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4332,Z7619,(R u65 Z32 65)⟩,⟨Z935,Z5359,Z935,Z935⟩,⟨Z1732,Z6058,Z1732,Z1732⟩,⟨Z2757,(R Z6972 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z292,Z4546,Z7802,Z292⟩,⟨Z1118,(R Z5484 u109 109),Z1118,Z1118⟩,⟨(R u116 Z1860 116),Z6490,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2953 121),Z7112,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,Z4950,Z459,Z459⟩,⟨(R u121 Z1271 121),(R Z5629 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2073 112),Z6758,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3425,(R Z7249 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5216,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5758 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z6864,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z4073,Z7438,Z4073,Z4073⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4386 u107 107),Z7667,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5384 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1761,Z6154,Z1761,Z1761⟩,⟨(R u126 Z2815 126),Z7012,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4607 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5523 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1922 u109 109),Z6586,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3032 57),Z7154,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z496 12),Z4991,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1336 u94 94),Z5660,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6787,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3506,Z7277,Z3506,Z3506⟩⟩,⟨⟨Z798,Z5254,Z798,Z798⟩,⟨Z1581,(R (R Z5790 u107 107) u109 109),Z1581,Z1581⟩,⟨(R u116 Z2598 116),(R Z6891 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4194,Z7474,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4455,Z7708,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z5429,Z1032,Z1032⟩,⟨(R (R Z1813 u103 103) u107 107),Z6322,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u127 Z2856 127),Z7049,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4674,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,(R Z5564 u109 109),Z1198,Z1198⟩,⟨Z1960,Z6717,Z1960,Z1960⟩,⟨(R u126 Z3204 126),Z7191,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z561 12),Z5015,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1378,(R Z5682 u109 109),Z1378,Z1378⟩,⟨(R Z2213 u171 171),Z6813,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3613,Z7302,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R Z5282 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1640,(R Z5830 u109 109),Z1640,Z1640⟩,⟨Z2651,Z6912,Z2651,Z2651⟩,⟨Z4231,(R Z7523 u28 28),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4284 u109 109),(R Z7588 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),Z5342,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),Z5994,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6938,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z262,Z4506,(R Z7762 u28 28),Z262⟩,⟨Z1076,Z5468,Z1076,Z1076⟩,⟨Z1848,Z6418,Z1848,Z1848⟩,⟨(R u116 Z2923 116),Z7076,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4928 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),(R Z5609 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2042,Z6744,Z2042,Z2042⟩,⟨Z3373,Z7223,Z3373,Z3373⟩⟩,⟨⟨Z654,Z5197,Z654,Z654⟩,⟨(R Z1443 u76 76),(R Z5722 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6844 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3854,Z7379,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4336 u107 107),Z7637,(R u1 Z36 1)⟩,⟨Z943,(R Z5364 u107 107),Z943,Z943⟩,⟨Z1744,Z6082,Z1744,Z1744⟩,⟨(R Z2766 u125 125),Z6983,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z296,(R Z4560 u109 109),Z7819,Z296⟩,⟨(R Z1126 u94 94),Z5495,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1866,Z6510,Z1866,Z1866⟩,⟨(R u121 Z2961 121),Z7122,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,(R Z4958 u109 109),Z476,Z476⟩,⟨(R u121 Z1279 121),Z5641,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6764,Z2083,Z2083⟩,⟨Z3443,(R Z7253 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),Z5233,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5764 u109 109),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6870,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4078,(R Z7445 u28 28),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4414,Z7677,(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z5388 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1766,Z6190,Z1766,Z1766⟩,⟨Z2825,Z7027,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R Z4615 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5528,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1928,Z6614,Z1928,Z1928⟩,⟨(R u121 Z3046 121),Z7163,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,Z4996,Z519,Z519⟩,⟨(R Z1340 u94 94),Z5666,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2171,Z6795,Z2171,Z2171⟩,⟨Z3522,Z7283,Z3522,Z3522⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5259 u107 107),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u127 Z1592 127),(R Z5802 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2613,Z6895,Z2613,Z2613⟩,⟨Z4206,Z7485,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4470,Z7723,(R u12 Z159 12)⟩,⟨Z1049,(R Z5435 u109 109),Z1049,Z1049⟩,⟨(R (R Z1817 u103 103) u107 107),Z6346,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u127 Z2866 127),Z7056,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4683,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),Z5584,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1969,Z6724,Z1969,Z1969⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7195,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u140 140),Z5019,(R (R (R u12 Z571 12) u28 28) u140 140),(R (R (R u12 Z571 12) u28 28) u140 140)⟩,⟨Z1388,Z5693,Z1388,Z1388⟩,⟨(R u12 Z2246 12),(R Z6819 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3641,(R Z7310 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z859,(R Z5290 u109 109),Z859,Z859⟩,⟨(R (R Z1655 u94 94) u128 128),Z5855,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2657,Z6918,Z2657,Z2657⟩,⟨Z4240,(R Z7527 u28 28),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4306,(R Z7592 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z905 84),Z5348,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1718,Z6010,Z1718,Z1718⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6942,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z270,(R Z4518 u107 107),Z7776,Z270⟩,⟨Z1088,(R (R Z5473 u107 107) u109 109),Z1088,Z1088⟩,⟨(R u116 Z1852 116),Z6434,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2941 57),Z7084,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,Z4937,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5615,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2054 u48 48),Z6750,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3380,Z7232,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5203,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5741,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u112 Z2498 112),Z6851,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R Z3939 u107 107),Z7405,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4350,(R Z7646 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R Z5373 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1752,Z6114,Z1752,Z1752⟩,⟨(R Z2771 u125 125),(R Z6993 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4580,Z7829,(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z5501,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1876,(R Z6538 u28 28),Z1876,Z1876⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7131 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z486,Z4969,Z486,Z486⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5648,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),Z6775,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3472,Z7265,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R Z5239 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,Z5775,Z1559,Z1559⟩,⟨Z2556,Z6880,Z2556,Z2556⟩,⟨Z4100,(R Z7452 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z87,Z4427,(R Z7690 u28 28),Z87⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5394 u109 109),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1773,Z6230,Z1773,Z1773⟩,⟨Z2831,Z7040,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z340 7),(R Z4628 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5542 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6654,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),(R Z7178 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z547 12),Z5000,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1359,Z5670,Z1359,Z1359⟩,⟨Z2186,Z6800,Z2186,Z2186⟩,⟨Z3547,Z7294,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z821 1),Z5271,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1606,(R Z5809 u107 107),Z1606,Z1606⟩,⟨(R (R Z2634 u52 52) u179 179),Z6901,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨Z4216,Z7503,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4478 u107 107),(R Z7741 u28 28),(R u84 Z186 84)⟩,⟨Z1054,Z5444,Z1054,Z1054⟩,⟨Z1822,(R Z6362 u28 28),Z1822,Z1822⟩,⟨Z2888,Z7060,Z2888,Z2888⟩⟩,⟨⟨Z387,Z4701,Z387,Z387⟩,⟨Z1212,(R Z5590 u109 109),Z1212,Z1212⟩,⟨(R Z1975 u110 110),Z6730,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3319,Z7201,Z3319,Z3319⟩⟩,⟨⟨Z615,(R Z5026 u107 107),Z615,Z615⟩,⟨Z1392,Z5698,Z1392,Z1392⟩,⟨Z2256,Z6824,Z2256,Z2256⟩,⟨Z3651,Z7326,Z3651,Z3651⟩⟩,⟨⟨Z873,Z5305,Z873,Z873⟩,⟨(R u1 Z1663 1),Z5866,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6922 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4254,Z7542,Z4254,Z4254⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36922 ok36922)
