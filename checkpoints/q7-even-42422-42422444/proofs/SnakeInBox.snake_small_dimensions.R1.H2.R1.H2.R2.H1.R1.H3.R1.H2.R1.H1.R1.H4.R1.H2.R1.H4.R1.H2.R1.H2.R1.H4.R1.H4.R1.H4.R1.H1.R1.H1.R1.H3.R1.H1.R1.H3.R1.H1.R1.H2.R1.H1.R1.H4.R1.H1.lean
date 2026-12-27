import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s40981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 1071967769371279434) (lf 57349)) (node (lf 123708011454621) (lf 9150503889449974857772) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231053472) (lf 9372026979807314968678) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832804045) (lf 828755799320117260) (lf 14832804045) (lf 14832804045))) (node (node (lf 80999653353768227677749252) (lf 864776894657298443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 9150566944242804670516) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 1103478676466827296) (lf 44535120453701) (lf 44535120453701)) (node (lf 57181383442500) (lf 6493974572352735019030) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 12013707411) (lf 1035944471588290644) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 8486457142587358347328) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 1103496271069052996) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 7453367399271520305184) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073868947) (lf 8043645193033766928412) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515701) (lf 9371927886321861476428) (lf 1515701) (lf 1515701)) (node (lf 1794259) (lf 747672310840082440) (lf 1794259) (lf 1794259)) (node (lf 69826908110910) (lf 999900284157935664) (lf 69826908110910) (lf 69826908110910)))) (node (node (node (lf 1335431) (lf 3244351) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1103492968507588616) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 1071957875780075532) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 918828891648401540) (lf 1144008871808172043) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611234467) (lf 9372062981116543303732) (lf 11611234467) (lf 11611234467)) (node (lf 57730333810761) (lf 1103490771363348516) (lf 57730333810761) (lf 57730333810761)) (node (lf 4353927053985891008550) (lf 7231889371298733047830) (lf 4353927053985891008550) (lf 4353927053985891008550))) (node (node (lf 29139004465157) (lf 1035951068658057312) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607917) (lf 9150620994035402981440) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972619) (lf 1103512764549021776) (lf 14966972619) (lf 14966972619)) (node (lf 62129386946608) (lf 765702102512386084) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 88521223397517) (lf 9150503880653881835548) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454634) (lf 9150566961834990714964) (lf 104466155454634) (lf 104466155454634)) (node (lf 1098995421161226388) (lf 101164197412872) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018097) (lf 909834889216999492) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 7379562419573154644020) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 134699570364428) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 828753600833699860) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695879) (lf 900825487650652224) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 8486457139288823463994) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175202411205714526218) (lf 1103478677137915946) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738633) (lf 6272613645666841002010) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1237015) (lf 1117019159478976523) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 8855392028460266979400) (lf 1466531) (lf 1466531)) (node (lf 101553310987325458780586000) (lf 6272568599774962565128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 64877763379250) (lf 1071946878650351652) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 4228128799) (lf 9150593952646429409308) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117051) (lf 9372062998708729348180) (lf 140200686117051) (lf 140200686117051)) (node (lf 5973385289) (lf 5682263784414951669772) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 999913478834339920) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (node (lf 1324114368157466630) (lf 8265060178308352278580) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8412670172895966150788) (lf 1103512760522489876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214430625952) (lf 7674728321559367811092) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9731940489) (lf 954873081225707592) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 9150666026733141884986) (lf 7449468967) (lf 7449468967)) (node (lf 43985633099844) (lf 134702926594110) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856897103) (lf 7231871362397781671968) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 48380659269640) (lf 7379508363183486566428) (lf 48380659269640) (lf 48380659269640)) (node (lf 12819308723) (lf 9150611991234194735176) (lf 12819308723) (lf 12819308723)) (node (lf 132506252353737) (lf 828750301493461000) (lf 132506252353737) (lf 132506252353737)) (node (lf 66528373178456) (lf 792726998811541546) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14966579351) (lf 8486313016404165951532) (lf 14966579351) (lf 14966579351)) (node (lf 4362584112) (lf 8486529217773582450784) (lf 4362584112) (lf 4362584112)) (node (lf 122610245066955) (lf 6051207673089068548108) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 999906875724726340) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548869) (lf 3309863) (lf 130849266532440) (lf 548869)) (node (lf 1008911880453079196) (lf 8486457131592242069548) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033730115) (lf 1103463281693196296) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 828759097855049740) (lf 1826911) (lf 1826911))) (node (node (lf 86321394720901) (lf 981870486713761803) (lf 86321394720901) (lf 86321394720901)) (node (lf 101166882275492) (lf 8855446060660679245876) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933703852103) (lf 1103492970118201376) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 720658410730946582) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 8855419045659984740416) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449747535) (lf 1103512763743715396) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 891800694129475616) (lf 17114718383) (lf 17114718383))) (node (node (lf 981886983818403986) (lf 9150449837458353291292) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622837) (lf 8486529206778466173004) (lf 16711622837) (lf 16711622837)) (node (lf 14698569875) (lf 7674611221371986198536) (lf 14698569875) (lf 14698569875)) (node (lf 141304358887615) (lf 7674701315354766327856) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 9150611975841031946284) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 134699302060040) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202833862863) (lf 1071933684510818316) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 647185) (lf 954862086109429812) (lf 647185) (lf 647185)) (node (lf 12550758563) (lf 9150449853951027707962) (lf 12550758563) (lf 12550758563)) (node (lf 114912455614661) (lf 134701181108260) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857387704486) (lf 7231916392896497319958) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 117108525670547) (lf 1117015860944044043) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686353) (lf 7822338331533634011208) (lf 16174686353) (lf 16174686353)) (node (lf 16040845519) (lf 134706147213416) (lf 16040845519) (lf 16040845519)) (node (lf 141303419117745) (lf 7674638258362913259556) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88521223348365) (lf 8486457122796149047324) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 8855446078252865290324) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967005335) (lf 7674728314962298044424) (lf 14967005335) (lf 14967005335)) (node (lf 17248952513) (lf 1071964475802632260) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 9150449850652492824628) (lf 11611185285) (lf 11611185285)) (node (lf 112713432342661) (lf 1103472078591655956) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332220182560) (lf 828759098391920660) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 927837191354318982) (lf 981890277923356683) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96768634470564) (lf 8486484160886587736122) (lf 96768634470564) (lf 96768634470564)) (node (lf 120410282221763) (lf 134701583761450) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196226605860028488) (lf 828753601236353050) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1302679) (lf 1117024657037197319) (lf 1302679) (lf 1302679)) (node (lf 1482805) (lf 8412697192288196706376) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 7305586267904576503816) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 9150611967044938924060) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117039) (lf 9150593986731289870426) (lf 140200686117039) (lf 140200686117039)) (node (lf 8120967257) (lf 6272559594774731063308) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 130854232637528) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3260783) (lf 1122313) (lf 1122313)) (node (lf 1433767) (lf 9150503893848021368884) (lf 1433767) (lf 1433767)) (node (lf 98531217785703672605851654) (lf 1103475377260806166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806307) (lf 891794097059708948) (lf 6778806307) (lf 6778806307))) (node (node (lf 10805715081) (lf 1026930672914726923) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 7822320312737077985344) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 134704134553680) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143398363182) (lf 7453250305681208459296) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 50031738707987) (lf 8486313007608072929308) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819308695) (lf 9371981927318366765128) (lf 12819308695) (lf 12819308695)) (node (lf 8855446076609906966728) (lf 7453205256490795139080) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17181909236) (lf 7231979454286396899370) (lf 17181909236) (lf 17181909236))) (node (node (lf 4362346525) (lf 9150422824656682041388) (lf 4362346525) (lf 4362346525)) (node (lf 106115691389105) (lf 8855473106447699329120) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253867210) (lf 6051225687487578062860) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 7674755370644922777670) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 8265123224305089069100) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1103472077786349576) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701855) (lf 792710507210866700) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 112710479126669) (lf 1080949679992307723) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882259080) (lf 8855464075059188760628) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964745) (lf 134700912672800) (lf 48933166964745) (lf 48933166964745)) (node (lf 134155788124324) (lf 7010501420816051503126) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1220629) (lf 1008926169741606923) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 8486511185782886891584) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 1103503967784779846) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 8781587015776552484896) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 8043681221830785957916) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 8855473095452583051340) (lf 34638576050203) (lf 34638576050203)) (node (lf 48384216547396) (lf 7231916385199915925512) (lf 48384216547396) (lf 48384216547396)) (node (lf 140754603065534) (lf 909823887658270768) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 9372062976718496792620) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1103472078054785036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070879) (lf 675621314945531924) (lf 14967070879) (lf 14967070879))) (node (node (lf 647215) (lf 1116991672695062580) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 8265042167208377647162) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362699792580) (lf 1103486373450989606) (lf 114362699792580) (lf 114362699792580)) (node (lf 62129454243941) (lf 855766398478565398) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136348821) (lf 1080989263955099748) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 8486421118188385828936) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 5534689829625983565832) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731607728) (lf 101166076330020) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 720662262378037388) (lf 8265123215508996046876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956091) (lf 8855464092651374805076) (lf 69823350956091) (lf 69823350956091)) (node (lf 14899888278) (lf 891787498916200456) (lf 14899888278) (lf 14899888278)) (node (lf 3195139) (lf 108864000032838) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 8043681235024925491252) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 134702523645972) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490593) (lf 909828289731313684) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 3288473613) (lf 1035933476472012864) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 8486511182484352008250) (lf 1433647) (lf 1433647)) (node (lf 14698537163) (lf 1103489672657010736) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 101165405372442) (lf 15235375275) (lf 15235375275))) (node (node (lf 2214780937) (lf 1144050653250650123) (lf 2214780937) (lf 2214780937)) (node (lf 29140413874196) (lf 9371927884122838220872) (lf 29140413874196) (lf 29140413874196)) (node (lf 132505178595529) (lf 675614717875765256) (lf 132505178595529) (lf 132505178595529)) (node (lf 2040053) (lf 101166210547750) (lf 2040053) (lf 2040053))) (node (node (lf 10805829787) (lf 9371981903129110954012) (lf 10805829787) (lf 10805829787)) (node (lf 17114325179) (lf 9150612001129799385178) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 7231790286609372577804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 882809987549134910) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13490069641) (lf 3252619) (lf 13490069641) (lf 13490069641)) (node (lf 15503581351) (lf 8412670159695316156468) (lf 15503581351) (lf 15503581351)) (node (lf 13490512067) (lf 1103496267982045206) (lf 13490512067) (lf 13490512067)) (node (lf 15369789603) (lf 936830092259754004) (lf 15369789603) (lf 15369789603))) (node (node (lf 14027071633) (lf 1117002667811340360) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 8486403099391829803072) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 134706147819630) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 7674638256163890004000) (lf 17114734831) (lf 17114734831))) (node (node (lf 85232590957989897410068490) (lf 7084387479601361141788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12013854871) (lf 8265096220299510841420) (lf 12013854871) (lf 12013854871)) (node (lf 8855446076609906933904) (lf 8781370829800298774536) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140754200461496) (lf 891806190613872682) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6510092321) (lf 7822320301741961707564) (lf 6510092321) (lf 6510092321)) (node (lf 141300197744801) (lf 9372063005305799114848) (lf 141300197744801) (lf 141300197744801)) (node (lf 999919527894007962) (lf 828750301761896460) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 936857581124190278) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 9150566939844758159404) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 134702523547656) (lf 15235342531) (lf 15235342531)) (node (lf 12913288357932668928030) (lf 936849886958714892) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 112711552835717) (lf 1035922479140667403) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 9150620987438333214772) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120437257) (lf 1103478676735262756) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273252903) (lf 828753600967917590) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3557007381) (lf 1117012562409111563) (lf 3557007381) (lf 3557007381)) (node (lf 12953460909) (lf 8855464081656258527296) (lf 12953460909) (lf 12953460909)) (node (lf 14027448519) (lf 134703731245130) (lf 14027448519) (lf 14027448519)) (node (lf 62129454063665) (lf 828753601907441700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 17594132414476) (lf 8855337961075482624028) (lf 17594132414476) (lf 17594132414476)) (node (lf 32438948806682) (lf 9372062994310682837068) (lf 32438948806682) (lf 32438948806682)) (node (lf 117112149942421) (lf 891813890416492552) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067257) (lf 909831590682116158) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 8264979113515059462196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342723) (lf 134702523580428) (lf 112713432342723) (lf 112713432342723)) (node (lf 1843297) (lf 720657311219318804) (lf 1843297) (lf 1843297))) (node (node (lf 1433745) (lf 954865381221548043) (lf 1433745) (lf 1433745)) (node (lf 26391299309580) (lf 9150485882748046737466) (lf 26391299309580) (lf 26391299309580)) (node (lf 114362699792520) (lf 1103496269055787046) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129454243913) (lf 909809594007109654) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 954862087519248530) (lf 1080990363466727526) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550840499) (lf 8043735289215570313288) (lf 12550840499) (lf 12550840499)) (node (lf 53331750395921) (lf 666607517547266056) (lf 53331750395921) (lf 53331750395921)) (node (lf 974899) (lf 7453367401470543560740) (lf 974899) (lf 974899))) (node (node (lf 990879889489035404) (lf 9371927859933582409756) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11732696719070832476190) (lf 9150621005030519259220) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332287332425) (lf 936823496263729160) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 999910180299456586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 3211615) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 8855337974269622157364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 1103492969312894996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714698912) (lf 101165002719252) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5435957257) (lf 1116998269764829248) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 9150611983537613340730) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 134701986283568) (lf 44535388921925) (lf 44535388921925)) (node (lf 15168258218) (lf 7231862355198526914592) (lf 15168258218) (lf 15168258218))) (node (node (lf 5972959253) (lf 8412490002516081475612) (lf 5972959253) (lf 5972959253)) (node (lf 1098979476296319140) (lf 9150593976835685220424) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 114912724066449) (lf 6051252706886319079432) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 1071947978161979430) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579287) (lf 7379508371979579588652) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 9371981937213971415130) (lf 17114325151) (lf 17114325151)) (node (lf 50033282596890) (lf 666609716570521612) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260687) (lf 891820485338775620) (lf 3260687) (lf 3260687)))) (node (node (node (lf 352267) (lf 774704900767711243) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 9371900851529957670964) (lf 12416589991) (lf 12416589991)) (node (lf 15503777987) (lf 1103512760656707606) (lf 15503777987) (lf 15503777987)) (node (lf 1859779) (lf 1071938082557329428) (lf 1859779) (lf 1859779))) (node (node (lf 1812111379) (lf 1035940071326973963) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8486421113790339317824) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 134702925807678) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192058063) (lf 855785095008075808) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 102814874558611) (lf 8412553052910864777244) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167016493206) (lf 9150539935839179931724) (lf 101167016493206) (lf 101167016493206)) (node (lf 1745107) (lf 7453223270889304653832) (lf 1745107) (lf 1745107)) (node (lf 17181868252) (lf 1071950177185234986) (lf 17181868252) (lf 17181868252))) (node (node (lf 123705863954589) (lf 8486403088396713525292) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 9150666049822886068324) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853149) (lf 738667310608580620) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 999907975907491910) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 114356189331536) (lf 90117)) (node (lf 123708011454609) (lf 8043735273822407524396) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027619828400288) (lf 9372063008604333998182) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832803997) (lf 7010528436916257636364) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000833945388945089052676) (lf 918820090991050763) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 9371927873127721943092) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964805) (lf 134702523744288) (lf 48933166964805) (lf 48933166964805)) (node (lf 57181383442468) (lf 828750302432985110) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 14161191059) (lf 1035944469373550603) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 9150539929242110165056) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465227) (lf 134703328460868) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 882793494874718240) (lf 16040911055) (lf 16040911055))) (node (node (lf 837756402579759250) (lf 8265006121918684200988) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1581241) (lf 8412724216084984234060) (lf 1581241) (lf 1581241)) (node (lf 1728707) (lf 6494019600652427411464) (lf 1728707) (lf 1728707)) (node (lf 69826907979838) (lf 101166881767472) (lf 69826907979838) (lf 69826907979838)))) (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 9371954890327439704108) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 1103496267042521096) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321423) (lf 855760900920426508) (lf 15101321423) (lf 15101321423))) (node (node (lf 918828892453732493) (lf 837768490630152203) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550774955) (lf 7379562422871689527354) (lf 12550774955) (lf 12550774955)) (node (lf 48933703852041) (lf 1103492970386636836) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 7453250300183650320406) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801187861) (lf 1035951066443415563) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 9371981922920320254016) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714443) (lf 16442523736) (lf 16040714443) (lf 16040714443)) (node (lf 141303419363537) (lf 765702103586127908) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 121506840682651) (lf 8043735265026314502172) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466155454618) (lf 9371927890719907987540) (lf 104466155454618) (lf 104466155454618)) (node (lf 9003002017000365523092) (lf 855758701897170952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 936856486981271620) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 7822284277342989189172) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 134699570495500) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332622901328) (lf 6494019607249497178132) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1433759) (lf 918839882200645643) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 9150539925943575281722) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175256455500754599946) (lf 134702523826218) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642313) (lf 6493974574551758274586) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1252017190627065862) (lf 1144040757645852679) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1466515) (lf 9150539933640156676168) (lf 1466515) (lf 1466515)) (node (lf 101553901283135817486237712) (lf 6493929528659879837704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 828755801064947750) (lf 2007267) (lf 2007267))) (node (node (lf 6375612447) (lf 9371954881531346681884) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 8412724223781565628506) (lf 12953575599) (lf 12953575599)) (node (lf 8120901717) (lf 5903624713299868942348) (lf 8120901717) (lf 8120901717)) (node (lf 3293449) (lf 114361558171728) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3228009) (lf 1237127) (lf 1237127)) (node (lf 1324114368627269638) (lf 8412634130898297126964) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8412670172896167501956) (lf 1103469879702585366) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 882786896731209748) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 981894678989979720) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 9372026955618059157562) (lf 7449600047) (lf 7449600047)) (node (lf 43985633099788) (lf 134703329247300) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129856897071) (lf 7453232291282698944544) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269787) (lf 7527082315773431414812) (lf 1269787) (lf 1269787)) (node (lf 12416606375) (lf 9371972920119112007752) (lf 12416606375) (lf 12416606375)) (node (lf 123709085524113) (lf 7010483398720960593928) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121139304) (lf 792726999885283370) (lf 8121139304) (lf 8121139304))) (node (node (lf 14966841503) (lf 9150395803058917769260) (lf 14966841503) (lf 14966841503)) (node (lf 4362584096) (lf 8855464099248444571744) (lf 4362584096) (lf 4362584096)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 107759119564868) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 8855392013067104190508) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 1103464381204840456) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034767) (lf 7010555458514021908492) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 95117487743109) (lf 1008892084880637963) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768164659336) (lf 9150593965840568942644) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874311) (lf 1103496268653133856) (lf 57729796874311) (lf 57729796874311)) (node (lf 134155788370116) (lf 8781370837496880168982) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 12013756563) (lf 1117009263874179083) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333661712) (lf 9150566950839874437184) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5302214727) (lf 1103492972668338246) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 909815091565248544) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 981886983952621714) (lf 9371810766343270563868) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711688377) (lf 8855464088253328293964) (lf 16711688377) (lf 16711688377)) (node (lf 1744981) (lf 765686709349597192) (lf 1744981) (lf 1744981)) (node (lf 141304358756543) (lf 7674728336952530599984) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 9150620983040286703660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1103512759717183496) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862815) (lf 5903633724897170210836) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 385035) (lf 1008905281637974068) (lf 385035) (lf 385035)) (node (lf 837765199746654370) (lf 7527172404258653405242) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 110514274869385) (lf 1103512761596231716) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008761233574) (lf 7453277321781414592534) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 117110136283283) (lf 1144037459110920203) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 8043699260418551283784) (lf 132504104607889) (lf 132504104607889)) (node (lf 8781650092566125297862) (lf 5460866824533992112136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541456) (lf 792723700276658212) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 121506840682645) (lf 8855392004271011168284) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 14161600663) (lf 882780299661443080) (lf 14161600663) (lf 14161600663)) (node (lf 17248821441) (lf 936857586492899398) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 9371810779537410097204) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 1103473178103300116) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212113) (lf 792714904183635988) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187857) (lf 1008911876090232843) (lf 1187857) (lf 1187857)) (node (lf 96768634470540) (lf 8855419042361449857082) (lf 96768634470540) (lf 96768634470540)) (node (lf 13758980291) (lf 1103512761998884906) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 7453250302382673575962) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214780949) (lf 1117024658043895920) (lf 2214780949) (lf 2214780949)) (node (lf 29140480991253) (lf 8486484168583169130568) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573325) (lf 7453160220494521352200) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763))) (node (node (lf 4228112407) (lf 9371972895929856196636) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 9371954915616207143002) (lf 140200686117023) (lf 140200686117023)) (node (lf 8120901705) (lf 6493920523659648335884) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 122058139566174) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899086345) (lf 3285391) (lf 4899086345) (lf 4899086345)) (node (lf 15503581351) (lf 9371864822732938641460) (lf 15503581351) (lf 15503581351)) (node (lf 12027736542807803314182) (lf 1103478675795738646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504023779) (lf 7674755343157132083220) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879456905) (lf 1035937874518523976) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 8043681241621995257920) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301387) (lf 16443179096) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503584177088541343790) (lf 765699903489130528) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 85231410240267290920763402) (lf 8855247889082935050268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416508055) (lf 9150666034429723279432) (lf 12416508055) (lf 12416508055)) (node (lf 8265082710607389065360) (lf 7674566185375712411656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140754200461496) (lf 7674701312056231444522) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6509830173) (lf 8043645201829859950636) (lf 6509830173) (lf 6509830173)) (node (lf 106115691389089) (lf 9150621011627589025888) (lf 106115691389089) (lf 106115691389089)) (node (lf 999920078253867162) (lf 6272586616372495335436) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162395) (lf 909835982286176326) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 8412697176895033917484) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 1103473177297993736) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451407) (lf 855785093665898508) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 112711552868493) (lf 1116978477548142603) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 9150611980239078457396) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1103512761327796256) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 7453223278585886048278) (lf 1892455) (lf 1892455))) (node (node (lf 3556941843) (lf 1035947770123173978) (lf 3556941843) (lf 3556941843)) (node (lf 12953460911) (lf 9150593972437638709312) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 134703462809670) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913489) (lf 87967910264864) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944730714125) (lf 8265042150715703230492) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820293674) (lf 9150621000632472748108) (lf 34088820293674) (lf 34088820293674)) (node (lf 48384216547348) (lf 7453277314084833198088) (lf 48384216547348) (lf 48384216547348)) (node (lf 140754602934462) (lf 8191291214212866113584) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 7084387492795500675124) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1103473177566429196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587343) (lf 828747003763834900) (lf 17114587343) (lf 17114587343))) (node (node (lf 81605370723245044590002182) (lf 1116991671687872523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8412616119798322495546) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 1103489671985922086) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755045) (lf 882787996242837526) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283269) (lf 1117018060974129252) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187619) (lf 8855355999663247949896) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395977) (lf 5903624711100845686792) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753663295664) (lf 999900283352629284) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 990879889489084564) (lf 8486484144393913319452) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 69823350956079) (lf 9150611997831264501844) (lf 69823350956079) (lf 69823350956079)) (node (lf 14094483606) (lf 891787499989942280) (lf 14094483606) (lf 14094483606)) (node (lf 3227907) (lf 1071965575314260038) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 8265042163909842763828) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1103486372243030036) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 936849887495585812) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5435957261) (lf 1035933474257109003) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 9150593969139103825978) (lf 3288719403) (lf 3288719403)) (node (lf 14698504387) (lf 1103490772168654896) (lf 14698504387) (lf 14698504387)) (node (lf 15973761226) (lf 882790196339834906) (lf 15973761226) (lf 15973761226))) (node (node (lf 5972959255) (lf 6641602571436743295004) (lf 5972959255) (lf 5972959255)) (node (lf 3557064724) (lf 8412724213885960978504) (lf 3557064724) (lf 3557064724)) (node (lf 132506252353743) (lf 5903651732698609958920) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007269) (lf 999900283486847014) (lf 2007269) (lf 2007269))) (node (node (lf 10805829783) (lf 9150666010240467468316) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866543) (lf 9371972930014716657754) (lf 140200551866543) (lf 140200551866543)) (node (lf 51683154083914) (lf 7305577262904345001996) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162383) (lf 909831584239665214) (lf 3162383) (lf 3162383)))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879637157) (lf 8486457135990288580660) (lf 11879637157) (lf 11879637157)) (node (lf 127007083520195) (lf 134700241453078) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892579) (lf 936830093333495828) (lf 1892579) (lf 1892579))) (node (node (lf 14027202705) (lf 1117002666804314123) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 8855337980866691924032) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301325) (lf 1103489673596534846) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194319) (lf 792721501253402656) (lf 16175194319) (lf 16175194319))) (node (node (lf 87421711769747) (lf 7379535384781250838556) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819161239) (lf 8412670172889455689804) (lf 12819161239) (lf 12819161239)) (node (lf 8855446076609772716176) (lf 6272631650169745866760) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2105589) (lf 909820589123387434) (lf 2105589) (lf 2105589))) (node (node (lf 53330676293649) (lf 8043681230626878980140) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288670369) (lf 8855473108646722584676) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305051) (lf 720652912099065868) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 999907975236354118) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3260721) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 9371927868729675431980) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1103486371437723656) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357382577569822) (lf 101164465717260) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 112711552966797) (lf 1116987273641295879) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 9371981916323250487348) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 134702523777060) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 747680007421476886) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5704491029) (lf 1144034161180262490) (lf 5704491029) (lf 5704491029)) (node (lf 11879686289) (lf 9150611986836148224064) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 1103512764146368586) (lf 14966989007) (lf 14966989007)) (node (lf 62129789796432) (lf 6494019616045590200356) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 15944663597068) (lf 9150485866255372320796) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911276715) (lf 8412697198885266473044) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510330671253) (lf 936849886690279432) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249067249) (lf 936853188446388286) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 8412553066105004310580) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853827) (lf 1103490769752735756) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018385) (lf 6272631656766815633428) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695889) (lf 1035930175722176523) (lf 1695889) (lf 1695889)) (node (lf 24741830492172) (lf 9150503897146556252218) (lf 24741830492172) (lf 24741830492172)) (node (lf 114362699776136) (lf 134701315194918) (lf 114362699776136) (lf 114362699776136)) (node (lf 66527500755017) (lf 936831191771381782) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 954862087049461892) (lf 1080990361923141643) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 8265096218100487585864) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 666607518621007880) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 891802892078989348) (lf 811091) (lf 811091))) (node (node (lf 1302559) (lf 8412724189696705167388) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 9371981933915436531796) (lf 12953575611) (lf 12953575611)) (node (lf 66526963769429) (lf 999873890375893000) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326211) (lf 111063023288394) (lf 3326211) (lf 3326211)))) (node (node (node (lf 188423) (lf 3244383) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 9150485879449511854132) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1103496267847827476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564941984) (lf 1071957876316946452) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3288604689) (lf 1116998268757737483) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8855473085556978401338) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 1103503966308384816) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857051963562) (lf 7453223284083444187168) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5972860937) (lf 8486276978811053899804) (lf 5972860937) (lf 5972860937)) (node (lf 1098979476296319124) (lf 9371954905720602493000) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132506252353741) (lf 6125039683181291503624) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 828759099868315690) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095707) (lf 7822230229749414133804) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 9150666044325327929434) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610379350219) (lf 8191020978444014092300) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 909834883848290372) (lf 3293455) (lf 3293455)))) (node (node (node (lf 614411) (lf 810733703893778460) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 8412697181293080428596) (lf 11879637129) (lf 11879637129)) (node (lf 15503843527) (lf 134700510019610) (lf 15503843527) (lf 15503843527)) (node (lf 1859747) (lf 6051252714582900473878) (lf 1859747) (lf 1859747))) (node (node (lf 1812127763) (lf 1117004865827602443) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 9150503900445091135552) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989769868) (lf 1103503967247908926) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192058031) (lf 101165807894560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407060603027) (lf 9150422815860589019164) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954029718) (lf 9371900864724097204300) (lf 104465954029718) (lf 104465954029718)) (node (lf 14698586323) (lf 7674584199774221926408) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 855785096081817648) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454623) (lf 9150485875051465343020) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194036617376) (lf 9372026978707803340900) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305045) (lf 738667311682322444) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 936859779073704010) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 1071971067906162768) (lf 155653)) (node (lf 864779649745649808) (lf 8265096202707324796972) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1597507) (lf 9372063014101892137072) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 765688908372852748) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017446539126980612) (lf 954848891969896476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 8412724202890844700724) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 1103486373048336416) (lf 57729259987013) (lf 57729259987013)) (node (lf 55531914428452) (lf 7010483406417541988374) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 10403111059) (lf 1080980467862077524) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8412697187890150195264) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465223) (lf 1103503967650562116) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 7674737335355692335136) (lf 16040911023) (lf 16040911023))) (node (node (lf 981871590655615122) (lf 8412580074508629049372) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2039993) (lf 8486511192379956658252) (lf 2039993) (lf 2039993)) (node (lf 1728659) (lf 7010528434717234380808) (lf 1728659) (lf 1728659)) (node (lf 69826371108926) (lf 1071957878195994672) (lf 69826371108926) (lf 69826371108926)))) (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 8486529189186280128556) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 134699301928968) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114603743) (lf 891789697939456012) (lf 17114603743) (lf 17114603743))) (node (node (lf 918828892453707908) (lf 864790088797028363) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816082649251) (lf 8043645209526441345082) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729796874249) (lf 1103496268921569316) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143297191) (lf 7674611229068567592982) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801122309) (lf 1080987063388209163) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 9150666030031676768320) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 134706147213400) (lf 14966972615) (lf 14966972615)) (node (lf 141303419363505) (lf 828759099465662500) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86322065875085) (lf 8265096193911231774748) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 8412724220483030745172) (lf 104466155389082) (lf 104466155389082)) (node (lf 1098999269653250196) (lf 7305793433487435923464) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249018049) (lf 999906881764573252) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 8043645206227906461748) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747322053) (lf 1103464382010146836) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332622901280) (lf 828755799856988180) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1695903) (lf 954868683179196480) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 9371900854828492554298) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 1103489672254357546) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040712) (lf 828750302701420570) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671546515) (lf 1144040758250029158) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 9371900862525073948744) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 828744803935240200) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 828759099599880230) (lf 2007251) (lf 2007251))) (node (node (lf 2080595991) (lf 8486529180390187106332) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 8486511200076538052698) (lf 12953575583) (lf 12953575583)) (node (lf 66526963769417) (lf 6051198665889813790732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 122058139484248) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3309929) (lf 1368199) (lf 1368199)) (node (lf 1368227) (lf 8486421107193269551156) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1103472078725873686) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 882786897804951572) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879456909) (lf 1008916274136809479) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 9372062984415078187066) (lf 11879702699) (lf 11879702699)) (node (lf 42336164282380) (lf 134703463465030) (lf 42336164282380) (lf 42336164282380)) (node (lf 69826572574767) (lf 747685504979615776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50031738724379) (lf 8043591149838238384156) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416606359) (lf 8855473093253559795784) (lf 12416606359) (lf 12416606359)) (node (lf 132505178546321) (lf 7231844327605877866504) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121139288) (lf 101166478983210) (lf 8121139288) (lf 8121139288))) (node (node (lf 8191210140627843104918) (lf 8043618180232095678508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738289045536) (lf 9150612004428334268512) (lf 35738289045536) (lf 35738289045536)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 1071964470836396100) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3162411) (lf 286731) (lf 286731)) (node (lf 1008911880453079184) (lf 9150539918246993887276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 1103466580228128776) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701915) (lf 7674638245168773726220) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 112709673787525) (lf 1035913685262712860) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166211170440) (lf 9371954894725486215220) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 134700912541728) (lf 44535120453641) (lf 44535120453641)) (node (lf 134155788370084) (lf 6272631657866327261206) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 14161240211) (lf 1144030862041055243) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 9371927879724791709760) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 1103496271203270726) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452463) (lf 936836689329520672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 7527172387765978988572) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 46734814781461) (lf 765686710423339016) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773386943) (lf 891809489148756016) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 9371981911925203976236) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1103463281961631756) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 828744804740546580) (lf 14967070927) (lf 14967070927))) (node (node (lf 385055) (lf 1035926877187244043) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 7822320309438543102010) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1103478676869480486) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857387475110) (lf 792716003695263766) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 99516339626117) (lf 1035953267681312868) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 8265060189303468556360) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712209) (lf 6051162634893771505672) (lf 1712209) (lf 1712209)) (node (lf 140753663541424) (lf 792723701350400036) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 121506840682637) (lf 9150539909450900865052) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244527) (lf 9371954912317672259668) (lf 35738356244527) (lf 35738356244527)) (node (lf 14966907031) (lf 882780300735184904) (lf 14966907031) (lf 14966907031)) (node (lf 9482770504547611443392) (lf 108863999901766) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 11074117765) (lf 3260753) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 7527172400960118521908) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853765) (lf 1103475377126588436) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490641) (lf 855785094202769428) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1140957193) (lf 1026926277217255488) (lf 1140957193) (lf 1140957193)) (node (lf 95119165653132) (lf 9150566947541339553850) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698520779) (lf 134702523875376) (lf 14698520779) (lf 14698520779)) (node (lf 16040878251) (lf 765696604954247194) (lf 16040878251) (lf 16040878251))) (node (node (lf 1543675913) (lf 1117024657037197323) (lf 1543675913) (lf 1543675913)) (node (lf 3557179428) (lf 8855419050058031251528) (lf 3557179428) (lf 3557179428)) (node (lf 132505178595533) (lf 7674521149379438624776) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 6375596055) (lf 8855473069064303984668) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 8486529214475047567450) (lf 12819325103) (lf 12819325103)) (node (lf 12691900407449987481672) (lf 828743704692031500) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260685) (lf 1071978769453793374) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1892519) (lf 8043735278220454035508) (lf 1892519) (lf 1892519)) (node (lf 12027736546106405347334) (lf 1103486372377247766) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876195) (lf 909808494495481876) (lf 1876195) (lf 1876195))) (node (node (lf 14026940553) (lf 1080973870792310856) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 8265042170506912530496) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082829) (lf 134705074077790) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332299202606) (lf 7231916398394055458848) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85232590831888008332066826) (lf 9150395794262824747036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819259559) (lf 9372026963314640552008) (lf 12819259559) (lf 12819259559)) (node (lf 8855378520966094717072) (lf 720650713075810312) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140754200461496) (lf 882798991359115306) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 53330676293661) (lf 8412580083304722071596) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 9371981940512506298464) (lf 106115691323553) (lf 106115691323553)) (node (lf 999920078253801626) (lf 828747003226963980) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195163) (lf 8191264204709729747014) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8486484153190006341676) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 1103475376321282056) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393756454942) (lf 882806691430170636) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 95118293049477) (lf 1144000075715018763) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 9371972909123995729972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 1103473179177041956) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 7674584207470803320854) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 29139004465171) (lf 1035947767908483083) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686383) (lf 9371954901322555981888) (lf 16174686383) (lf 16174686383)) (node (lf 7449862223) (lf 1103512763877933126) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 1071944679627096096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888187405) (lf 8412616103305648078876) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820293658) (lf 9371981929517390020684) (lf 34088820293658) (lf 34088820293658)) (node (lf 46734747664404) (lf 792708307113869320) (lf 46734747664404) (lf 46734747664404)) (node (lf 1153061708313116862) (lf 1071953475720118320) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404677) (lf 7379535397975390371892) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681115941660810297348) (lf 1103475376589717516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587295) (lf 828750302298767380) (lf 17114587295) (lf 17114587295))) (node (node (lf 1187975) (lf 1144013269854748683) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 8486403096093294919738) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 1103490771497566246) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273498697) (lf 891795195497594902) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 810733704834072708) (lf 1117018059967332363) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187603) (lf 9150503904843137646664) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418185) (lf 828743704423596040) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 101166076461092) (lf 974947) (lf 974947))) (node (node (lf 990879889489084556) (lf 8855419025868775440412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 69823350956063) (lf 9371972926716181774420) (lf 69823350956063) (lf 69823350956063)) (node (lf 14899789974) (lf 909801897425715208) (lf 14899789974) (lf 14899789974)) (node (lf 3252619) (lf 936859785516154954) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 8412616116499787612212) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 1103489670777962516) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345375905) (lf 101165002588180) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 2214731785) (lf 1080969472745799744) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 8486529196882861523002) (lf 3288719399) (lf 3288719399)) (node (lf 981897982156300482) (lf 1103492971191943216) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15973761194) (lf 936833391868379162) (lf 15973761194) (lf 15973761194))) (node (node (lf 5972877321) (lf 7822194192156302082076) (lf 5972877321) (lf 5972877321)) (node (lf 99517816152213) (lf 8486511190180933402696) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 6493947543058389352456) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 101166210678822) (lf 2007253) (lf 2007253))) (node (node (lf 12819112095) (lf 9372026939125384740892) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 8855473103149164445786) (lf 140200551866527) (lf 140200551866527)) (node (lf 51683154083866) (lf 7453151215494289850380) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211535) (lf 7674737355146901635140) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 8855392017465150701620) (lf 12416508069) (lf 12416508069)) (node (lf 13893181639) (lf 1103503964563554326) (lf 13893181639) (lf 13893181639)) (node (lf 15504007363) (lf 999880487445659668) (lf 15504007363) (lf 15504007363))) (node (node (lf 7674638256168252833928) (lf 1144024264971190283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 9150485886046581620800) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 1103490773108179006) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 792721502327144480) (lf 16175194287) (lf 16175194287))) (node (node (lf 102815008792731) (lf 8043618171436002656284) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954128038) (lf 8486457149184428113996) (lf 104465954128038) (lf 104465954128038)) (node (lf 1728595) (lf 6493992579054663139336) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 8191291210914331230250) (lf 2105565) (lf 2105565))) (node (node (lf 87046201075363972919820304) (lf 8265042159511796252716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197695665) (lf 9150621013826612281444) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832853205) (lf 828752500785184780) (lf 14832853205) (lf 14832853205)) (node (lf 3326235) (lf 108858631192646) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 8412724198492798189612) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1103489669972656136) (lf 15235375299) (lf 15235375299)) (node (lf 15101321435) (lf 999900281742016524) (lf 15101321435) (lf 15101321435))) (node (node (lf 774704907479523460) (lf 1116987274648551468) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745468587) (lf 9150666023434607001652) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 1103486373316771876) (lf 48933166948361) (lf 48933166948361)) (node (lf 4353927054535982596166) (lf 6494019608349008805910) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 3556941829) (lf 1144034160575987723) (lf 3556941829) (lf 3556941829)) (node (lf 16174686381) (lf 9371972915721065496640) (lf 16174686381) (lf 16174686381)) (node (lf 16040730831) (lf 134704133767248) (lf 16040730831) (lf 16040730831)) (node (lf 62129789796400) (lf 828755800930730020) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 17594132365324) (lf 7822338307344378200092) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911211163) (lf 8486484175180238897236) (lf 105015911211163) (lf 105015911211163)) (node (lf 1098999269653364932) (lf 101164197281800) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249067233) (lf 104465953390654) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 8486340042399976734772) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 1103492968776024076) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018337) (lf 6493992585651732906004) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1302663) (lf 1116994971229945914) (lf 1302663) (lf 1302663)) (node (lf 26391299260428) (lf 8265096210403906191418) (lf 26391299260428) (lf 26391299260428)) (node (lf 1663051) (lf 134701315325990) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 82470352125974) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7822230220957683957892) (lf 1117019159478976519) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 8412670170690432434248) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 5903633718300100444168) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 909817290588504100) (lf 811059) (lf 811059))) (node (node (lf 2214846491) (lf 8486511165991677591580) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 9150666041026793046100) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510288981) (lf 74773770731528) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 1071967774337515594) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 1324083581831888902) (lf 9371846808334429126708) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8412634141899923931268) (lf 134700107235348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005126304) (lf 855765298966937620) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5436088337) (lf 1144019867529101376) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 9150620990736868098106) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 134701986414640) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 738678305724858400) (lf 1957999) (lf 1957999))) (node (node (lf 5972959241) (lf 9150359765465805717532) (lf 5972959241) (lf 5972959241)) (node (lf 1098977826827436180) (lf 8486529204579442917448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085556881) (lf 6272613635771236352008) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800679) (lf 7231916403891613597738) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966579355) (lf 8043591158634331406380) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 9372026973210245202010) (lf 1581121) (lf 1581121)) (node (lf 122610379350171) (lf 666609717644263436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 936856480538820676) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155085) (lf 810733698323546123) (lf 1155085) (lf 1155085)) (node (lf 12416508041) (lf 8486484157588052852788) (lf 12416508041) (lf 12416508041)) (node (lf 8486430125394151096454) (lf 1103472079396962336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 6125039690877872898070) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 1008922871206674439) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 8265096213702441074752) (lf 62126769446959) (lf 62126769446959)) (node (lf 990904631520952460) (lf 134702925938750) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735759) (lf 101165808025632) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120409073885339) (lf 7379562406379015110684) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465551376534) (lf 8855419052257054507084) (lf 104465551376534) (lf 104465551376534)) (node (lf 14295916739) (lf 738665111585325064) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 936849889374634032) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 106113677893777) (lf 9371846803936382615596) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231119024) (lf 9372063007504822370404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305037) (lf 828753600296828940) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 8191291228506517274698) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3260711) (lf 122052770775128) (lf 286725)) (node (lf 1008894837821505680) (lf 8412670155297269645356) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 1103458883646619656) (lf 4765294659) (lf 4765294659)) (node (lf 8265136760400524181660) (lf 765688909446594572) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 81000834017453136398098442) (lf 954848888546885643) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 828759099600830600) (lf 8486511179185817124916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 1103489671583268896) (lf 40136939708425) (lf 40136939708425)) (node (lf 57181383196708) (lf 720658409657204758) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 12013723795) (lf 1117009263874179079) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 8486484164185122619456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376005711) (lf 134703328591940) (lf 6376005711) (lf 6376005711)) (node (lf 17114718415) (lf 891800693055733792) (lf 17114718415) (lf 17114718415))) (node (node (lf 981886983952629915) (lf 8486367050803601473564) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526453) (lf 9150593979034708475980) (lf 12953526453) (lf 12953526453)) (node (lf 14698569923) (lf 7453250292487068925960) (lf 14698569923) (lf 14698569923)) (node (lf 141304358887647) (lf 7231979457584931782704) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597587) (lf 3326271) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 8855464070661142249516) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 1103503963624030216) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 909804096448970764) (lf 15101321375) (lf 15101321375))) (node (node (lf 253969) (lf 900818890580885556) (lf 253969) (lf 253969)) (node (lf 12550791339) (lf 8486367067296275890234) (lf 12550791339) (lf 12550791339)) (node (lf 57730333745161) (lf 134701180977188) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857387704518) (lf 765694405930991638) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 99516339626131) (lf 1117015861950873696) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 9372062987713613070400) (lf 16174817457) (lf 16174817457)) (node (lf 16040714439) (lf 134705073422430) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 7010555471708161441828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 121506572230805) (lf 8412670146501176623132) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816283967642) (lf 8486511196778003169364) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967005383) (lf 7453367386077380771848) (lf 14967005383) (lf 14967005383)) (node (lf 17248952545) (lf 107764488405060) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 8486367063997741006900) (lf 12148121765) (lf 12148121765)) (node (lf 125907840344261) (lf 1103469879568367636) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332622835744) (lf 765693306419363860) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1695919) (lf 954868679756480523) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 8412697184591615311930) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214411) (lf 134701583630378) (lf 13893214411) (lf 13893214411)) (node (lf 13282196226605860044872) (lf 7231862351899992031258) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1237139) (lf 1144040757645852683) (lf 1237139) (lf 1237139)) (node (lf 12550824083) (lf 8265123239698251857992) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461164236816) (lf 7010438362724686807048) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 855785095410728998) (lf 2007219) (lf 2007219))) (node (node (lf 4228112411) (lf 8855464061865049227292) (lf 4228112411) (lf 4228112411)) (node (lf 17114341567) (lf 8855446081551400173658) (lf 17114341567) (lf 17114341567)) (node (lf 6510288969) (lf 6124985642184786214924) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 12348883032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3342697) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 8855355988668131672116) (lf 15503515811) (lf 15503515811)) (node (lf 12027628456416746422278) (lf 1103473178237517846) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6778806339) (lf 891794095985967124) (lf 6778806339) (lf 6778806339))) (node (node (lf 14026940557) (lf 1008916276754251848) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 7527172407557188288576) (lf 11879702695) (lf 11879702695)) (node (lf 43985633050636) (lf 134703731900490) (lf 43985633050636) (lf 43985633050636)) (node (lf 69826438291503) (lf 7231889376796291186720) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 50031738740763) (lf 8412526031313100505116) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819308711) (lf 9150620998433449492552) (lf 12819308711) (lf 12819308711)) (node (lf 132506252353681) (lf 7305631303900850290696) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121024600) (lf 101166479114282) (lf 8121024600) (lf 8121024600))) (node (node (lf 1318945) (lf 8486340038001930223660) (lf 1318945) (lf 1318945)) (node (lf 4362469408) (lf 9371972933313251541088) (lf 4362469408) (lf 4362469408)) (node (lf 120410684874907) (lf 675616915825278988) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 999906876395864132) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 548875) (lf 548875)) (node (lf 1008911880453062800) (lf 9371900847131911159852) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624713411) (lf 1103469878763061256) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701903) (lf 792710506137124876) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 95118293082253) (lf 1035913683047514123) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882275464) (lf 8486529193584326639668) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333745223) (lf 1103503965234642976) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099004218327990436) (lf 6493992586751244533782) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7748434236364146507923) (lf 1008926172358901850) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 8412724209487914467392) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731147) (lf 134703462678598) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762097385646) (lf 936836690403262496) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236565) (lf 7822320292945868685340) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576115739) (lf 9371972922318135263308) (lf 34638576115739) (lf 34638576115739)) (node (lf 48933972254741) (lf 7010555456314998652936) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754603065566) (lf 7674755358550294872112) (lf 140754603065566) (lf 140754603065566)))) (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 55528357404707) (lf 9150666019036560490540) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505150469) (lf 1103464381473275916) (lf 55530505150469) (lf 55530505150469)) (node (lf 17114587355) (lf 675621313871790100) (lf 17114587355) (lf 17114587355))) (node (node (lf 647199) (lf 1116991671687872519) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 8043681238323460374586) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 134702523793446) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071983720075411622) (lf 101165136805910) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117108525670533) (lf 1035953265466703883) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 8412634141893413404744) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 6493884492663606050824) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124760752) (lf 855785095276511268) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 121506572181645) (lf 9371900838335818137628) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244511) (lf 8486529211176512684116) (lf 35738356244511) (lf 35738356244511)) (node (lf 14899888326) (lf 7674737322161552801800) (lf 14899888326) (lf 14899888326)) (node (lf 3187075) (lf 999907981276201030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 7822320306140008218676) (lf 15369412773) (lf 15369412773)) (node (lf 125907571875973) (lf 1103478675661520916) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025113761) (lf 891813891221798932) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2214731789) (lf 1026926274868150283) (lf 2214731789) (lf 2214731789)) (node (lf 96768634421388) (lf 8412724206189379584058) (lf 96768634421388) (lf 96768634421388)) (node (lf 13893198019) (lf 1103486374122078256) (lf 13893198019) (lf 13893198019)) (node (lf 16040681643) (lf 7674638252865355120666) (lf 16040681643) (lf 16040681643))) (node (node (lf 5972877333) (lf 1144050653854679160) (lf 5972877333) (lf 5972877333)) (node (lf 3557179412) (lf 9150566955237920948296) (lf 3557179412) (lf 3557179412)) (node (lf 123709085573321) (lf 675614716802023432) (lf 123709085573321) (lf 123709085573321)) (node (lf 134155586912434) (lf 936849888703545382) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 6375858207) (lf 9150620974244193681436) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 8855464095949909688410) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 130854232637544) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13490004101) (lf 3342703) (lf 13490004101) (lf 13490004101)) (node (lf 15503515811) (lf 8265096207105371308084) (lf 15503515811) (lf 15503515811)) (node (lf 12027736546106338197510) (lf 1103489670912180246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 909808495569223700) (lf 15369789635) (lf 15369789635))) (node (node (lf 11879587985) (lf 1117002666804314119) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 8412616123096857378880) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 16443179112) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 7453277327278972731424) (lf 16175194343) (lf 16175194343))) (node (node (lf 85232590957988797898440714) (lf 9371756723147742019612) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819259543) (lf 9372062992111659581512) (lf 12819259543) (lf 12819259543)) (node (lf 8855446076609906966672) (lf 720650714149552136) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712106168) (lf 882798992432857130) (lf 16712106168) (lf 16712106168))) (node (node (lf 4362346513) (lf 9150449846254446313516) (lf 4362346513) (lf 4362346513)) (node (lf 141300197744817) (lf 9150666047623862812768) (lf 141300197744817) (lf 141300197744817)) (node (lf 990912328639266970) (lf 6125039685380314759180) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244315) (lf 936857580050448454) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 8855419034664868462636) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1103478674856214536) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424664121374) (lf 909828289194442764) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 112710479093893) (lf 1008900880973791243) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994466657705893576714) (lf 8855473082258443518004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874309) (lf 1103475378200330276) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 738672808166719510) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46731190509587) (lf 1117012562409111559) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607919) (lf 8486529200181396406336) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448523) (lf 134703731114058) (lf 14027448523) (lf 14027448523)) (node (lf 62129856716849) (lf 1071944679627227168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 17594132414484) (lf 8486403079600620503068) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820228122) (lf 9150666036628746534988) (lf 34088820228122) (lf 34088820228122)) (node (lf 48384216432660) (lf 882806691161735176) (lf 48384216432660) (lf 48384216432660)) (node (lf 140203706269886) (lf 882809992917844030) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 7822257255745224917044) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115943860034904068) (lf 1103478675124649996) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9371954918371161129118) (lf 720657310145576980) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1302673) (lf 900822189115768890) (lf 1302673) (lf 1302673)) (node (lf 26391299309604) (lf 8855337977568157040698) (lf 26391299309604) (lf 26391299309604)) (node (lf 110514207752328) (lf 1103492970520854566) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642343) (lf 891795196571336726) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 954848892909928580) (lf 1144039658134208523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482931) (lf 9371864833728054919240) (lf 1482931) (lf 1482931)) (node (lf 62128917192781) (lf 7305577260705321746440) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 1071957877390688292) (lf 974931) (lf 974931))) (node (node (lf 990878240020267148) (lf 9150566931048665137180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893935505438) (lf 8855473099850629562452) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122059885166742) (lf 936823495189987336) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260675) (lf 111063023157322) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7231862348606289805445) (lf 3162463) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 8486403092794760036404) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1103490770289606676) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942032) (lf 999900282278887444) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3288473609) (lf 1080969471201902603) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 8855464078357723643962) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 1103496269726875696) (lf 1679437) (lf 1679437)) (node (lf 15973564586) (lf 6272631663363885400096) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214764553) (lf 8043555121041219354652) (lf 2214764553) (lf 2214764553)) (node (lf 101716973625493) (lf 8855446071655795523656) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 7674539163777948139528) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007221) (lf 1071957877524906022) (lf 2007221) (lf 2007221))) (node (node (lf 14966595743) (lf 9372062967922403770396) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 9150621008329054142554) (lf 17114325167) (lf 17114325167)) (node (lf 51683154018330) (lf 7674512144379207122956) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244303) (lf 891820484265033796) (lf 3244303) (lf 3244303)))) (node (node (node (lf 221195) (lf 126452897726475) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 9150539922645040398388) (lf 11208532105) (lf 11208532105)) (node (lf 15503794375) (lf 134700241584150) (lf 15503794375) (lf 15503794375)) (node (lf 15504007331) (lf 81370840498196) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 1008918473160097803) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 8412634137495366893632) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769924) (lf 1103496270666399806) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735783) (lf 8781442900588476366880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120407194837147) (lf 8264979100320919928860) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954128022) (lf 8855392030659290234956) (lf 104465954128022) (lf 104465954128022)) (node (lf 6107603027) (lf 7231862342004387381256) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 93465468403754) (lf 2007261) (lf 2007261))) (node (node (lf 106113677910173) (lf 8412616112101741101100) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 9371981942711529554020) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832853197) (lf 7231862344203410636812) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 1071965570348023878) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 8486511174787770613804) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1103490769484300296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195727) (lf 101164465848332) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 918820095555379332) (lf 1116987273641295883) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102815948431523) (lf 9372026952319524274228) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 1103489671851704356) (lf 57729259970569) (lf 57729259970569)) (node (lf 4353927054535982596134) (lf 7010528442413815775254) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 5704687637) (lf 1026943867054456843) (lf 5704687637) (lf 5704687637)) (node (lf 106114751766673) (lf 8855473088855513284672) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 134704133898320) (lf 13893198023) (lf 13893198023)) (node (lf 62129789599792) (lf 7010528450110397169700) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 88521223397525) (lf 8412634117704157593628) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 8855419056655101018196) (lf 102816351084699) (lf 102816351084699)) (node (lf 1098999269653364884) (lf 999900281473581064) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249067201) (lf 104465953521726) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 9150422829054728552500) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 1103496267310956556) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 828752501322055700) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433735) (lf 1116994970222805003) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 8412670162993851039802) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 1103512761730449446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 1071939182068957206) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 954862087519248516) (lf 1117019160485757030) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1532083) (lf 8486457146985404858440) (lf 1532083) (lf 1532083)) (node (lf 62128917192721) (lf 6051207670890045292552) (lf 62128917192721) (lf 62128917192721)) (node (lf 679987) (lf 936838888352776228) (lf 679987) (lf 679987))) (node (node (lf 2214846487) (lf 8855446047466539712540) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 9372026969911710318676) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526426865737) (lf 5534689831825006821388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 114361558040656) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 7822338320538517733428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 134700107366420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564843680) (lf 7453367392674450538516) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5436219409) (lf 1144019866924613643) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 9371981919621785370682) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 1103512762401538096) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 828753601639006240) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48380659286036) (lf 9371720694350722990108) (lf 48380659286036) (lf 48380659286036)) (node (lf 1098979476296204436) (lf 8855464086054305038408) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 132505178579089) (lf 6493974564656153624584) (lf 132505178579089) (lf 132505178579089)) (node (lf 2039929) (lf 7674638261661448142890) (lf 2039929) (lf 2039929))) (node (node (lf 12819095703) (lf 8412526040109193527340) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 9372063002007264231514) (lf 35738356162593) (lf 35738356162593)) (node (lf 121510733373595) (lf 8781316788803793485836) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 936856481612562500) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42334217805837) (lf 837755296490422283) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589989) (lf 8855419039062914973748) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 1103473178908606496) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 6272613643467817746454) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403094675) (lf 1008922873824018516) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 8412670166292385923136) (lf 35737416605713) (lf 35737416605713)) (node (lf 990906280989720716) (lf 1103490773510832196) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203907735727) (lf 855771896036704288) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120409073901723) (lf 7822284264148849655836) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 9150566957436944203852) (lf 12953526453) (lf 12953526453)) (node (lf 14295916691) (lf 828753600028393480) (lf 14295916691) (lf 14295916691)) (node (lf 69826908110942) (lf 101166881636400) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 123705863938193) (lf 8043699245025388494892) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027620231119008) (lf 9150666050922397696102) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101304989) (lf 6494019602851450667020) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 999910174259609674) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p40981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd722cfc7550b3d11f6033847c80e70184039468b8ea61a2a348c7530d211a3e3a9868e8b4b1d542d245a18eaa16822cec7550b39168e3aa85a286b71d5c1ad435f8eae0d7a1acc75706b11dbe3a8876ea0c31d5c830517b8f3a1de28bcc2f721e520364068296a2ef19e401551758c0a06ca867c2d701b60f7c182480fa19e203a3dac077038e0e4407d805d05be085c14c87b5102145ce31b90b18b0217ba410c6f10f361e52402c77507f90ee616f81c7072242c41dc880510e22082422c82910891fae43987eaa2e301d406882b5007202028b7c27d06f945b60138460a2d707748ac516983a603228b3c02908c1459607e85b2a2c711dc2d950efa1de0a62816c0492059097e02e825ea2c3074c0eb85b0a2bf05240f247d983c20df2059c7d90165439602e90e4a2bb03cc8adc5190191456607991578a36032286fd0df0109455629380c8a2a70c4c0645151862a03228a7c5270b5d453607580c8a2971c5c2a151498ac21cca8a3c8330f7941be02c906ea28b039c051514381ce02723eac0b310821f528a0c2db216144fe41a884190ea210289ec2e501911f4e02c80b30fa621cc3de806d000e42ca191c323019144ee0778206a273013c04f513780ca0b9c06451358ab61cca87ac1c700ee43d2899c02f010920de06b850b106d41be184906f216144c6281805908161234234512f908e150a896c0e50e6544ae2af80c88fbb1f74059461b8efa186a894c77d0771449e05987d310e61ef40365125809e02721c7c38f0e81448e31f903c906f124c02c8836904702cc3ec886b10460ee2890c7d3016542ce859825ea23f1f0440c511d83c60df288dc3df0611446631f8544a22f21ac4115115a1961fba85ec015016642f43d8481390be204a1dbc1c700ee0eda417c871105d20f610d82ca904b20a441e43b7876e05ac412885f0fe5437e86f80b2a2271f5405950bf872202cc85f816aa07b02cc2a2903d0fa54446175872aa21f1f043e5429587220a52886c2e907b5442e03c8294a2130ec41f047d190a220a43e847cf9026217c3e751078aee170c2c947db8fb602ca882c331069d41b629385b6901b20348368304a2070cc41cc510187060ff287fc27906f943f61008400a1f703fc0c550f987060dda87bc27506f942a607190a8a1eb03ec3eb50f38a3a0322878c5290c6d20060708800a1df02cc85e880ea1db21cc40650eb83c60322874c87110091f0643887c08faf016c3eb47e386620d323ebc0b30fae1ed63da87e30285439e40790cf060d419602290648f9321d43e450aba1560c1a872c0b30fae1ed44028262a1c721d440750e18402100a86ac05d21a9437e3e988730f8d437607384f12193013c050480981a20ad41834801808602723dcc043008a06da3d7c80110121ebc3dc87bd1076432286dc7d7016520de05987d30fae1ebc3da87bd106e4326864806ca1b321c441b50d79012217c41d50d5842e097a869c081060a43463e490cf90ea205a866c5170191432e43887e2903b1ee440e50c9801211a2854c1a921511f7e43987de8fe321ac3f850c780ba42de85b80b2a17342e440050c585e60de2861c87310011fb643a87ec906721cc41950c1816642fe3f690bd90ea1f5285dc3ed07b542de85b87daa17321cc3de50b784ba42d63dc8808a167202405987b90fb542c610b825ca15f04140c550ad860a42ae059881510e61f4a854c04b0139429e3ae8780a14b1d643b150a38f361bdc3c850a18eaa1114300859c8edb1d543b64223844608943a7507f8c0a41fa84fc325080542760f58644a1371cfc2ea5099812213fa84bc165032d42563ac8782a1231d5c848509385f20f82848c33706b5423e3ae87828ed31d443d08768a11b4174015508b8aee1752844c1f107c5421e0f683e2a10b1e943a8838b0ed9420e078840286571d443b4431786560c5c06450818c0a02440ff81b4a0ff07f404881b4a0fb0bbc15541ef860607bc1f345738bee133427b45698ad202ec2b9476b8f321daa83dc019004e116a2d3c5ad0b4e043a83bc7750bf641da83cc7750bfa41de104820703aa0ff281fc5050e3240fa81cc415207141d607e8134972341d45c886b10d7a2e4a5c8cb970d662e4283acb8d17161adc5c45073a0e636dc2458db08ee31e8c3b85073a0ce36e42478daea0e30c1c837c80120db21cc40a506b8f3e1de2834c0bb018a081a833c4a1091236ca832c06101d201ca831c8390fcb21ac3f2506186720d6282fc0c10055417610e821f0e9d416e07481d304094166395873305d6415e29480c8a0ab17f427d50538e9216c281fc0090002122c233903f0a8541463d28770a09f1834323504d81d2412e0e9820690af21cc42b504981fa04da107c5fd09fd082610780b70411411e3a8876ca08b193c28d8570a08703bc19650418a8240fe419903d90e6211a81dc2eb0e1d40e628f84d4a06f19543298778a06b19343258778a057103c81550338a32019c254840d08f940c60eb864f0a3618da817c0610a3212b423e502d80c203b42578072a05713a4814c51709a9409e3028778a04b088415550238e8a40862fe8778a03f09b41bc501d812e1dd42ae81ff09fe014c0dc501b820604340d950198a9e158c0645017821a061280ac57d0afe00aa809c76520231ce41a6500f86021c82806c301056d402e29a853d170d) (ReplayFast.packedGroup 6 0x1e4197833f24c54a0e03b807b250315d42ec527f83ce14b4324527d8b0221dc3cd893b0f3a248c3ba807b00ea17a4266925111f149be0be925b8b0217aa92bc6dd0f1d0c8e188832290ef01dc03d88770aea495c2ec8914a4af160443b492f8dfe032243bd2571246189492d8657125e495c49186250f1e1bf437f879324b621dc2b380c903b617ac9378914a4f707fc0fc80c8a4eb22648d9c301057124be92b892324b649bc48a9223127649d447c9257124618843c786dd0d9624bc8d98940a4f3048c0cd492f925e1c6c93bc52d0cad24be03d80750d7a24bc345842109c949d692b89230c4249c4939c4cd0bd149c63a28778a4df495c491925b00ee01ec92285d70bb2240c30485750b5e195c819859ca4b701dc03d85f30bf6496a936c3ab07c549a63a186d2a4cf0a8c36a5263873222ea92bd25724c6245493388d324d222ec3bc8745249e223c0be862f0bd549ae336868ca4cf495c93388bb24d31de403b80790eae440c4565267a4c624541e092658c5e1e4a931d25700ee01ec92289030eaa1de292ec2a30741495e03b807b24ae49744475257a4ae493c46952598de21caa92bd25911760f043c987910c121bc449d925f24ad498692a88f8a4bf01dc03d85d6a4bb180c2fc925b9206491448a525980ee01ec03c839707561e4c3c886090de2175c49d9257922a49542fb88f8a4ab01ec03a9250a4a70c641fe52518a6e138a927c07700ea49360f68198a497146c924c5670191491e098859ea48b15dc2ec524380ba20ec86c90b521b6003412f524181c6032291fc5f70bdd48f63e488349c1b036406680d71c1948ee2058493247311a48a3d14700d948de0eb80f122ad48d601a80d7093e01b2919c6730da548c606884dd00760212917c5ff037148b6021809ea45718b42c085e8a45307640828182a44f178c80b5225817619cc8d7465f8e261a5437446598cbe1dd432c52238b0217cc30e85e8a44303fc0e8819f0305487e0c18187021a17a2873c2af042a439a85bc07700ba0b7c0e390b6a3b7074c1f6820ca38b486485481a900960b1410491db0eaa40da8bbc03300d93ff68e2870e9fdb19ec8bb4fe99fda141c2888fe89fdb3ff42828feca43b1a8c3a752158f3a485290dc051051948661f980ef215206a402582c5013e476c30087552415485e3018778a42b189432b44178832105c3a7521380f20b7487787dd002648464128466a17f01e416e90bea1df01e416e839121dd483e85c825ea41b462422d520b87f21de2904c51908f9481e2bc859ca40b06a410252038dfa1e3a900c5770ba5471e8e38260a3ff0cdc1ac51fd8a0e219a8fdc06303be03228fcc64f041947de3ce86250f2547d602880fd06ae04d28f9c7070f1d47c6336868aa3df1bc436b50c785b6085c03c90c6a3db0c64400516980c645a28f5c7290ef147a63328684a3cf1e7c3c851e58c021de28f1c3db23c30cfc1d343bf877e03228efc2e903c645628eec1e320ad460e10a8297230608e28edc137027e04041ac51d98e1e19cc36c51d78af242828eac6410a81474e2038466a3a31bcc064517983be018c8bc51cfa312117a8e6c25f002611a28e1c5292385472e16a86970e2a1ba282bc2f720ad472633686d8a38f435c23651c58ce61aaa7ffd0010a2a3ffa8e1c78d235d47061988392a37f137c04151bd8c02167a8ddc5190ad506be07381af09e6027a8dcc40d08b546de014845ca36b002423351b38ea21de2838c2d50d2e1c54838825ea363202c412846aa25f219c89751af85ee1c3a8d6c02504b146ae093823f005546a636c866d0cf609628d3d05d04b1469603690b92281468e3e0806ca343149c206847ca33f1ef48ced0c304b9466e2038468a33340dc106519785ee45528cac5570e65439e16990e7052d464e17b878907b54646012810706b609628c7c40d08bd463603c82af042a20328c5c0f1040d462620984110e9d461e0e48866a30b1e74312878ea3071ffc40850d381a200e415a90d2a30303c42b5517f8a6a13828bec66f005545762138590a267034416a803904260ad412e880321861f2440a8081060a06341ee905aa243201c3f28142a23743a412e511984c6435c23450f581f6050a406c2d31019434e03a90d2a1bf01d486f50b380ba42ca41bc07b106d41be16a906e8f5f017c3d743b980ba0ee214ac079052941e62839118a0ef0b5c88d461b8a2a186a833c2df21e940fe06f903e90eb181483c48738c0641da438c06722b921be03a913290db128c833406d80b201b20b5c07702d5097602e825c810b01d4042429780f20a5a0b6c07702d905c603b817088d7017c235446980be11a2040c0750101130603d84c088cf017c233446f80be11ba236c05f08d9098602e826084c70174131414380b6050a25fc07b097d020e03a8082810f01d4043486b8a6e138214cc0790531130e03d84c282df01dc0b747b390e21eca431c87110c51ffe43887fe90cf21cc890483f90e620fa414c82910dd2196414886690c320a4430485190522142418c8291061217e42f886c90bb217c432485590d62172416c86b10a91fe643587f88f6321d43d847fd90ea20b23ddc8750ff900563dd80148f6f1edc00a47b38f6600523d8c7b10029450602e91408ed71d443b547718ea21dc2828c75120a1411607890448d1b1d4c346435d8eae)) (q (ReplayFast.packedGroup 6 0x1172262c5f7098a48aa9d9c45700a21a3a99ec75b23ee461499e93b2a777079c1f153b98d961d3a9dbc3d123ed4ece1e8870115b54d7e32b930b20314cf68fb918505ee18943ce875b276a24e4383933d2766273299ed1f70eb64ed49af8bd507564cf29dac70123094ece2ff927b0cb54ec6101855d0cb94cf639c933ca75f03c432d50fb836a43ec91753ad8236164a9d5c1e907c54d7e8fb83ab0c4a1ce42f9925b02c60e5290ec625230a47dc3ce935f0cae0dbc2bc87550b5e167490e9032a75349ec9cb48a98c4a4e52442c8850232047c4d3488592ce046c538487b915221ec08f88849153046c08c88a8a74f01fc0ce53a58dee1e3a9d1c75b0ec14e862bc874ea73f1af4852539d8f561de239dc73b0d094e6e39e8350a7331cdc2c953978bfe19729cac3c726894e4e2c085e924c216da9c8c6bd271f1a0c9c6c7350ec54e2e0ea92f88b1b1cec2c68684a71306d40d9804b01414e1e26684fca70b19ac34553838d6a4e063328680a5231a34345805525214dfe03f84e6a6fb1dd426384faa6f70cf4095835ca6f318342e9537781360b2a9bac43d089e00aa8b6c01922d94dce02780a4a6e30be438e536f845a1a0a9b6c4770d55483e907806ca6d7182432353699ece387c1588f829c030ad470053678a6a1c6a3a0c6650e814d9629e871aa6c714dc32153618f5621da9afc5790c4a16c29aec6bd0ec54d6e2168680a6b3181427d53578dba1e029aac477096d4d4e1d591f6a6a304449a5534f822206da9a6c6ed10be1f6a9a5c5bb25114d262de9336a68f15dc2de811f0b254d163cf8792a68700bc91dc50b24754d0626e8594a67f1d5c3bc533d82ca0e5299dc6250cb54ce630685d4a66f15dc2c9533580f20b4c3ed533381e615ba287c50f08161a6c23753318d3611b2997c07b0a1a219a794c0d701b23ca2996c63b0c314cae07282c101414ca60ed839d03054c9e07792f4a64b03bc991c1d701914c8617282bf263f086c155531d9c3e00dc72c531b808e01ca98cc6c10d7a2d9298bc6b70d761acc5af531588e200aa985c0632615491e2bc9246a6271d24355531189b613646e8530f86020f82986cdd902aa36fa985c0670b694c2607880e31bad4c1e282848d228e11b2885c2af22154c1638b90e6a607174425f52ff85624bfa980c05102754bfe04087cf22154bf60e280fb02d54bee8878080a5f30bbc06452f78216062a97ac1d501914bce02a802aa5e31e743c752ef8f460caa976c6750e9d203e1698305101e442a974c2d3042a0abc14b52e78a261a5423452758e2e0c22930c51f25d13b2e1ce907c9bd70eac14983a0928f0394050494187fe06ac3bc493b8776248e19f83a0922b181404d81b891a7234c20149038a5240ea47cc4d90c85234e8ef86609177199434148998632100a447c24706b121de2fd87788f4b17ec2ce413f81fe060a09cc13f003204e21ccc3991282240c3d189230f4a223c03b807503d606623d2c7a525ce248a3d2c07b00ee21dc4a387a5252a24523d2c399128217e43a887790f4a234c765893b00ea01e493a8399128217e43a887790f4a234c43b894700ee01e445d817d073225042fc87510ef21e8c491889900ee01d403c88f9054637aa765c5f925d922662fc839912821d4444c8ecb127522662fc839912821d4443b894700ee01e43bc87a51132234c0db817d11774b5c45d4899873225043d1892325de226404d9260a5df0e644a087a525aa234a47cc5f9034a23e2976c39912821d4476548f9873225043a888f91d971e843bc48f990ee01dc03d807911f213342f785ed1d961d2436982f10a521c3a975c0e70add4ba620a847ca5cf0e644a087a312054b9611982ba88c71cf4342445988b2007423152e381ce0282948c40f08b5240e1cc832b12810e661cc929112064adc1cc929112064b7c48a8877128e01dc03d85fb252a248a970c60d0c894b7e2fa857b0b3d4b762669222a5b701ec03a842d09c94b662bd85a2a5af0ec41cb52d580ea01e48d952d382fa06da968c6dd0efd4b3e22885a2a59b17143b252cb8f520c9c39648f991f2495449d52c988964b1e2bc85a0a58b16ec3b252918b864a42961c5c30ec94b063d58656a57f03bc32b81d720b14af63d38778a5771e9c2b08660a57317ec95bc5790b3d4a9e22391f0a4fb1144347439987322454088807700f601d492285d90336240c39f927d111d0e662c092a7124604441cc52b385460e9a1ccc5f310ee251c03b80750336223c1cc88bb256605f484a86090bd54ad633686d2a5670eac958c17d115b0cfc1d1439990ee251c03b807907320e5c19883ab076222b4469837f255f1eac10083fea55b0eac1d152738bee49ca950c5f925414aae2dd928ea55310842ce52a790ee251c952c759254717243b252a182fa17aa94fc5c90c914a76197834ea537089c114874ea53319c4015529780ee01ec94ac60d0bad4a4e03b807b24894a4643b8947251f1d643b2528d8f520c9c201528b85de0f6a944c5930e6e1d92943c24706b94a160f88648a4fb04c493e52838e6a1a0293ec34f1159498e2108680a4bf04bc2d1517d8ce245f243bc87724be18bc48a525f90ee182492f487790ee1e644a0879d1246172493e8915250621dc3cc89410ee6498c3a7928511760f443cb86cd07414a1603b807907321ce43b2526380ee) (q (ReplayFast.packedGroup 6 0x433a3d7d2390f5d521629481e30f1a18daa41c5810c5e16baa40c62f24b551fe3ce8792a8fb014409e4ad58d7a1adc56a547b8bf6167a839c0f301de1962803c6bf0d721b0c5fa4e699cd241ca436ce691b7221b46de4e69a00e39a2a3cc5ad06f151de5dc842d172551d635886bf0d7a2d9aa39cb61262e2d722f1c10d0bc5415e03080e120ad51c610982df04b948b6070922ca8df15ec2f5546d83ba04faa35c74f231251a633b802aa8cf16ec3b054658f521cc225fc40909b212fa902c1d301c64812a31c041092e19fc21954618a42179431b545f8cf2132c369545d8bfe4af2a2dc01d081e4f0419b93cca8b30a8c16454579c9234d41408e3ea07b0b5c06f87192079515624a84df0076034c282840727a620d486c87fd109610c42de8540a8a7081c9ce8204a79f1d6c3b14d498d364f3a325c0631a92192ca29849109263af2a29c06300c2353c2478d50a8a318140dc544f8f961ffc11c544d8c02168aa25c753289317f48bd544782224ae2a22c6ef0d5950f62f28184a85b1d142db4eb78f361e3a325ceb7029a192a75bc64b029e3ada989d3130b654f963cd87789d6f01846128eb71a92192c23f80bd016a052c6b693e51b5612046db942d287e0832a16c11107ee50b432985a5287950b606080bd016a15ac8138206a7cb0184325814b1ada309475b847f017a02d40118017285a081c10683f727c950de3a6837ca85b11fca1680610c96052c6b68061184a50dc3bc4eb78c96018475b814d029e367275bcd4900c601846a284911d5d35263258d49029a019c0318eb5094e3ada88dc21305aa511488d87caa88b0ad404054438c061692a20c30107cd50fe327930aa87b08041c3887aa877127c67f54398bee13ea6a4c06700c2192c6a48db0819f06540678082a86f19449854d4980c2019c031814f1a9150d630192b6a85b008c00b85fb285950ce3a485a2a863019c03286aaa85f0ad4042542b87ea1de27f9c7dd10c218527f0c21304b91a7636f869c9b6707b4324464b8c9618249854d37891e126c6d2492192423f5c2538fd892431274a15464d890e124c2488fe28c9711fc69b89211b663fcc246848709221934a178fe10c963f72326cdb31fe619344905411842e42ca6ddc23306a5193623f8487092236ec32687789b7736ec68150078922124c24690029fe736cc0338e69124236cc7f9864d00ce192c8038d0f0ef1435616d90d4a00f36cc25389211fe6192c32680671a261de27fcc94b060223627f9c0671fe519360339007282219347f9cff3094e3fe2a08c0671cd1401e24684930922401c32690029b67019c030941120e636cc033806120e636f4033806120e612246dc542f8046005c2cd942d8bfa116aa0fc7bb102d504e6d984831b59504603380612822504c6c0cd811b61504ea08806700c2504c6d2849b1b65504e0308483091e36b2a08c921261611fc81a8dbb8046005c3aa875308bd36d600f80170eae1d5409d4921a7fa507ca0993ed124e018447f85bf285a24846c0cdab090a36f2490d41327da249c47f85bf00c250b46dd941f08fe019c011801708b6248483987669243135c03080c1016a15c42748db500ca01846c08dbd28221a64490542da8264fb449388ff0b7e507c2498766a857127c7fa54218c02481aa0fd41328424ff429693ed124e019c03088ff0b7e507aa10d41327da249c9fe88ff0b7e11fc9f6892700ce3fd4a1086bb124150a639c834ea83f36c4734ce69094612947fa4e699fde129c7f84d37a83e34da733c6010b4934de03080671a6e39a42538e66a83f507c24984911ced507e030941f091e34eaa0fc0611a71504e9f6941f2826190aa13c66b0d1950963a485b2a8471d5c8135421818202d40338ff31fde15c49f393f4a83f17142dc93fd121150763d48778a823102c28580c1017a1a4c9f386370b9e5044237541b8c024ada967c5790c024b3aa0cc7590efd505e26686d2a827505c25284a32826019c7fa54178b8e504c03080671b61505604d84fea7ab084c9ea5413891a122c24480611b79504689f84bea81f102c25f540d8aee1642a05c2330d0d48e600980072471502621987fd0f7d501e1908402a80b1ef4a01c83308cd48f691e8082a803047c2cb53ff80ce018425c511fa23e0c1a9fac0c1017a019c03193f4a7fb019c03193fb8af216ca9fcc75d27ef1b7c3bf53f58c6e16042d953f39b3a054c6a253f1829635129f7d3ef02a2055c71653ef9c6a05347415121a242097a9f6d3e9070a02fc05e806500c60dec1bc9051067e0f6a9f5c5f902fa06ca9f4c3850ed5239e47381f111814f9e03380650dee1ab29f2c7790c06181422d53e3878210029f0c5f90ef14f7e032806307a20cfc1be53dd80ca018c19b8378a7b7019c03293d98cd61aaa9ebc6cf0da21a9a9eac2d521651ebe3d7825ea7a7101c2418466a7a3084c9e7c2e104bd4f3609d81350c0616728d1c5412346212a9e5c04301c201ca9e4c01d004600a480a85a0a78f140c26c84bf086220bc42152ff8a4e11f2901c79b2405204e33986a68fe713bc3e6c40f09a9178e2f1818a82d70e4415887cd02d6001400892fe8f9b1fcc3f888130f9a0a540038080a78b17440b85129839e0b8c89452ff85a64bfa87ac1c521e94f0e07181a101394f062c1841d0e9d4efe05a840f00a600aa9dec0530972) (ReplayFast.packedGroup 6 0x1e02aebc3012bad4d3e03e934eacb7058cb2cc33f07a20e8ab2bd00d0526595619f83d10741594e2c78766aca30e143b7564f8dba1c7ab26c6dd0e39592e18095d2ac930eac45656478a6e01fc27156458dbe590e180871eac8314dc6d9563f856a0d4ab1ec60d27f158ee228868aac7318343c1563782224adab1ac1eb032d58ce119949725bd58c608892deac5f09ec356562d8cee1d3ab15c33f2aff55fc07f83a6ac53180404b845309fd589e3aa86012839589639f9378ac4718042289206ac430444a14561f8942126c2478fd4ac3b1d2c1d0561b8d761d8ab0cc33f2741585e21085a2ac2b014c22e56138ce2090434656118af617d42ce5429a8521d92b07c671048a1a32b06c07f2499298e13386770455277e531807f13bd582e19f83cd074156bead783e0ac1317d42bd80552c0f01442d155c585f25712b02c4290d014266302909888c7118c1a65603885a1642b00c5b908561642affc05508bd57f60f38658abf71d6c3b255f984da5252afbc5bb2beb08cc80955f3865e0e82af8c557282957be08f9288abdb10b42ca55eb81c60272abfc33f2afd57a63a186a6abcf1d2c35355e58ac21cbaaf1c5610cb157860f3926cabbf0ca439955dd95261ad454c55db8b762a1aaebc3e72bae0af294cc6910d1a115494c55d98756424a966c7592599575e0ca8352abab0c9c1fe55d383da0f9a888d1110e655746116868cab9f179c3a755cd81860812ae5c07d0579572611994deab8f156c32e55c583ce0f9a8a8c32922a1570e23b85aeab83155c39555bf83da493415883e4ab7b1d6c96254a38bf2528aaddc5610e5556e619f83bb074556de03f82baab6b01fc27255b3809a027aad2c26d0d5d0d46ad28350ab630c7416455af85f20b229d1c6b3274556b613686aaab130c74ac455ab83da0e9c1d08163075649341f2807d05f20b2aad4c42d2b4f048ca5d55a58e7e1652ad1c2c905961ccc12480e7013d5686091934aab3f08b41a6559d8a2e148c398559b8b1206042f5559980fa0b3aacbc79b2a3556562c085aea97752ec2ca5593885a165aac8c1232511563e0f685330c9156363a683a2ab1712c402484b8ab13092c16454dd881e53728f0c18523c1561e19f9585879e0e82ac1c7590eba2fd2ac0d503030955fe1d3957d8742076c0c2557b80fa4932abcc099059555de03b807524f155d628b8570aae715e42d755658c025592ab8c6bd0d822962ab7c1eb0c9155b607e85b0a4bf1804229925eaad70e0c1bd5569a442196aab3c7990f255596228859caac7192c47848c18c962302ab0c1112209557e013801d027555762e58764aab716ec3b355598eb24b0aaabc559019155562968720aaa71d443d18778aaa3160c015554f85f20f9aaa6c11f220d552e088834eaa930c7416755478eb216fc3b2554582c606daaa1c1750369550607881b4aa7f1e7c3c754e98bfa1e9ca74553d82ca440aa93c1232209107620e9526aa771adc3b155398d6e4292a8bc32f2a2d54de2dd95358d6e4e8aa99c5bb0b7e2d5aa98c3ab0f0154be2239384aa5b0ddca95c1d9020a0612a94c0f10ae1549e207868aa68b0f049a255258d7a1c72a91c185074554862dd9492aa3f50a43b1551d87a21e5aa8dc3d10f2553c62bb94f0aa330eaca8bc163074554560f6819caa271a9ca88c7490b5d543e33286b10d015436091950b8aee1652a67c319299d54260f68646aa0f00ac1a38e698b0a1d3a436ce6910d954162bb9378aa0716140a385b6aa0307b432254ff81be44baa7ec11b220d520e23b9482a9f70c7c16754f987622b62a7bc3b1238153d618c82cea9e7015427f54f18246164aa77c45529db095c3474e5b9c9a396c3be8e56a9d7274c0918bbca9d3156c32b50a78dbe429aa73c1d1019151961909464a9cb115427f54e3845a0d4aa70c123069d537e0918352a9bb092c34754db83da53661d883e2914f192c45354d784961a42a6ac99b0d7a2662a69c5b90b762d82a68c24b0d19533e12582ce91c3192c47054cd8a7a1922a65c1ed032d532607f813ca98f07b459254c584920b3aa61c51521bd530618d82cea97f48a42d854bd8b2652ee39f834ea9730b5c06f90aaa96f16e42dd8a5aa34703648d150fb8bfe43ea0b5c2d702d552d62e48766a35709348d550bf838e42fa877c1c721dd464607e9190901b01e4406542f8d664f3a34ec75d0d394f1e20493c6a70710a49c1527581be49d2996c50726594c1e06c93068cbf144c32f506f81ae41ba8edc0ef23b5248601c942e8c9b193449053c583924f129c3c5f7270d4e863aa93a0a663144c99853198d664c628dfc0d3237d4c9e1749326a6771e7499d51498f4e452214ac2dd052941e606e9078a0ef036c83b461b839e186aa52c5f9294912fe28184bea8c30774a3054b383ba50f2067c037019d50563029414a80f1ea4a0354b18d6222ea937c5f924dd21be066886ea91b1e7ca4654af86720e822f1c1dd0bc54e963cd93a4a95b077491341af809606baa55c7990f2140961769024a953013412c54a78d361ebaa52c17d0bd9528e0be94a18bd61d341d3549f80ee01e4881549d8a52526e17880c8a93308cc9c8549782220d4a9cbc201272d525619f8374a9271af43b354918c3a195aa47c62f0f1d52361e38790a917117c91cd41b08b9098691c8260a913101c2355487855e)))) (q (q (ReplayFast.packedGroup 6 0xa3abd6d7ad08b55ed694581d503b606d2bd9c1d103155ec60dc81b501fe4c02bd7c05302755eb619f96d6af5707540d857a9805605e4b4157a7866e4bb25b8c5c916e14fc630e925aa7df4fbc6b093f11a693ea61498163072d3e9637786d49ecb19b43778f5b8daa3c7681286a89c033d6c7008f1c9c373d947bf82b11c353e5e70c863f1be13d867cb8fa50efa3ea2795c18b0369383e0f183a29c0b05e409381b69bf337e47b08e0f05663caa6fccdf9055e0ad47024df99bf20ac479057a587620e52bd1d7612d7953760bd94dcaf3b0b9417586d49ef75e749354f2f9ef6384c15a8f2eaf43015434551bf807646fabcfc33906b55e7633692912f255e0e0ed818a9c6f103c0154d4f9a9e2ac42df8abc9a9f16ecbc148279a9e38dc69c81511c5d1bae3758829104d3a1e33686d50db21bcc20e84d49a9f35b46a781571d0d35b60a5814d1ad93fa62868fe8af37106c26a579980c600aa1dbc2dd076d5e5e0a48378876f0e441db57958a4a11f2bc9c66d256a1b6410d977aaf230cdc1ba578f866e1d3abc6cf9d1f8a1df47e4578b82ee17aabc4cac30fc629dabc3d7610e9d5e16bbd92b4af071714556578196060ec4561577f86f204243a74f319efe3cc41578f649b33122c2528d98aefb1a343a58358aef71b6437a82aaaef3049c015433d93ea16ec4f8433b86760cf4015576186825d82bbbc9fb144216e450657758b025d72bb9c40d0b5d5d861a1802aadbf170c2e48b3a9f375d84b3c4ef99f36190477c5699ad325b7c5d557718b0a0d0c3a7576f8c06405401581290b3d1f66a4287d90c6d5db604d9358aed716bcbb4c74d06e95a46b488af5160616e45895691ad2216fc2dd8aecaecf0ec41c957658202040c3a7576381760314106576183ae06cabafc60509f95d762fc85e8aeb719b4a68575981fe06d2767cf8907223b3a877c21721dd5d5e1d890a6ad27023c0da50fba4f6032404790faa9bb16242f554a18c4e4f6e0a485b6877f1d8c8529692804719b415186d500460efc0be85f929420e9417b878d03c6478a1dfd3db077d299e533853314b14f6e151809b04960b32011c66d05461b543a99757004605f42fc94a1074a50748ee93db2385008e1df8753054619b436c86d50a465d5c011860529de4ddc265971320d65a049ed903a877f0a8c33686d90daa148ca6e84d4877b0ef41df43ef8bfe4e72011c3a7074205d40be83bd0192008c26a966307de4ddababc08f063e0b2abaac5c30b9627c2ba9c6b30d7a2a5aba8c17d0bdd5d3e515823315315d3632b86610c5249ea924c55324915d2e54e86bf14b55d26147931b05115d1e35a8bfeae8b5c641ac5737885a5cdaba1c3c123ed5d0630e926eae7f28bc1198a9cae7b1894a8d573b845a1a12b9cc3d502ea0e8ab9bc42b16695cce2169732ae6b0f4c37f8790ae6710ac595567787a659dc1d057318aba152c064572f8c06167ab96d2a51639211642284c0876f03e41db554baa964adaa34c74f0cef19d4a3442678cee099ab95c17d0745491e3019246ae5310fc2d1572782c6426ab92d621256d5c8e1c195d58f525752b90c5790c065c7e119971aa4af182492b571d8c121912b8dc353069a044439e96eb0b455c6611f824d005511ce136867508e61aaab8bc17d2b715c5623b84b0ae271ea481357118fa21502b87c5bb2026503433f8766acaf08ccb2b570d8f361bdc9d2872d23be1caa3e3c4c1107e1f1ab85c0df0e2e0b6485557098f36409ab83c58f06a55c169878bbcacd759ac0645703885a10ac5995701812e5142b7fc163036546b602891acaa2f0eaca8b56fd8c1a0e841d383ab02c61e0cb7dc7370ba9204e23b8812adf314dc32456f7882e4f042c191890cea107ab7ac5bd023e52f2b79d00d05260cfc1d096f187564c3ab77c11f06a50e261c4876eaddb0c04b5756eb88421a12956c74d25590e2e3cc838b0ed9555e2a49556a2ab019c8aa56e984660d32b73c5b908565032b72c3890ed55b8e2d885b30a4a18dab70c04b02755b7e2e38b42a50b16f494256dd84da0e04a4a56db8b0611c420f56d98c1a4252b69c5bd2da55b5e2c1874eadab12f492256d383e21912b68d6ab2d9f013c0db56cd8a6e1c7ab65d3750d155b2613a86aaad8f0c0438e55678c12559ab62c32f2b3d5b0e36f871cad83047c1a756bfaba24032b5ec5810e9d5aee08881b2ad7311dc25c426784ce1aaab5bc5c32bdd5ad623b86a6ad6718243c956b18cd64db2b57c1f107cd45762dc915cad5b18249d256ab836606dc07180a0ad530eeca4a56a7803600a422d56a580920a2ab51c7650e6e1642b50c57726715a7e1288690ad3b18bc937569b88821a3aa72c605012e5392b4cc5bd0b822d62b4bc5c917595a5623d86aead235a4457e56938eb62a6aa5bd4b714b62a2c2dc8a76a96f5a4ca5b85c5149d5a4e52985bf14dd5a462e28ae8ad1f5a041d0568d81e24262b45c5370a7a2932b44c6c30d722a62b43d67907465a160ea81b2ad070e8cb40c345068e00aab3fc671045559f61ef8f0a9ff33fe444e567b8a7a403ab3cc1b3036e038c106567785e21e42b3ac3a12ce71b343a756718ea64f92b37c6c30ecd59b67dc8fa509ba3872b35c1fd080159a6136866b0d5157ceaf9834caccf180c90356658222538ab31c753204d59860b185d8acbf1cf41a6565d8e6a) (q (ReplayFast.packedGroup 6 0x5e6ac50c0d701b6037c6b5589f8c7e07d2c4ec0d901aa3bc2c4dc3df05ae434ac4cc6bd1389625e3aa85f50ef160be301982eaf83010cbe05895809a4b8ac44d2b90bf65fe6029859cab9f573c1d354b385460e941d0874b021652cc36c4fa58ce63e926f6d8892ff237b2c49c4ed00964b8ac48c0ff020617aac47c6030b4547fe1c091feb11b1bbc919588b85e25f62c44c1951bd9522659085c31601435e86b9488a2331a6416f9118b10f099c33a802aa94f144ca535409806a102426e9409310b03340365883838203743ee56fb8c1a5bec3bf58818f3e5f243c953afa75e195ac3fc38307f561ae13d986a9bdb37c40c78decaff3064c762544f80720ad4a278920903707d43fc881aa7e74fcc0ae81511d5d36566ca815d02a23ab26cacd951a8535f66be815d2ff136560a98d949afb35f40a98d3eb0fb4a6c155587b83b60e7490f58798a421f32c3bc5cf030961d694d907cb0e7102c2858468b0e302dc062856cb0cb0064c32586f83ba060ac36c81d20ed61ae1b9836b07f561a63449846901f0854157880eb0cf372c6e2918d1b916196013845c8f6b373c6df8dc11b8e1ed46e4586385a60c22c30c0e930bf074c106585dacf2074c0d953d1808a04ea432cbe1175e16ec5fa46c58d2e4f4440588650d89616e92184692167003c58ac0132165262ec2d8b1503d6262ac2dc1f103d2270a8eac48923a961669e58286b0af133491f58558be618842f558538bea5202c28c38306ea0de414783c3064a47eac27c0d7223e01b28b3c05522ce0962c26c66b2b59612e2818542b09316bc2d981e10192159403884b8ab5b11dcad6584780aa0962c22c315065209e406486f90d5119d633a84790d55610e2b084bab08304c4848583f8a421352c1ec74d0b6160ee50685bd144160e62e485c314095e9e3ab97a690b318540b687ed10b160de1c1983584da0a22c19c26d306319cc354582fa02a1672c15c293238154e6ace86f30da543ae2af90ea937f0f141fd49a589a617a24c1c983134a26f43ae9539137e1ea4193872d0dba1e041d59100aa7326944de9539210a27024d2d08513824294947982b137e1b0c35e899313764e1422585c3134960b62c285b2b05742144e087590f520c9c39686dd0f020eac1c1826d06f60fec826828eb0530dfc848582786fe47fac12c0df0a0e42b2c11c7a90801608602a8e36a5d713b4975581f8c861c4c3bf581d8c5e5dd26abc0d701be355ac0dc69b0d2e3ec2c0cd2370a3216bac0bc1d101e24332c0ac207040a17f49055813834207440c1801f2481452e06f914ab023102402087b6a177075485d512780b2449ac07c0df060e150c428881eb01b1364a3153d38a224f4ac05c50527a56026285840b08cd08a615582290da5601e1f88778b00b101c241858f0861600e33686d4b003576439857ff8de21cb2bfec5370c8d5fee37886d4a8df17d4a3757f982a23a5ab59c3ab2d655fde06b806cafeb033491d57f3875a0f82bf8c82f08655fbe116828caf3319cc933492781be0f9a487c4bd0da523fe11994b091570cc41ca4021a7da249c033806500c6005c01094250b664ff43a2874d0b0223fcbcc890f0702553445557ed87024f720a5c14d029635babf5c74b06f15fa63cd8790afcf0a4c16457e58de24ad2bf1c7a906421cb2bf0d2670546587293ac2d924e93fa63048fe8ae6b1e6cb9a575f81365d7aba8c5f92ea14e5e3d59396a0af078c82b492181a224829f8c5f327e153762fc94dca8b7106ca2d511b819a446a909c1c724255e66bbf83792dae5e62b1fd0d704c50c7eb1f83e6861f0c7c18780c8afbf092ca1357dd808a01ca386c70d0f2109ae13586a8afb71a2cb099374afb303c487957d784065f221f2c30107c95f5619897d382320d3a497c6fd125d5f4693691f6af9f15dc9d657cd85d64c92be4c3cb07920322bbec203080148762fd921c9b3b39546ce814d1d5d53ee04794fa91c7013c02981b0916f1b5481286ae828b0514453c24f07025df20a2c8b7028a026c1259548828b1d4ca2e88b72f861814b0988a711c6051422897bf0d221a2c3a4874b0b4604a40158063017a02fc1ed8172828b22dc47197c3028a007c0308063016a02f409d820d11c2558c2e18826828b22dcbe186052c2605149c2868b0cde5f24a128147005536063268d80af93498490484f6828b22dcbe196130882051433597c8af97051ca1257c98e9200ac87bc1470b665e542d84145828a22dcbe184410ea65e8a7b2c14706f105ce87b8376828b05cc34688a71eca5e4c45b96132f86238c220802b0c0a1614be480fd028a59e2be4d2610b6505ceb0988b72f861104015810d020a05ccb7157c78e9a0ddabe2d7611cd15f0e22a969eae270c5437a872e91c718143a9941c914f22dc30288a7099a05f485848a7916e19b4345844108aa11443a997130c0a5f0c45388e12ac6192c08f910711c55f0e33696130ea65a0401581792eca5a1a865d0cb21e922debad88b6af83038405057bf8cde110c345416b81a205aabaec5f92eb95ef61bd82730d1a5eb63a583769ef7099411548b79ef65eb4336868b0d1a110c22b822d04825dbc453864b0fc622da7bdd7ad1ef55eee100922eaf73078c1ed575daeba17bc91581dd01915eb633696192f59483619f920caf5b1d4c336868b0d1a0944bd657b781da) (ReplayFast.packedGroup 6 0x1144a19927cb0df009c2c3923f30de17a2ca1c02b03025a0a1a3c66d004e0a8c1a3926723920e9c291818109a953b622b94ecb2830a8ca2c82cd01ca027ac9fc39f0e9d64f612382c8b2771afc9b35939866a04541a759378eee1dcc3305929985264a468f593585ee1b52c99c523235d53dea7b8a76b2631d443aa8757153a047c5de590f891a1264c87592f8c1249cac96c52722d164ae3b98732b21f643c6895929891a344ac8ec3ed06e9636e3a987572cd75d4c54786b7152153de2168a68a26f036406b8cd6a26744dc3544113861e59aa044c0890226163c08f9132a91313b407385170ad944ce3a987510eae170ca448a9331da4e0454c411381121d443aa875731c2044c53b85c914de1ec48528a78822702240a7815902b633bc0898639011231dc6488c2907066182089d8e102261d543a88bab0b965b7cc768ba70ea650bc5d2411382261ec4a7b808902221d1c3a88755029e05640ad98db178244cc9e58c19181e302c1c181a106d20e8cbc08c1ab1b702243aa85cb214a2d12899c777037233bc6148285050609f463b8cdd1952310c8998cbc822702243a8875531da044c3d88bbb279e2f02429d8db22c207fcc9147b18eee47dc8c2921526760bdc8b097d8823b080432d41138eaa4afc3a898ed023a044c23f80890ea664a44858bb3177a17345dc890710a664743d893810cca101c34e591d8ea21d4c3aa991d176564a604490a4b24f0a8c49d59218c1216baa7bc0890ea61d543ab8885324253dc2e585c9324e04644c798ed285e26a2c93d4f70eaa1d5c43d8777149e29bcc7683bf23ee48541ec83d7203164963189900b2471ddc3b998ff019164863a887570b86047c08d896cb21f341c02a990eb23f1274683591d846252c2c8dc4ef08c1633625b84b9319a64662789138a47b034cc0484db2479645e3a987510eae2a4c09189c8b22b03bc167591389b6468ac86c6270cb5642e091899ab1f31d142d858d7925e4612901c6332405633e4e08123175561168b098e10e8a6064064514f8eae1d443aa94b70ea65ddc1198bb329a62f9282cc7730e564444c70874520b2453c06440898112635c3aa85cb2dbe0224c6b85cb31f204443a987550eae642cc22858f167a293c0ac815b0d66046459f898f319e48bc9e58c0eb19f642c2a998e10ee64584c67990d24f5642ec7087770ee6195c88886610e66188c99258458112635c2e598f90ea61d542ad845919c6170c0ac8b3d190e1acc59f98e10e861dcc8b098cf308a1cb2c6bd8f931c21d4c3b987510eaa642c24784a1094e126cc8996990aa6159c2ad845919fe3074039801d2412635c8b098cf321a0322c89c7530eaa34046118d0d322301248c7590f8ea61d548c7590d862a1cb2c6bd8e10eee1dcc32d862731ae492ac85c7510eaa1d5cc84cb43320f047c52d5905818a1dcc28d9058b1f363e42e185cb0ea61d54c81cb3d0d7a2d02c7cc7530ea21d54c7c8bb3177a1afc5a158f9823e52263a887570b82296a044d8e10ea61d443ab98ed31fa0224c6f948931a5637e3a987510eaa63d2044c0890ee6635e18a98498dea1cb288ec38306e90226c7098ed31fa0224c6f98f931ce635cc708745018a61243a399030b5a4472c81d8e731ae1d14c80c1490b6145863a29160b1af6384c6b80c8b1bf63843bb8773257e637cc6d927b03f263fe311935eb1b763843bb87730cb61984313901881136384c7698fd02221ddc3a387730e8a636c23a82650112051c2d8810f03ba0324c7398df31f249ec80c8660b1fb170c3a9875531d64afcc7786b331f717245d258ef8b922e9aa44c11f15261ac454e4089b1b611d423898ed31c204443bb87530e861d1c3b987550eae1d14015806f011203240a485b103ba075c3188e0f03c618d40d98377110a637c1c182790e66465425490390db20a4ca4494f70b1e056c60e54f78ea21d543ab8a77023226b2a44c7510eaa1d5c35994890b862b0453994f717750226088877731ce637c04481b924f663bcc7cc7530ea21d54c7a87510eae047c2de8a8ab1bf1d4c3a887550eae2214c7798df31ef26b408f896cb1b71d142d785b303c263843a198db00e2032429485210da563d65d998f3977a63c63588bb8b1b71d142d785b303c263b4c7081110ea61d443aa875731c612e40649849203203c4c6d888531de637c4d685bd138163be2e198eab1db1d0cad646ff8dfe1cb2c75c7530eaa63ac35b86bd175d63ae3a9875531d32ec43598bb6b1cf1dccc72c5652bbd638e3a284750b5e146c25c58e18e8a018c03385b2b1bf1d443aa875731be1ac45de81231539637e3a887550eae2ee40918a98b1bb273c35889d2b1b71ddc0dc98cd01914afe3bb8773257d6366be6872aa57f15848a492bf2575635e3b98745017611d42a890590b5d63562b28732b1a71d443ab98d1823e2a62c67c6fb2fb1633607380e10971601601f9804b19719cc36a58c983a244eac63c39f295a59d2c62c6730e021b52c61c2a32ca96306339826d3149485e3aa9216b17f1e7c1e39252b17b0f041fe58bba8da17a2c5cc233271d62de3398477315d62d6339874eb1671b7438d58b1866e0d72c57c7010d4d46de00d91b6b15b012c05258ab8e025232c54c0e9040d5f16be2802aaf9b14a4be654a5899a5292c53c6350f25383e0ee8e0eb14b1c0435458a38b02))) (q (ReplayFast.packedGroup 6 0x148c74786991b8e0bd406481bb03ae07546ed8dcf0c7640f47354e8f9c0614142364e7f9cfe3a0e6ef865f1cd539fe701850508ce382e0748e0300c2141441d90d9216a212c73f8e2b1b96382c7064e7fa1b2212c70185050a52376c31d8e0d1cd7372c715c2851b99383606f87190a89382e31d8ddb03ae032416882f105ea37246e382170d32097a701c4891bb137fe15783069bdb0dac6e64de58a2611b26f0c3671b99369e03c941088d31a6c28990d921d211a40098d4880071a5c00199809b270a0c6e64d919b7e363e2d68dda9b1b0da46e64003800600349074d8b80f6140c3e9465f9b1649d434a848b05b214146c684691076217c32f4d8d8e2e0b6406f86950916141402f800f08da20ec86c885d10be212c86d86c70dda15141da86112129362e34a848b0a0a206486c846c9b1309d46e64d879bb2123c6ee4d859a92374a434c2e30a1211f42d686931bb637643be81cf0dda4cb442a88689037433c1ef81c11035360e87a911525f935ee04781b89af31e6c1e886f10f2135de6bb8dab091a3f726bbc481090e36da224d6990833172cb6f40fb81f61a94293926108fa106436c40fb80ca11c407d87490b02161436c90390892099401544498aae112403784ba9aeb0d648488051026d03ee07d81e3320135a62e198fa9a832c3c2dd8afe81f703ec6a087730e46052435285270d96498420a8d6906c61d3c73498a300ca099413e802b089212ea6b9d4f9163535a63529261082a35a4032806f12a935a63529261082a01941bb8955097660f422486312071358677d8d6102aa3a0a6b2c15502b605747154c2f98ca0acc6174d5d9aba0acc1578de49abb37841588e8e9aaf305c1ef8c1a9a831a9407d9261082a01946a081e10c6240e42ab919504f209ec25d844912a935565818989024629226a6d8393075352e2d5874e9a8303ec20a86a524c2350481c8557232a09e413d8065097611240a48955aec20dda4a9cd4312aa047c4a94d438232046c4ed4d418b02640269fc5f92f1534b63cd98a68fcb181427b47e18fc237b471a47e187be37b472447dfa6223982112c2251cd613746eb422589be13646ea40fb8d4a0bd429380650e22357439287230db21d2c20c8225074211f40a4837702e609f41648d6501f61f846c987df1d26055479e47df88fe00cc0368d910f7a43b43ef87e525d23a8c6b4815521ea074476647e59dde075c82947e19b0e352c3f08d7881f711fc20c874b0e9206ec03d87e51a5a34fc02d87e11b1a360c6c48d850a06037c16b85b11b1640f43eb81d703ba190407d8d528fc308546a08d4d21ea1f8487192e91b1e0b741c882989a8307748294d3f9a863502696c07b037602dc0198d2d01b2140c03691270f8a21442a184d709b634fc16982d71c0643247b44d3f9a7e43247ae82dd1f0d34fe6ff82dd1c1534b669680d71c1a3e2cc4e90a9009e604ccb54d2d806601b469f90e71a5a0b747c44d3f8f8620743de87df037635547af8f6b1d4a075c0ee907721ea3b02696c03300da1ef487681bb042a355c873829903ba3b3a3f2c47f1a5a3ca469f87e51d2a055479f47e580f6140c3f24d3f9a7e3c6c16b8f1e9a7f0b4c16e8f268fcb01640dd80b70166449c89787e5005a001401784d70142050c6f04d2d80f606ec05b8d751ae634fc6bd8d7705a6016c28180df225e42ac26b90c91a59359621084ba9aaf016403690e70f7a3e4c7c482dd265d355603d8f5f1eea3dac06b850d05ae449a6a6cd551aae439a6a1cd431aca35326c9c0d701b23e3a6b4cee91b22361a6b2c0df21cd357635285270e221b643a4874b083211f423f814906ee05cc13c827d0e6640cc2d881d703ba35746b28d691db635e401a8e7e9ad301046d38d871b2666446b44da79b223ba4cb881551e15364606a806d0f7a43b40a88eab25d23a8a6b2cf391b4e3a447804d5d9aba35946c88e911dce65bc7764e918066035403687bd21da054475492e91d4136466be8ed89acb00d46b28d911cfe65c40aa8edc9cff035403687c3103a054474790771d213646790815d1dad359601a8d651b22035403687c3103a054474e90771d3d364673f81551dd5359610a999332e26044cb78ec29abb35746ac99951b2266446b24d599afa3562ccac2153326354c69e981180f6016c07d90f50fca6042cc9cd953323036c8734d5d9aba35040a98d8ab31f329c0448c48b31b141432084890a89662e6948d130d3632f2cc4c05508c1661e025813cb237013c3a987553235661642488410981660e029813cb237103cc8d584b89b2612acc0c2e10fa565fe687808918ad32fe65f86970d32345265fccbf0d2a32d2cbec08918111f463e88542b2f7103c22f59798dde60c2cbbc9a9023e25a2cbac1dd0bba061a4b7c11f023625bacb9c31d045a5162cb8ce811cf665be06b90e6afbb03b4bee596d83e25362cb5c10f005565a624b8feeb2cf4a4422c596583da425acb1c26d051d658630281b4b2bf4d2ccaec11132ad656e03f8123033965660f48196b2af0e048485955823250a2ca9c5ff22f565463049394b29f112c90355c18f36570271ec2b3056238f28ecc31d0e5934be8ec86d69a5b653c69682af1a5d653e15882b31ae965361578dcab297371433f8dd0b1072094c4159498e960dd2c57c673315d651e2c085f0b28b180cb3854338c02) (q (ReplayFast.packedGroup 6 0x29c6a48ddd094e37626a4cf211bb911a66f0805d1e36029c28781051b8201dc16d87db103a42d46a48dcf08d234ac6ff8dc320ee1c546ee4469814e01740828dc100ee0b6c86d85ad1ba63a7c2344d4985de372410b8d491dd9029e28780b9020a370416d801f014e07240de81c71bb6370c6e791dd1bfe0bcc6ef8d2b1b8e16b46e98e9f294d3ba686c98088a1f143c6c6cd8d1b9d2c564018299a1c60a62287c50f162a04146e08ded1b8e041c0848ee900ba30b43a786cd21de3722774cc2d1dd6376c2868ee89dd730b42d68eea9ddb16b46e94eeb9ba6142c774d3b91ba92c5600f800f019638ac064851d1bad143e0828dc11bda371c00f800f1bbe2c540658e2b0192375c28c851b0a2e374c6ed8dd50ba2143c775861a962b377c0828dc1038e37b46e3805d00ee0b6c7748de10166436c42a90d91dda374c34d8b1508dd3bb60828dc1038e009c00f800f0b5a376c6ec877d0c364cb42e785d11bae3754904955720713ba60848107185a62d26f0c107020a14542898ddb0b4e374a16dc2db1dae372c16b8de08287050c831980885b7371c16d8dc905c2377c61686cd2ee13aae0e783691b9d20a60e18eaa8c231a5c170825f1016214441486109d430bac75047d39b8e084c6e98d4910162094289869b1b0e11b23ddc2eb21e5098e6ff87bb1b85003e7748d2b001e11fc1318dd7016e01cc0248dd1092e3772007cdd904c6375c00785071bb607846df81d70157054c6e1400f801e370c0558dcf03be36fc3ddc1531bb102ae1318dd71c561eec78f8dc704c6375c71580ab03760b7c87240ab84c6375c7158f1f1b8e01dc0558dc103b2076c6df800b1b9d003e1318dd71c561eec78f8dc70376003c0e881d51a5637046e7807705be1f4a715c0d901ba3c023ddc6930f76374c1318dd71e3e371c7748d2b1bfe370c77684ab1bba37446ec86970c82377c71587bb1ba6098c6eb8f1f1b8e01740dd8f5d1e4e02cc4338855108e150426b90390b9e18c430a8dda9e4f3c7c7938dc69ebb098c6eb8dd5044a102479cd9850a813bb63dd8dd3018a02dc23e801d00e538ae03c807b1b921b3c6ea48e98902474a3ddc7bb1b7e077c6e782631bae141477647bb84c6375c4748dc301ba141478f8dc700ba06ec7158dcf03b6370403b8f390f76436c86c8e0308d91eee78f8dc705aa372c4748dc302a21eea79ccf1f1d06371a715c2631bae23a46e1850501ba3c7c6e382df1d06002a474c2631bae141478f8dc7001e07440ea8d2b1b82373c06c906684c7098c6e58ee90f7738ac69542639bba3ba46958dff1b863c7c6e381bb05aa036c3dd847f095a12bc6e98dd10d32101cc2d91b104c51eee06280b711d215c4c3885fd1e3e371c16a8ddd1dd234ac81680732636652c348801d005a37141098f3904be200c3dd8239055e372427e86cf0da2377c354871517e53ce634986991ebd23a67748d2b1bfe370c06d8f1f1b8e0b546ee805d037602dc3888d931b8a3ce4109902d00e6652c348801d11d23d7440c881521d2219c12f82630d263d7e8178dd29ebb370c06d8f1f1b8e0b5483b83091b9e07a40ed81b113293ce66ee8ee91a563ce47ae94271bb240cc2478dd29ebb01246ec848f1ba61034a454f399bba374424d8dd89e531c9c2b84f2785b61b3c6e44f2185c2000a131c0b11e3e371c34c82629e3f3ba476c4f1b81b6035c780cdc31bfe34aa3ebc2d90fad37866f08dce9ddf129406c8507224d3bb66ec8ee91a5637fc6e181531b7e37340ec827d050a0a0c6e08dc71b96371410980db216d3bae42a88389dd33764986815d03a6370a773c5fb0b453b6e0ae8dd89db31f9c6954ed784f237323ebc71506111bb603380c925f20b4417982e91b92371c6e582170fae097c40588292395184617085010a4a146428f86ed1bb6375c6ea84a501b2362c30885449d9f0364893426189261a6413047e990a21fa2761c0ef22d13a8e2818409098137fe3f3800e90d30bd4c9647e784fa3732007c00f1bb11ed638c984a801f21a46e38ddd01d201847518dd10936003c6eb851d0f6a374c20387e71b924e2c1788dcf246e376c28891188fcf371c6ee87b51ba61a647518dd10936435c86a47b5801e375c2568ec2801f3a8c4348dc71bba03a4030800f1ba6149c3f38dc91bfe03248b481d503a21ed26ffc8691b8e37741758dcb01be1c646c9821705b637446e2994b00820abc6ff941f04713b0e6e388690fce372410b8ddd1d4603a498d80731b8a652c00e802d25fe1a4c86a88030f76373411c8285329921a64348ea39bb201246ee80e900e640b42558dd7001e374a434cddd1b8e377c6e88ea31bb2126c6c988689d47377438a8e6a90d33714ca586c490bf1024c0647e78a4e03a4030938b05e2373c064916905be07446df8dc121ea1f9c85a8fe11d491f5e34c86971ba6465c6ef46e99bbe1c5c28480df0d260b44063847710d236fc02d81cb0016371c1768dc9266a217c374400b8396016c00590db0fae43a4751400b80160034890486988f221a2760c71729fd0dce6df83731b9d3aae28391229d531a5c6ee4ea59b263712751c01104bd3a86030914c9d3f12446ec4e9580f20b7486d4e93a172098a748d18925e53a3e6e6836b1b7d3a0e34c8ddc9cff00cc705c0d900d9003e0748e0300c2141402f8e7f001e102c6ea8e831c16) (ReplayFast.packedGroup 6 0x377c38b830907ba11bc6e4800f0cbe373c308877b25160e341ce825d1b82004405381708c2303b40028dc705aa3c6c0558d2b00b209840578dd30a3e375403d87dd10c2000c6eb85250c22376a32fc0ed000a371c16a8f1b015634ac02c8261015e374c28f8dd500f61f7443085251bb6000c6eb85271bbe1df4308d32d1bb111be13080ed000a371c78d90c688d302ac69580ed000a371c23f85a6853300d424c8e0a800709840578dd300ce03b40028dc705aa02ac6958f1b00b2003c28c80031bba03241788dc900f20a6486d8da70f821a4c91a90331ba10a6600180af1ba6019c28c800f01920bdc14c40039bba000c6ea807b1bbe02bc6e9851904c203b40028dc705aa3c6c00786970dda439414ccdcf0017072c0e78d908007377c13080af1ba603b40028dc705aa02ac6958f1b0532373c005926108fe377498680030b5a073c6ed400b8d2600140578dd301da377c14c8dcf04c2371c16a80ab1a563c6c0058dbf0b5a37646ed81cf1bba129c00143b986ca373214cc0af1ba61464130800f04c71bb46ee4261815634ac98680af1ba6019c0558d2b01da00146e3805d001e30b42d585ad1bb2376c28385150a1a375c6ef8dd51bba105486684a705e237248a090c30f7a5fdc91a802d1ba25d84a359032815f098c057826084c702ac69580ed1e3600146e382d51d06098c6ee42618532018c1dc850b04c237521dcc0ed000a371c16a8f1b05b509861308dd7015634ac00790cd1d3e03b40028dc705aa02ac6958f1b294e377c6ee82f10d32372486a880b218620943de846b00125fda1b9d42528610a66055829884c303b40028dc705aa02ac6958f1b091a141474187ae844317740c24217806601b43de90ed25d1001600282ed1b920bd46ef80ed1e36377438a8d8921ce3712002c065001e00146eb90cd1baa088410b8dd2844300146eb8065001e456a10bc0051bae0194007821722ae376a10bc0051bae01946ee80ed015634ac00780c90a3a377c34a82d9106e050e10b8dcc800b019407682f9015634ac0078ddd094a03241108dd30cbe377c29485231bb637541b98e8f0286602400288250f8a041a10bceab039a36fa076c0ed1b95041e2468e0a81db377408380ed001e1a5c34c8ddf1ba60bac8aa40ed815634ac0768063261903b608380ed1bbe02ac695800f05c2085c89e80c91b9211a417490d51b9e201c88b885504c2374c289826284c302ac1dc8d2a842f0b840558d2b001e031c280826104c6374c43885250a3e375c6ed8dd50e2612946c586110392073c10b8dc11b9e37241ce932104263712131c4930f5d09860558d2b2c7e11ba076c0ab1a56003c17982eb1bae032471585010a4e148c6e98dd5226220ec85a923b006637141398dc70156098469540ab9cd6364c3eb8ddf00c2098c6eb80ed001e1f4c28c80c91b8a02ac6ee871505a23c6c6ff8dc30d2e084c12f907121d20abc40c8dc920ee0bbc6e747d780c2098c6eb80ed001e1f4c28c80c91e360be46ff8dc305e20bdc6e783df1b26619a3e9c2631bae03b46ff8dc300c2003c6e987d70fa6377c28e80c905ea0bc417b8dc71b92373c86a90e91032521c75247d39b2637143f387d28faf03b46ee8061001e1a6434a8dc71bbe0bd487942638156377438c8dff1b86098c6df87d7101e374c58a881f10a2376425090791b1d2c566ff8dc320ee3632407c2d50a0a122c34c8e0d1096436487491cc8fb7148c75047d79bfe370c3208dd88f771414240919a8443372c38c8f1b0f7608641108dc521ce37223ddc51f1baa14946ed85271bbe3c6c02e83731db212943dd4373839a073c1b947bb80b201ec16c85011d82449c988802d081a417a30dc033019601b22d3c2d50f8243a4003450f9c1a3772234cd2b1e36372c17582e705ca377c6e38dc90d2e4354405882508d2374c249933088d334ac78d8dcb05ce371c1758ddf0d2e0b946e490d5100e215488b82e91b9e0ee6986805d001e16b46ed877d2252186c1dc838d0b9e11a2237c00f019638ac6eb8f1b1b961eec6ef88710192374c28b83a908163752234c18b1b810ea624992e685e703cc3dd42db9d06490c859846e81571f9c6e3405d80ba36fc6ec82db1bfe02aa003d7f7000e097216dcd2b00ba4c3214cd30d1a55041e76b8dc6814f149428f8ddb0ba2375202ec2db01ee30b408281070212370403b850f014e0a646ef82eb05ee0bc417a8dcb1b9e37246e38f1b072201741798dd30b5a376c9dc8dd5278a143486042f38a1e0a646ef82f51b8e0bc46e4821705b60bcc741825e85e7143c14c8ddf05ea371c0828dc105ee373c1788dc90722085c16d8b148533143c1798dcb05ca0b9c6e48dc70532200c1d4869321a90ea614c88030a1e0bcc6e582e71b8e0b946e482171b0a143c1798dcb05ce371c0828dc105d2373c1728dc90722041c1d486dd0b4e1e5c6ed8ddd0efa1a5c56f4299820a370428782f31b960ba46e782e51b920e441738dc7042e0b6c14c42f388d2371c4078d2b00b204146e0850f05e6373c1768dc91e36029c05c807705b603dc0078de10fb642fc40e818d1bb21f5c0ae83dd040a370a3ebcf1b0fae3772407c1051b82143c2348dc705e6373c1768dc90722373c6ff8dc307be3c6c40782771b8911a678d80a7020a370403b84691bb614546a48d2b1d523c6c9ea8ea49a93))))) (q (q (q (ReplayFast.packedGroup 6 0x5147c5c4470d153e2636c86d31f0f0bc438746e98dbe1ba2735d8d90e65378e300859c9abb39ac6ae8de29eeb0e0409c4f6b8af61d5495c861d27e2488cc4480ff261616c491485af067e51ac9304ef99df23e727b4c0ef04193d8e154822a9ebf3b7c74c81511afd3d76332935a9e5b3a3c3c94f278af24adc2ce805308ba104c20685b306ca4e82791c5370e413c863cf98bc9e031b7438b8f009e3f18bc78dc58124e53c069b587969ddb597c3414eeb8cc61cd49ab86d49db711bc3a498569daf652435443db862e608a1b0cfed0db109be1b0877307b647741378383213d2dde35f86bd16dd0db6b818b4108522dda1b0c78d1dae06d413781b901fe0eecbc183db23ba50748e192252d7a0db41b086752f46011490d43db9dae09bc0dc806700ca3b5c3c682f70a523ff43d48db50ef109be17b81e30f1a3b5c0da83db02f206e4137801700c6019c9fd97ed02753b6695e91c284df0bdc0f1878d1dae06d41ed817d290a09bc8e187a7249664dc3bc426f85ee078c3c68ed7036a0f6c0be94850a5206e41ce8179067e19cc37793a10db23b64b9884ff00a638dc137822b1c0e0cfc3c682f70a5251e47fe4ed9af361354bd3955e9daf17e42ff94848e4b1c943bc4eab8e960d0c1a096ca92ff046408f897e9d531e848ec4ea581de6052750c6290e161e3a74fc4470d213a762d885af028e4c52747c79f07fe0ff4be687909d1b060c0c481dd0bd13a0e029955f08bd39ae03e8d5d1d1a0ad474e4e6780fa0ac47004e2d8036009409b4e2b81725732708c02500525a9c94c845e9c0f0d5c9804e03b2ee046c08c8a729bff038c0514dfb809e473a6f6c6f12919378681c90290965377e28693029bbb041c28294049bb706d402581b29bb3014402681b69baf451cc044dd5820655426e9c42909cd3746c5d90b0830b03fc0c24dcf81fe07440c24dcd81c6372e025809e9b93262c1048efa9b8f1bc4bf44dc58db20b343f9c5230fe5029e05390071b8a1b0435d8bf29b8b401c5fc867d200e5d1a6e1c02905560bc4a2f4dc1899a47ba6dfc67b08dd36c615182cc9b4f14dc38d4d9d8f4e40826c9c7a710ed0036096800c9b230924aa44d8f877656e408290f88dff1e6c18a86fe9b1b5f6cb09917d26ea5a7a6c5c6ef2f3136263d483210e65361e37a91d09b0b114ca264d498eea13fa6a2d82700a260a248dc9130eb62f14c60891a9227246c4899184985b0c6c145491b92261d645e5891b0eb21d6c5ec88130eb230b45e98b510d821d9a616c7590eb659a45ec49138eb61d644898bcb17b21bbc6164d359f3e3d9c1c88ed0985b1d645ee875b17b209b4616876712371d643ad8bd904da246c2e585c316a22e8c23b857931124fec0a398869a57172c7e34c2d8eb21d6c5ec86bd0d862f4cb588b50973b172c3b34b15848e47fa006c253001929b62df8766936718ac1ec947e92271d6c39c87010de21c243838bd5178a18943ce921d23ee4e54a8d8b9d07560f645838ac907260a4c1f0875b12261ce417c8301142a43ecc9e89b329c229f24d5c027003a04d24b5c9ab0236047c4b549ab9356046453a49a3962a268c08c8a6c962b046c08f896490c328bc5108537140121562e198ee90771484991417182e238446fd82af1c0d20de2aa820e902b0b8c869480f83a262a2405c1dd0315201e19f92f68fcf36743f38e2d02b635123f3c155029e34d23eec2d921a51f5e19083fc8fa735dc24c8db08f5f19e4b6b46ed80ea0b4c15890aa8dd31ac438d400780ca001a32fd3f31ac1186e2228e668c330aa49ba91f08c23006409396aa8a1f0a8c36c446f899a1b62235c25302660d72234c0b52d1a03c4c1084fa87731dd427b914309f90b6e28381cf10cd098e17b92f484c30184bb7425f832a626a0b8c1711ec60acc7964171856a0ac479141438eea06e2076c1db2f5502be1758727065902ae06e91fc814f51cc98c947516d5017638785230db1004604b97a8801f131c919400d86720d72005c0770335001e10c8e90800702ac695930d000602ac695800701de3b6c6e140098c7e1862003cdd9015634ac00384a71bb9001e0038dd30b5a376c6ec80ab1a56372c6f68dc70b4e212c0048dd70a0e18ec28740099bb202ac695800301e205746e140079b9637b46e382d5000e1ef441990c31b0e3a0c12f801308d5001e0558d2b1b9637b46e38003019602d402e8c2d000e376c2d48dd90922186c0368dc5006a0ee482e8e911ba1001e16a80ab1a56000c288800b0386370c9848e03020e001c00492111015002e00180cb05b50016349846c800702bc6e9800d000614940a18dda8007002c6e7800d04c202bc6e98067001e000c6df81cd1bb647741318dde8007000c6eb8261015e374c0028dc701da02ac69585ad1bb2376c251863b0b4e212c287400b801a02bc0058dd2801b000c6eb826101da00146e382d5015634ac78d80111ba200d424c8299224e1ef4006919c802311bc6e480031bae09840578dd300ce03b40028dc705aa02ac6958f1b00b2003c206801121b601ec6ea851f25f203246e782f11bbe1ba40028dc71d520e62008c46f1b92000c6eb80af1ba6019c076800f08d2004423e92f90192373c17886e8802343a40558d2b00b203b478d8261000a371c16a80af1ba6147c6ea807b22261fb42928ddb265e20540018dd70a4e) (q (ReplayFast.packedGroup 6 0x231446a93e711a2019c030876911b21d6c25b942f119a112c9625393918223149c988d4918b4fd446e930b27d22364a188625118a0082c34c44b23e150c635b943111a123169fe955b118950c603380650d7a4f6446653f5a7ea019c031930b284a1824a1893f911a14b1696288c4a7eb23543bd986927ea4c2ac34c8c1272701842b09392b0cf17ec95d569383fa5a4ac2dc2a9074d5b3e02996ceb0a70cfc959584b96b21afc5f7583d8da61b64178987ca25715348954d2d87b234b2b9ad7350f365fa4395872d0f1e0f548ac583b804e007ccab91ab23fd60e626d886eb0471dcc396581b8ee61caac0acae10d7e2ae27becf7d1c32037c7044f7d81a2034c7be5813ad965ddac08cbd10c1a2f92c06c51f31455ffe03f80029beb0abc6fa57ed94b254d452b57e3890a65a27facfe31fea120480145e18bc21484bcd4807900e0e840c557db8b6650943a69794af8b1d9439b85d52a02246abd5c5fb0b495e9e80a85a2af4b10b42735795adae5f1201fc58f007e10d2386c79d0e195e3e3a7978b8b12161c0154f7f9f921c5c7bf45458a121c5c2a2577f81de0fb4196575d8cc2075c32b53b1a7623e22998c79d266151f6a3e99830d1d5d2e287852324cd431e5708b25218e3012ba3caf3133207b45ab57298cf60a8436a570d82aa3c52b85c1551dc95c0e03691fd0062000ab7fc2a305951ed606f84970f69461e03b9186adbf2cc45ba842b1711447e06b911f2469529e06694a6a78b02dc0628570a3cb1d548f25053a78a414ab65c5bf0b7627d2b60c2330fc55ace0248460ad6316042d8569f814e3f1a725cfcf30363d52723c0031c8e0ac47255699945e28c48538a2aacbf0ac4406563f81a24632760c5091d8138f671e8002ac5b300c60286b117f9583e5e085bd17e157365158a2f0d6228a2ae3c7912f9a1e4aac8c1b1037217e4bc1557980f20b4c86d53e381e615c289fd24b227e6022747c79f27c50dfe9ca83c706fe3a3aab9c79b2ffd55c61519802a8db178ca3699750b3d449627d912509ed559629187cc9ef70a8433d8f7aa4ef182493b84e0aaab133491955518f4a1694aa4c57f0269544eab2874924f908ae33d822aa9ff1d74b1c54f98756421aa66c5bd2f9d531e0c481872a56043401380c508fa16da9a0c1dd030d18f62bb81652116164c31e9096a1a349149a0819a901324848688808a93712f4803548baec200ac33d93a0a8f304644be547383e251ae84496b30c890b1eabd82c6a89b148c26a541fa39e0b3aa08c71507c1503e25e86d6a80b189cc804d3182a634c24b7c96f135e046453c53fb853a1b5a087c147021d4f5648d8762a78b5e54a1253b18e0a48ca9d7d60f2d954e4e03384b911812556bb08954a6d701dc2e8850d1fe5431611e8249005541ee83d998292ab43144aa534d8d4a11f42b0870e946f046408d8a36a66b15e43d253318f26485485a933aa65f63dc08d811914ed4bae97592b8a65b1ce4bd253238fc62ae2788d5712e953bde19896c09c7338e40a58e889de33bdc77887151e213bde38c87131ded2dc62e18b70a6332fbc2de8bbca62b0d942d9531183ce5362986d2df0b0216cc07e8daea6130b7c16e8f42a6072fbca6389d2a5fb25f40f88992a5ef08b43f152f5831e5362979c9c715222ec4ac88bf8a5d74fc430e9568a5cf18bca47985324521c049c952998de2523a93ac3b1115528ee51d8abf159e25e4ad08ad89d1b3a342f750b581e242d26c7c3431b1d495e06e998c8f6363843d844c9899261ba8fcc1d723f1452e284914aa337466c851416b838e05aa925c50b281d39fe2528e7e9e5303cc794411d8f560472921c7a9312d23a628288e8922718e448940af81e602ba912c6012e51486e1c198bea42719ccc525211843e61a2907d8eb31bd47f60179884a1770ba485d51d38a2e4baa8aac5fd22a93a863ce8ea09b9b06a46e64dcf833e373a8e8c579311142be0ec90aea39f039cc8c51cd80be484a8e5c5812eb946c61a1977e8fb314a43ec519d8a125c2a8cdd3e72e19465e06b923aa32300648c84d6d829e35b28adc7572f1d455e1a0962ca2ab1eac9d8508d8da61b64293949a9fab01448464daf826a04e402996109b4b0144015813526020964221982e8443018c10d80fd00a200ac83e839b0f5d069e0ee80ff034e08826bbc1cf0efa4d323e9c7d31aee124424484831b511f4e3e98da5093a12546d74da59faa128c6d247d38fa63f5a8a6c12f025219da8a3c7630e6a1ce4340834f084204442d048f98b7615dca0688f90ba50e5639f8394a287190c2e991318a5a12f43f2512385fa1b8c38e504f8a6e413a890c5c52999446617c9554a22f14f438d92570c8544561c18f2ca2270c940fe84029e5b1e7c79650f38a6e65443214f93873e55e4b404d89afc63e4c6c450ef8ea61de2469c7ab0bfe234c95750e986ee54ac1d150e7acb20cfc1e8952ca1c705942ea50d782225bfa869c4772a25431e0f494d8a18309b4ab550bf88ee55ca08ec5ff023942e636f871aa16f14b432c50b58a3a098a859c16327e1364e3aa8d92a0e31e9c2fe95c68fa71f4c7f747d78f521f5a833d3af0ada195a831c123032d417e22c845f009e415281ec233117527565ee816513a93ca628e8f289a7f5d7426880c90c6234fa803c70124653e4e28e95d5251a03c41314f8f8cda) (ReplayFast.packedGroup 6 0x4b1655b8b6b16ca05943ad899928ce17fc5ab4a4d885a29347edd50f169529362168ed31fb64a1c2e892c502ca2932978c9970bfe15a45aa85371fbd2936216950f16ce265c2ff88f916a90e3e9f4838f207212f45268b2b166a2ccc5948b2f0d7a4bc43ad98af16614bc62bb94670ba649dc596860925cf1c1c3ce9066a4ef519c8c28b2c949b0e3c81c98af071e29340538ed5014e4b9c2bb84bd253210b4435950f16aa1e7493b85d29edf10b47b752e796ca2d7c1b693809fa3543c5aa438fa7d20e3a7b7d50f15690e3e1c78fd1014e2aac7e884591ede29327e8c6730e021b6a7b7c0a725323b542168f6f250e3b4c96283911fa21e3436d92d98cc61a02962cab9156a1d6ca33862515614a6600b80a7167a2d845ae875b28ce2d4c8bdc62526624612555cb35279e2cc22b6c0a716c24f3c5ae438fa53215b41c7498da7022d921c7d007014e26345958b3515562ca45978b310aee1d6c332917b18f60e3c67e517ba2f6519c596498da00e2634526cb4916722d345a597332a1d263680380a708b226348038a4d1dab2d0c9e78b3e949b10b468392870ef21e1c369866326b526360538b3d16c22d7c5ae875b131a1dcc68c8d070f221364c59498da2f6519c5a9456d85260eac4c6856d0f324cfc8038ed516562aaca9e8a4c9dab3b545a48b39169a10b49624ed59daa4b64556953d149d4b6621692c5156e54f452c52c5aa1e2ad48e08a569dab2acca9e8a548adb263414983ab0ada3b5294fc42d2a1d3b565958aab02ca0e5a2b6c4591daa1d0c36987010e0e029c68c8d0709ba13646218d1f01ce15b276ad17b0ef21e2c3c49233014e4a7c053856908b24a1c4a792c5155a2d0459d81650a6e3b52962c42d16be2d74a9b8b52a53f2d2459c8b4b2e664e02943cfe71fb61744769498d85de11644c682ab0452089c3c687012ce61d44943498d931a4a663a887990ef1263622c898d0e861b4c3c68701250f029c68c8c7b1a4e341c2e88b492e662ce24c6c2a107560a4c3bc879d0f121b4c919874b0cf2029c94c9287131e26544c68f5d132d4a6694c91c115662ab45578ab12e1e2ae294cca5b296e5fb2943c021250d438600b985702fe13342b9855f2256361c15386d69ff3005cc2b818124e613341ce83610dae47742af808d28713fb6151961d0a1d3c1e36883a69de7115c9d985a29dcb02949b9804d0d213a066ca839d30ad36d629491729b2b133423786d70ce6470a4d2d273294a1d244d24d5f82225e7a4d2c5f7099a11bcc3d85ec929f2d0cb9b8b6092971e6c94c4945802e5e2c4d2802a927f57d44fa49398e9e24ce00b8fec9263005c3109331120924b6c858b4292131c04bcc49058c424bc2480c0172e8923c62fb877891db005c11f97190cf25e3a475c679307d239e04796fe91c31c043c748dda74a2ad246cc5f525cd2346310879d0cb522f614982b8913b18bc2d8429f802e528c950829f2f1521eebd981b88f9f0f741f381e925fa1e944c7437383a2067c1024295887e378a032cdcd035204d409c81032141018e1ce818680c300e4159821501021f3c14a4021802e04b4bbc401f8f4e56ea00bc01700ca00840318061113a197c3f383ed07f236d44a040178042005c1c393dc802f4ff40328021002e007c09a806300c221ec3f388bd07e60dca460c2e1294d22f6010806300c21f9c1f9882680cb0194030889d051d22c63d48732913b0e0c010488d8f564382325c53921790dce6b28d3111d903062fa92d8817f357c74081551de502f63d390ee816b430c3de97f680cf173c26a402180ce0194031931306e602fc05a894500424fb4947893e80434ff448085c30b7a24fc9778020816b4fa449f80b50b86227205ad3e9016a230405e81e703d222342ff933a817b4fa405a864b11d6018403384b9287e4fa405a806700c2192c47584b71272018c00f80171e26209c64688d9125a112cca98136816b24fc03080670c9623ac25c84b71272230406080bd016a0084106856f03e217242238f1311b224b21b9c0bf0c962304033806106e64f9c9f488eb127e12e4468852d004207c494f489da7fa24021b9c0bf0ed20dcc46e894486e70dcc4689563251e170c9fe88e086e7008405f806700c60dcc952893e817f4fb444e88e70c96230405f80b500c601844788933116224240f8802111a20cb47fc8d9491630184033864b11e212e4296869300ca24c4145822d048e22c445e894b11a24ff448248bd8dd21f8c4a793df117924c617c831d1296236439049099266199403088c100ca2424aa7828a921324cc03080670c9623c425b84212e7523b603180611aca34f40a78d32913b239c46080c1016a019c031806111da12dc25c84470a5a24242b789311dca4c2ca12862529a2253cb22889c9dcb23b4484806100ce12e425b8447016a0304977856e92634bbc4a5490991da019c03084b70896239c4688769120b02f405a820d004223040338065121207c42de890491db239c9f6956291cf1d6ca1788e72a7623b2473c75b0eca239c46885c90041239e3ad87650b8623846c9864b017a02d403380650042239c10685c9120b3b9478386991e2523b6325806700c223b449884b708964b0c48248dd80ce0194a2248d98d7a1ac449f48d581360b3a468c56127fd23363a6835a918b17ec32b48c1a726008446093f511ba))) (q (ReplayFast.packedGroup 6 0x24c41c7493f802e3a84c404905920a3c7c1c7490596be2cf41c78b2f120a2bbc49f8b53261643ca482cb2f16c22414b5b8a54920b2d7c4828b53261607c4b7c490596be18843ce890511c2029a482c9050dba5b1c4c6cb1513ed24c62f98930927f18849ca48dd885a4a0ca33463d871e13e63179394871f0e3c3b4898c872b6544871438fa22a0e3c4c6879b09f22ce45568b3d168618f44f896c1149e508c4c78b2d02ca4e94851860907560e542ea463d871e263427c8aad15d243ac4c7863d1fa22cec59c81650f36532c04491ef0ef118f659c8165168657ecbe296ad167d13e64c6838f11ba353c49f844909f22d245a78aeb168e4cec4c844f98aee47cc27c8af512fa2bc487144f99d6e2d644cd863d125a13e452d4eb78aee4e8c99886f11d6e1824a8085d3132e12f4c46533193262d54b5690e2a3e71e6c4ca816521161824378878e927f47cc6a7838f131a1e6ca11893f16922d3c52889f32bee2d1a49fc38f131a1e6ca1188dd23e6353c49f94b730265b04985d4d316a524fe985879b284624fc52d96c113f524fe2bb940d08424e8c998970f127d4cc63cd942314a6295cb569142a6172d84afd919b16b947ce6a788dd131a0e3c99891f321d64c2c5a78a51168e56844c8530b88924c2a8f7c01724061e6c3788dc70f1e0c740f187310abe13ac97c91eea1d7005c3cd9027063a4ddc3a186f11b8e54e414e873121d61e3a985c57726ba1814985535d8aee50342c9842102224c2c962c09b2ebe06dc25e9660a3e74cc43cd834923e62d3c5758b47258a16ec99dc1ed0c8a18249d193a5169547ce22484f98aee1e6ca1184f915ea266c5ac81651b66503429684210bb247cc92644f98f36508c27c897d02ca422c578c609274a4e8c57844f98aee1e6ca11940d08424e8c27c852d2676438c6d98609274a2d5299dc993132e5ab432144f98f36508c99d816521c6176430484bd274a13e4abd8b54a6771e6c4cb86f73002428a998cb6116a616ec58a8a552b424a244ca81110c0a026c18e81b705964c5e0b18293220522de33988b6a627244c3b2530ba61653c44cd90130ece19fc2c8530b8aee296c4b090e30c124e8c9d28a5691bb0e3c4c68ab3157223745514d4f871e3f444c649738b864eb246ecaaf1fa2353c55888dd2e1e28d246ec79b284625cc0f686450c124e8c46e4fd18ab63f424c6d3e913193f6e1198eec931b26347ed8b41167a2d0c0b48a4f0d7a486cc5c89f09fb726347ed98ab014d445600b83c722294bc655986bd156d3f6e4c68fdb25e22dac0b48a5b243627eca46823329621c045b352f1931a3f6c0b492f1169a553452c52f1915249da962ca51284626427edc98d071e2d845af948d0dba1c047ed875b16b926361c7898d16822ba459e8b430d7a4b144f896c70dba4bc411691ff0466293a978d00d0d060a4c33186d4a58b2d0c35e8b15149e524ca8f8089289211228f9c07d097a13e282fc58f069d3f9e04d82cc956b4a0c3b14a4d8c12438a4c6c38f149a2ad45a68b4f1fce2d2c38086bd131a548448d498da8ce26327f3c75b26b92ad655a98c1014d3b4e57986bd15e92ad62bb838f149a2ad4769905f16ce19cc80387010daa12f414985d30c121e5c1d583930e7a4dbc7f3505f8aee47cc5798af10e02417c94cd691292547ce2bb91f320be49dca998766a4ef1124a49505f802e517c3ce85fd0f221e3c1eb83d90c125cc42e984bd20be13da8f9c0170dba1c04384870716ca5b1c38d89f90a5a2c5452b83312e1e53845aa89970f3a18949d44ed3956a4e0445d8421045a50bc5b58af51da646145ac9349045a0444c588a5b046624b44fd94152ebe235407995749fcf15dc197833114b63f9c3ce835d16b204449a44fe78f1e508c30490e313353b4e36e96c70e3a27ec17c88d5059e266c03e8b1502ca49e452d4ab5956e2ae435e8ed3156a1c0493b94929da7005c3ad87611a9e17f47699276949b2d245598fe716ba1c045268017200e131c25e87010ce61b542bb856d0ba6164ca06816302ca18240888421132a1e5c30283d925f25a340d94fe796be2d8498b875b1fce29343b04fe796c21d6c36e8fdba8ce1c6c5a9852d1fa317f490a4ed585de08a47ed987491d747bc47597fa965b50bc59f438f96560e3a526d4d314992cae378879b2ae61cac00b879123be1e3a526d18516a50dfeca8908a82d3005c1bf416782ce05a485e438fa7d22aac1c7498da30a2d1a2b6c7010ce6243c922438f871e058c053856d16562cd45948b310eb6263484594670c122cb42ff94c6931b1d6c8f9456d814e3b541c780a708b215b4526898c9e074e349ad498d885a2632526d0af085a058c52685e3021a3f9c0c597832f6661c4a3f8f031fbe18fc7e84a4daa1e2d2c84586090b610e3e9f4838f149a1c0480387492072569293bd1851a9d2aaec579039200d29360538a4d155547ce00b946724ee2cb4769c625266129360538ed5071e029c22c8ed30eea15b42168a4d1fb75e6c2f091f29da70e3c0538575253210b44c6950f0b22170c5b3438f9da60e3c7b7c77506553b4e1c787771da619cc38090070e9e40e4af34ed3814e2aac053838f1daa029c22c930b097a40e4989842d1da63dbc7ed8b4c9edf4b142168f6f02ca543c9785313969215dcc9085d2a617029c22c856d085a29367698a4d169a) (q (ReplayFast.packedGroup 6 0x534c0f48b1511e5519e4ca9467298e2d4aa78c5fb0f3a15ec96f98550c4255a2a73d8911b5d534ea498ab922af5f5452d48f3a926455a411cb5716d6421ccaa876707562964b6e80a683df0e34a4988f311de2d640f48db3213a421c0f783e70a62073c16b8822a98f531cae953dd84464f744ca54c78e3236caa4ec30d063603227dac7010f2d3b7605d80c5040939ee31980c89afb180c96f859f0afe21ea6accd7d1ab23b740aa8e7a9f43174489f4e179f6a385670b84db09b2385270bcfa109be385a7dace191f6a13747d1487b90f606da111d11504450f26314862b079243ea111d49d0445529e3399618a93b0034a1fc6030eaa15e495b859d025204bc19f91892719446688c941484474fa4111542587ae1c32111d3ff001a088ca12943f2846527478883310c06552aa51c6bd0b922d5aa4ecb5315de07c45a98b6129171724b8e543f801a15e4a12800d2e5e0444a4e800d27fe5094a1f876714a717248a38a52a87f5094006860316c2522c52a5157a88227ea111c00d0c061d5495b85790b5e16c4094812f0b3a10348d58fd522ae088c97f879706d250faa4ecab9220a296aa45d6372a3d51a648a95c511a9519e3b38b60a7eb4fd452d5431851a50c4144543f851a0a24024943181d601caa12d2470019508e9788ab8a7ff487400653fd88424b629fac23313f54fb60ed9684a7cf0c94103400da22a00328a9c32522a54f7e1018660a7bb266ca4989988c7b17fc31e53b381ca028a00bc0172f4d4ebe00b949ca753005ca7353a5802e5f6a895c01722554e8e00b978aa727005cbca538d802e522a7eac0171fa94e2e00b95c6a18b005c8624955802e2552846c01721194dd600b93aea29b005c8a64d3f802e34fa85ac0172169234e00b88d29e5b005c7964e6b802e39aa7c9c0171f25362600b8d889b4b005c6d25151802e45421b0c01706c1186600b86189d57005c755483b802e20ea708c0171c21375600b8dd48cef005c33b536f802e51a274ec0171d390f6e00b83da9b0f005c6c34011802e0042866c01721993a4600b8e90a6bb005cc1042f3802e0bca131c01704c54cee00b99228227005c0895331802e5e1a993c017328545f600b917c90a7005c4295325802e541a985c0173209454e00b9152a5f3005cc4052e7802e60ba95fc017310d4a6600b988aa507005cb47527f802e4afa93dc01731f949de00b98d6861f005c1875249802e5f22920c0172fad48de00b97d8a43f005cc0b51f3802e6062497c017125d47be00b97cc9b1b005c6c651df802e5ea28e5c017239538de00b8e36a3bb005cbd143bd802e0ef28d5c0172edd0cee00b833aa2f7005cb98516b802e49228acc0172ec143ee00b90faa287005caab513d802e5c62879c0172d0143ae00b9682a033005c9ba5015802e4e2a7e8c01722793b4e00b93249d6f005c97c4e05802e4c9a191c0170645353e00b924096cb005c93d4b47802e48da59cc01723552cce00b91dc965f005c8ef4aad802e45aa4f8c01722b10c5e00b83168193005c064498d802e4062015c0170055165600b9014871f5c74acb400d802e0e3c00686f12e690b963cd86f1054623ac3c7400d801a0b949f48b3d168249dc5a142e5801a0b945748595131d15b608c951e85cb15b400b800d16822cf45a186bd071e1e744c68a4f31724e3c4f8822d155a409c04d88d50e8e0b34172831b2e724f3c0648ea1167d2ab62ff8d4e931b17fc3ce8757204e353a2b6c56d071d00369f4800c925b17f447cc01722f516560f497d08adb1e64b9e400d9c0a23e42b68595001a38141c7898d16d62d64224899b03da2ab452d892d20c64cdc0b18b4f15cf17dca404aad83da0ce4a2089fb13eb0a8cad5498d801a0e3c4c689992cb2058c08d9958931b23e4702927691f32bbc5b0800d132a38145a995a114aa07b45af944113191656702800d0b2a2ab40068e050b2a23e45b58b3513362d6429b8ae691f349dc59c4595a6162d1a006c00d0c0a17fc47c859516d62cd44a78b592a1e21aca4d8b668b2b00342ff8449001a18142ff88f9071e5a74a49836d281a2d32006ce050b2a00342b6caf325322bd2006c5951c0a15b45978b6b16b211241c7969d169e15dc4fa800d14b52cbe70284490b2a38142b6949316ae0e3cb4e8b4d0aee503421091432746182475b8b648b2b38141c7856d2d3a2d845af930b169215dc5a9838f281a10848a195351da515b6702838f2d3a23e45978b6b166a253c5ac8b4f0a6e15dca8797a516ce01f42ca81112a8a15b2597c449071e5a74a498b3316ae2d3446e970f014e29641e896dc91f30e3cb4e8b6116be4c2c5a98b2f16920e3ca9a88f91da72d743048eb78e025472702c79d2e7a0e3a6a7d1850c4a4b9a5a3cb5f15de2d4c4ca9641165d27d62c88593084204444fa965713f5003619c9423001a27ec1808593022251041ae81e7045a572c0a1400d813600341518e05295e24cc3c492668c7b005c3ce974c871f0e3c4a593e90c792ceeadf8396965b487c2f649f5922a49fca0a4991802e026c48a94152ebe605c0db463d871e3c7c31e490586022c544fa463d8c7a24141c7899116822d0c35e893108921d9a4c8c90513222ab45968b6b16730db4a9996a2965b0e3c93b8b35129e2d644358537097a60744cd8ae7889236ca556cae715ea3b4c46e8aec9323) (ReplayFast.packedGroup 6 0x28d233bc6770d6e0d2c58e8ad5151e4414088811f286a2eba58ed8c116392e3e0948016963b19dc36185c920264a3c2e48a95163a07c4b7a96f9176a475c5c750138ebe508c51a996d15dd19de80986b70ced404e35b875f12fa029c5478b170b9207c4b5b8baf23ae5be45c84c2d8c06105cad6497d8d861d7c9a592a5146925660388c2c882f453495b434b92b20d2c5f18a3b0d6e2f8420b897c933f0eec1c195f892fb2a1435b8be104da0cfc4be8d69274215e423b8813261a16cca88952b2cb21f624bed95513750d2e1a589c712b24ce44be8a91082f0e0420b439591da439a1a5c9590d6e0e544e2919107021b0c4ca86b7138a46441c1898512ce172480994290696267a8c8d5f907a24a944e5439592b21adc1ca8381162a105c8c8816924254646a498a24872b256435b83950cef0eec1c191152bf2484a1cac6b7072a25f4547439592b21b0c1ca826d067e19dc1e8837d07a20cfc0a381492906548a1cac75f072a295233bd72d03da0f9c38c86472b5a11dc3049510882f41841268b150eae0cfc13683792322240433b84170d55267e4b3834f110a17240f891d72df2267aa49d64b162d522e19b838124da0dd2a35c14722794ffe9478bfaa7bb0cdcc14947901fa0de2966c3c5019125663af8959014e28ec96686c3146a4f74947537ba2b24e4a966d8c116be4b345fd4a3b96a61b0c5f1495994764dec4ac934b0d6e484e9528bf692b328ec9ff946b26f6256490998271a8a60a411f812b0b2a25e6499915a92b3524ca458979139626149fa8958a9272b5c58c8bfb29b6271aa3cd13d304d51ae9ff875528f22c5490986b7292651ac4e254938d6e524c54797d515a9524e3aa946b8ce609b4239946aa8f34ffc9bd875f14761eb4a3c86b729164d2c4e2548b8d6e4d2c5fb8b1729b62b52a3ccad716322fec1d896d9312e2f3aa35c319070660dc8d890c4a7ff28ec9bd93ff26961adc3af8bf710ca4a3a9ffcbfb25562ec29fac30122114dee5f186b717c24d2e136867326d928ee88a934b14762afc99c86b7162e2714b258a24a6732fcc951c75b254528ee9a58a3b26721adc3af98c123ae2c5c4e28b9103da1724b7c5339962a484e56b89c72faa2a4251dd34b147652340b4870124261adc99c8baea427271c5d895a1152128ee9a58a3b157e484c3af86b7162e271443294c6a4272ec4ade8bf2957f484c81298c4947728ec4d38abf162a5f54538534b97c61adcc608be094772c543af8a3b267226eca938a84a67322149a552fd8ab62354bb6941500aa65ea978c58326dd427e101909ea58b03fc09b515789960ee27bfcf7f1f7d451e269850ea1fb0ef494149918c0a264277fc67327413b5637792ca9d8b15dc0b293389d631874b584ded8f4e156c2fe86609b47376c9714b778136658259dc31930b253d2578c7ab21f9234e10088d302392bb630292c494a7170cc814a3583de2d8c5bb8b6c93271c0c38280c8920b3ac46d181511dfd11ae19f81dd0745088e3cd86f10446371a0f7c1ef08d61e6c19548d98782371a411c3c1272a5234c63893a8f9f2d1c735446b801a37b40f74395a7ba65521c7c111258d00360f7800d072a4ffc235838f15ea2d643e7937b14b51f8618f819c8f9f07a43aa83390af20f8c1d596752fd10e3e235839527fe07bc3e78aed03d617241c747cfa7fe0e540f781e90f9e0e540f493ff03de1e6c5a993dd28d511ae1ca846b1572455c1ca93ff08d62d6457a81e9031a08240f7879b001a2c544fd88d924062ae40c68b4f02ca425c926811100fa34b41c0818722a21f8459d446b872a4ffc0f7846b120a208c5208aed12fb04642e49428920b0e5455988ebafaa2952411c1e90f9f1e6c1f183ab285e428c3c9948b16a911ae235839527fe07bc3e78aed03d6172457886448f9f07bc3cd846b072a4ffc0f483e3075650bc851879316aa18242e4909c88d70e540c693ff041207bc3cd800d15de07a41c08d2d11b22acc0c68b49030e0594762439583de4ffc1ca897d29a6264c3cd9472872b00340f7838b8c061d549f242239daa23aa0f7c00d03de0e2c3e78223001a0e545b5899908d6296408c99552a3e4874a5143958f9e07bc006882308d60e5452d811906a6486c9fa43958d7a1d8c39a87370d021084b088a35072a24149a286092cb6175251ac56d14a1241635e8aa31469208e3e78223001a266ca6a921d29a61d9a3e7c223132a2d842358a5503de0464caa951f220a4f74ba192f088d705a40f7d3e9120a4fa43e7822327fe4bf40f78b6b16ae172441141ef844600343e793ff25fa451c3bd846b03de294ca51984b26f63c42529c57914a6296c5ac937b823242241a79517299511ae3e78339044600349ff914725fa1d543bd81ef0af21d3ca3c80a72946612c0f6944113f611ac123937b26dd51e633186810d06108411692c726f6519e0998932a5fb451c10494d525fa534c789514796be4f74a334aa38af2451a3e7c7cf1546088ca498a4128f24412a49d6e50f9e24165798aef001a2bd490e8aed11e71724a4947cfa7d2088c9ff82090f9e2dacba38b571332172477d838132aa29623e7d3ff04460034479857927ba534c3e78ab903d251044fd8b1522ad1f3ea51858b0ec61cd4340842114a6172448287cea9a7266c2e48992a7bb2d842e48b5291e74ffc111946727ba)))) (q (q (ReplayFast.packedGroup 6 0x2a6c1c098411b91250e58f86b3075a1d644de8bed0b9258644a1995513a126f65f685c9177657bc54d838126a25e7a3acc3ad067e2d5435993ff163e4a94588928f10aa58648eb8b85128626f49d5875907562a1ca57838120c22c54149822d2b6e287a4a1c5790c064adc84a812912651d6608c93ab2a32656229cc43b23550eb635993ff163e0eb45688b1117da0ec494788550af24eac4de86030b3e04440989105150d0eb65aa86b327fe2c7c9bb92a516462b7c2e481f10d664ffc58f8b2312860e641a5871123ae15e45ca83e30c9219143ac83af075a14b428385390c122a6c97990e51d3a0e041328f50814b4bcc05253778d662c7c42a928f177657bccaf8a9a96d30c74151937696ab2c7c35986c116aa4a945b454938be61de2a45c3bb2e4550a600c80a0a7ff0d2ca1493ff064e1ea43998383064e1ea4a41d0b5080550a6b91834aa84715e490390330b5d4ffe965834aa7bf07dc1ff422984521b5a9eec0b7017618da979c44d25e612ea9d2c7550b2a4cc299cc44d097601142d252f3808a16826d1cda303694b0e2a88565019149b61eb80c8a473012c1675213879a0f3c064514d8e9a0dc42db51078266484a20bc603082d37ee27b8dfb09f5154e2a980c8a1cf48e42d05095aff2167a7b5c7a707c20be439945678f4e41cc2b387329e231e9c758c55b29d239ac6f64be98eea1cb25dbd1d108ba4cd25a6c7490b561aaa58fc34b163b09b4cbc4b199faa168a579c0552d49189e31386310fb12b6e0f487e0946b0c748a4497383c603221a5c75f06961acc35e8a35014e25cc5798b1f0706234c58c8bb72572474499a811108764ce4ba98135069e363c1988ada96331af4359838311a627342c585c332aa5d4c19b8d75028e4eb4758857717a92bce35986bd15e62edc90e92b923a24cd460081110876456458c89cd275665641d583b102c60e8c56d4b19a3a2520c95c4af38d661af457985c316322732579c6bd0d6617fc47c9559180125ce3af8a35014e0d2c35e86b317d22bcc1c189730b922edc2bc8b1d139a07accaa9753304e351411f971d1d392c763019841256e5884ba9497386961acc35e8a350ebe2bcc1c18be90b1616ec58e89cd2b42046cba98337162a60a46ba80271b1e03fc4b9859727ba15dc216902517aa3b6c5c84b1d946a0d2c35986bd17d216ec5798b1d2ea6636c19b98271a8a60a4c1d811111da4cdc5ea4b1daa9a3bdc5ea971715b52bce35986bd17d22c7c5798bb70b9207c458e89cd0412655477d83812ea52c7630192b7022204c4a14975295e71af43598af317d12c663b2811b27312bce2dd95ef32be5d4a51aca350ebe0d2c3608b190d7a09b41c1899f269619d4a1193dd1e223bdc5a092b923a245345a44a53887600aa51ac75f06961b0458c86bd04da19d49a58a3515e655645a08579257247448a6933502224564a0294d503d23dac5a681850d821d7c84b8a5328452c661a586c12696528c1a586c10ebe2c7256bc98d27be032256ac98d09752a4607f8188944f57849f54995a72a14a4a4648eb867e0eeca9695b88eb357d4322864907ce0f8c0e7850729710d2e3af834b0eb223ac0538995138e2b545fd90e70bf615e490392b723a210ec8ac8a2716320e0c99c8135004a051c74e83770c124252513c9c722b204440f4910701fe04ac54894d915ae4acc3f08a26a20f271c0f4813500560994a4550e797e61d6c9618bb095ab48744988bb129fa2f3a4cac34b0ebe23ac053875917e617fc4ca9493176126562e195fa91d71d641a5934b16be23ac2e593ff138e09b43af921d23ee0f1c58c81e929164bca475c26d0eb20d2c873914d15222ec408f91071dee2f3cba08ad68eb30d2c3af899511d6029c3ac926d0bf6481c95b91d108762b5499cc12b28f12b56088818d0d6e2a3c09a834f1b1e0cc456a526d8d6e22a49368bf6a12b0eac84a526daab22eba3acc6b711d60d2c4ca8b1703d24ce45fb875925862ebc2fd92b7022265640b1926ca67307a435b921d23ee24c45d783d1179a046c84b8ad4a4db536456a833f14a749b41d148eb932a1b0c3af934b04da19d45298aef0706267c9ee88eb28452d268ac8f650269294e3af934b04da19d41a586c3146a26540c681e914a615e495c91d1266a50148ac8f6b030a5104a6c89f725662aca529c6c30ebe28d43ac8a530ec927160a393a4932b265435b834b0ebe029c4e28b49179a17fc99c8baf2927481c95b91d10876520e094938ca6735534883995d151d2d2635b861d12624c34a6e8bf708e24a3c2e18baf14ab47449c6499586961b0c9a5899504da439c52a914d3206553477b8b492e822aca8a6c6750eaa15e495c91d1229a4cc2986c61d2b294aae21c84f6a42704ac01551918406404e1c1832507f53b5e1dd83fe97c70ba41758ed6947718ac4c646778c3e13442f4434b869619dc5f18a3b0d6e2f848738a85185a5adc5d24677869619dc8098757066e655c8ff8111167204c45d892ab220e2fec5e793c13039439ecab91ff04da19d459c41138a52044a809c67715220d2c2e495ef1762180cb92497da4be46aa33bc34b0cee0cdc3ab86b732ae2c548ff8111167204c44be8a25175e2154809816917ee1d642c185930aee607c5e686090bf24f042f45013adda2c5a4bec26d0ce919de33b86b7222a25f49094b1da51e) (q (ReplayFast.packedGroup 6 0x56e2a9ac027003a04daa99c0b90186081aa09c031005e000a6cdc64d2825365e6cd9533094a125c6cb55339b4212647d3509f8f56427a5cacb951b423f0c2468fb0aa47441c1ad552197e207ac4eb470d8a662e5a315c0f10add0fae3cf8ea10c561984bae83eb0e1949063cf8ea10c563cb49208660aa2f08b4a584d9b9f86366c24f8fa2aa0f14f4ab75501a2fa45649d054fd96ca376a97ac1ef14b91d869cc8760a4eb49d497a9104a9ab108427354d387563c02a63c0a3214952e630495fc91a317cc468489d8b022272325c4230c95273699b940d02222732a57d1510e61528e097812922f9446688c88d4a9070b5cc12547b8bfe23e273dc6351cf5516e08d811f12c138ae7158d4ea87f07bc5a253ffa5861cca9bbc75728b947ce06391f297c70b9c5f1446b879e11aa2a2c0df0a894bae2f992ea8013141c004535188fe4dda8eac0dd23a9287606e93508b33166450e406383b6018a107c55b041d4b4e2fc92d2a74b0ba4bbf44c98bee1322985c0bb261547e607891f896c707bc5b14b5d8cde2d72912c57d244937166e286d488d30244234511b804e516a760c02f22351bb606886ec9aeb0cdc6ba426180920982733c2d91d8121660e488589a7f160469f4ddd891a3772708c2f91ccd206e00d8e108157070c05540098386002206dc0db10354dde252990ea6df1e9c39551d58a0a47529a8c1c3313d4cce0789844867b5ddc19e96cb0b8a2812967c05308c14b265b281b2a57f053475e52bb8b024dba952c337070209b41bc8757028e5bdc89e50d3849a014c1af43d5a20e44f41af43d387aa0f4c064470b88ee12dc25880710ade1c2c28d90d2a4930e1c3a6857f0afa24028f3c44d0876441c2ca947a9803028c3b34bfb81461d8a319d1e70c664922576c2010bfe5d64bdd49cd88422bb24a3c603329d1ace5fd86b318010b161628946927f24fc35b98988e1b080c38680c8938f160430e95c2927f273435989c6906304440604435802a20c421a462b8a9e158c924893f0c561c344c652a380661a54bfa52898876481a362c67f0d8949de23b92bea48f05e401551fb82fe44d42f6874d1c1d44d60bf85eea1cb03248fd86350b6124be3cd98a7125e5fa2859c5610c4a480c8c291f70ace098c32c508390aa1acc6b44fab8b862ed27b5c5c317753c46aed8a729d570d64126823f1aed0d661ac835f025a0cea1aec02106b935de010833b06b5077e0f181df0b691bee28a8d768d5b1bec3564e6b97d22014a4187329c2b4b0c39749d188a227421a5c34b059137c621396de9b9359c40a24d9981c60b2a571d2b913562eda4eac9d515c5357e335963a814b0b140524b959b32366c2498faa971704e40014b858f4e44d25c1c42717151be637c847b0d592dce175828896bb11043454b55812613ea59fc30f2ef92cf608483769673013402881b8966300ac8be96d69647215435b8af8963f0a441b3828a9633009c2c290f693db110c4f64b0f88962c3a4e8c603259e1a4409489d09623112c96496650d212c3e3d286910afa15fc5604b0185e24c7a57fc38306322232051caf701452be62e185c917512bde3a9866d24d647c44cb94d12c262b049ae8e9108220cfcc1e4acfa84e2b06b0982510055295e2c281470b65287608197ae930b1d949478984940f02e4063856e93f311049bd49ed8cd6115c9d249dfa666420c2b749d1af7e1d4c3458749163126f62bc9404934f1d4c6ce445da40e17d422e85b0932f1d4c3369770930f40648be868a930b1ce43ad834d1535259e37987cc88bb078cb7143ad9d56111c74f85571b1a12ec14182771ec90d2ead982ca814b473c39740a3814602941a58d2d24ee18942b340a381460eb4052845d06951d6621d938c88bb1d54a2e43ad814a028c1a593ff075a15e48e892b9266a3c44c32845d026a104c8ad43ad8bf61e9c2b098672eba3b748a8914881470d2c05280a30eb24ffc052834b014628d41d68f11130a15844c38967066e0e047b583ab12860dda4c2caff130a27b457b85c3023601fc2c98577033642cc5824967910a04e400189672d6e269c503807f16e5259e4ef8966930f4dccbe084ba875b0d2c05280a3075a1d662ff85610f4e4aec7358656875b0eb4359834b014a028c51a8b1f1e221d641c08987177626a45048b7503d201fc9d583b11582357c0ce4987963e1acc1a580a5146a3c44aac89d1145a2e540f4811b274d1d663598e030eb226a45398adb14111d662e19288875b1acc9ff8b1f1602261c9ff8b1f0d660d2c0528f1115f2170c08d95928147028c1d686bb16c6556459e43ad963e028c5fb8b5d2a8e2eba051c6c1163e1acc59f834b014a1e9c05185ff2d6e4cfc52b40a38d822c7c3598b3f069602943d389972d6e295c1c08b1513f23c4422c8b31085a4dfcada852d097a1ccc19480a31c2902961a58b2b075a26f458880a5248e2a14301943f256e558456740a5875a2c443ac86bb16a64ffc58789bd041226ec0f4857923ae2e0c5918a8507022c5450e807f1be245140524b23937607a45f394d9159e0cfc4dd811923ae2e0c0cb816325664e9c50e4b11a5461d6256fc31d28b1289e51392b095a3093411f8b390cf24e4a4dec3ad1ad257ec3ac4943828e35d23acc3ad163e2f842e483ad163e4a3c5fb43ada7fe2c7c35983ad0eb22fb42e489bd1286) (ReplayFast.packedGroup 6 0x403c2cb90d30b7a4d6c5c3435b8eae0cdc3d7838127420d6c33d91068b2f165cad590d3201d250e90e83810c4a0cdc8488d751286040c2d851b9a3722e5aa40c6d90da61c2498f4dd18d66566a09fc5810c5e52046e8813f03b61b2c3cb55c3941a2de403f89acab7f40a439555bda6064e9a742ce8513dd56ae50095ab145556ee50095ab941a4a7c5144e8593122bec74293a6ab4b061c0ed81dd0f251d9658a8764aadb00ac6ea956c9c7765040258db0820f00cc08349799c7a38ea3b2c765163a25e2acbd597026d25e68ff838112f251ae126823f066e1d5c9c983790cf251aa4bcd1ff04e609a4126823f0eca0cdc1c0875712f25e7c9c9893301fe0e8c1d383cf0d9a1cbc9618e6a92f31d5c8ff824d066e08fc4bc9393070224ccacbd0910eae0cdc9c9867902d244f26d5cd870da90d8601584d306c125e63b287571af21bfc378879b1b8e0f64395912b044504ce095813312f11d961c0876523fe08fc12683371b56009ca914765866e0e043ab8765120309b433991b12dee24021ebc3d72b2d1d960518c010eca4f3c8528f6aa27b0064081814721ee3a741bb89552f711d9619b875723fe1ebc600823f049a0cdc3ab9393227a1d240a385b10c4a21543ad8764ab2f09a41ba46b38eea1aca6dec5291f110e5683083370eae0e524a5c6df2d8d0d7e2038dbc86b70d7c11f835a84471e6c378894b04461e3aacac27f2ae5455e0999157220d564e3778812a51b4a3474281f113814bc62c0992e8b2f4cdc2cb842d16fd4a96116858c9d0b4a344c44b23a54a4bc23b2c76516461d8a6b1c07f0571351e6b1815d02a6351a6b1cd6302aa3a127adc6731eb555ee3d68b65036955a60668dd6a91f49848d086d29faf437481b922e9be352741454d8197662f44be789c89a770264015414b9b02052c69d46b7a4c2479c01486b68d77402c7eb86bb1be14926024902d2bbe01ca7fad48f24913fc69e0802a970705f42fc858709a617ba1b6c36d17052ebe5d795690d7a63c25d7cbaf176a1b7c5d8458d8b2e16342c84eab9d56370e33c8dc304a53f6605c80bb0e1d1ade33c86b6865b0bac1964fd78d761b045d744959fae587c24a8fdf09123f627ebcff52fc63f742458fd6892b12542418ff0a1a72eac5de853716f1402e80590d3176555a6c748bbcaa8b1b64aa286d2a1a7109c2158b8ca01710a42158b78919b402cab4435b86b61d2c3a68757119a434cc1e55758be6566aa9bc28109750e1e1c3962ca91f170c42a85c915f2429c5d6528d83d607a45895249a54a583c8539318a3cf11f497f9261018e08a278ecfa50ce61bbc78e5157887e455c8f246b7aef61b4a123c0270bea134c746416982d2091a359c7570c5e523c9d1994709a61b2c19d874e870f1acc35b86bd17ed0d561559546848f60a41c3824711a635148ff8355070e091c84f87ab23ce250c94683c5078603244c692490bfa188c9605249870e479c6ba8d45048e1eac8ff835512864a341e183c5131a427c064824f22da49228f3c24723fe08fc8f3547982ba3bf236dc51f0db54a361fe827306f5492623a84b0a3cf35142fd91e724921672123d829304e351412383872baa0f1494687a9064e635410383c3047e049c1aa875700424b0c74884710961091ec13823f049a091c09383550eae365649993928c6f18243c242478c6e54dc1234637b04e093411f8d450256091cadc9479249210ec2ce81a71d39094e26586d8848f609c1aa824d049e091c11f8d45070e094c6ba8943004e16144aa837906ee0aac13b83c50cbe081c07885b12dc612ec6ca846087ab148436b4253b04e093411f8d450af2094c8349575078a0f5474e85f50c6d55d61c3982706aa55d411f880507a955d6139991c84a704ac11f838704a6100c3ba83d484a73514126823f050200ac21d825292f315e44bc552197ca16f45d94d779aee52c49a4cbd117ca4d245d954cda05240e425852a5977216f45f5522b89a248aa944d2a525114bc64e78bb92f9e2f5a95fcbff17b63014a7f8beea54b429c5c995b7139d4a264eb9521274e2e628dcc42d177944fe9fc8bfc87ab0e1c6a2812b25120f526bbcbd7266e2ee21acc9d3177a2f6ca668bee84a711c425b424386b2090c1298d7690db46844364b8397062ec2784d335081a2eda73bca290d7e28ba71cc4cb2391351671c83370eae3514c13823f272639ae33c874921ee24ca734c7a91cd538e695298269c63137489f4dbd806a37726d5c933274136a60198dd69b3739dc95f8dbc8cdf19bc97f448d9e1e12347844d819c72055c0a88e309a6f21b48dc849d893a36ac253849b094236a2326cd810c9a34dc6cd4e5f8ce636e673492f1005536b63e68f888fbf08943ef8e5e893b36ac6d6849d092a36e26d6cdad09463f7aab7d7550b8228326dbc02708bd36ae6d58db7092e12646de4db79b6e127c801556996d62cd429b8b58aac71ea45f48403216a0ff20a5c14b1aa1434e869840f2a45556628184db0981552eaa58d7eaa470ceca9148cd919a1682aabc60109f955367a881551d3138667679127019a38627d9d54d0d2e1a647d9554d9e961a547ab554b9e9612347a7554780ba1b52aa2c2f105553f8e49986d49e273c4c6de81511d7936ae7f18fdd094a36aaa9dc05308bd462e81b918aaa733c646fe82b31e8554dec148d45258a))) (q (ReplayFast.packedGroup 6 0x28c55a951f08420444963838f814642944b7400da4d6257c1c783bf01461c2c0068ab50ec61084b08921d155658443ad8969150e29f4963811132c90036051875f156a10a400687630eb64d2c51e495392a6547a385c77b156a1d8c21092410eb639ac9da95930e150efe05190a5156a10a41df934b25e925c685292c515690e3e4b8895f0146429455a8763084210a43ad897f071e547a4bfca4b14822e249c4497192be25c40518ab5085a290c4bf910492e328cc4b880a30ad94e26523921d0e154dae2e79038a69b0a4cbb34b898256292c8cd8a46943f0eacb1c495f938663044af926b143e270c0518383078e523436e95d5279e2e2250fc9c33182270c90d80a3180217244af934d317250bc50f534d92be04ac9e78a86950b172454249c3814642944af8c01025617244e1856d15194c361c18d88a2bf10a4b02866322bd4a3e33286df0d3d3c0e852934c9bef08cc03f8df695c748b489c84b29397488c930930c92bf22a44af8383304e49ac4e589bd15c5272e05189ca92bf257c1c198271e0626f62fd87ab266a26f48e892b7087604d401280fd2ada25543118ad69e07257cc13926b15c5257e45483830146609c4af8319251e257e4af8f02a51f0a4491682ce939742944e54f03a14a29e47818a6a94e34a3c90e8a9e92bf62e4852951f141e048c4af4761910a547c53885c30ec14d364b7951e8407080c1314bf385ea2fca920c67d2481091e2bd8246a4071e9c90142538cf2094a14ac57d0529059e03b8166a59317ecaa8445d8af211728d3c5ff25913fe609591a69d0307249b54bf38a4e4d3237dc2e30df520a606e882888d318142344823a17e508a31ac8232b71189e31a862680cb012c03249a59ff23a044d249a3831a268a130c43b04c1085e06b821697c317d4a7392de97132f845f98da717114d86a598792951f1d8c3ad8a8ea6b70a4ca074e3b854665047168e3b0032007406093490e9655f495953498a1e5d2c26a5327a80e1f5c83480e320294b162168a78a57f1d549b052898546499cac289932a8d49260f5819c9cd729942168a729397272c54a80a3176a3eac7355241885a10a4a1f4467b106119a901c5610be652428ffc57b266145fe0a385852dc5457e9b3917f121f1b744874f6384ca3d8a4b3c66d0db2259cc0151578da617843cb513d8e92528cc4751018f56440222bc3272291110e22b84432a01441e3018019025e21ea576d42915d943de10085ff2711434ebb2947c9b7336e4015874d08f216da795c579256e42547955061a57247442bc8f2b935643dc09a4aed840217fc5768f2a967f1eac1e3948d132a26cc59f88a69e5b0f1c7964ff58f3e485a7f8c44f087a477a755c2a923553a1607582ce9cd7048c3b04b2d899a505c2fb850f1f1214a40628b2c9b8b0a8c6e24e2db282013c6d84dd583ba03226e8c4cd282e3e247ec8d818a3a44926bbc7a7292535d62e585c3168926be2e189ae9ae717cc2f54d2d96f201fc506401f8dde007a591d803256a0aac06387cc962b023caa04ad5a58612ea568c767279e215237bc6f72d69253e26380c8834f0e8c0d3879292033764b5546118bf205ec30848a78e121c1c06442c5809a0b123b2cb870b7a2de2279c293097a4722188c0b906220bbc1a582cb09e61cc21f5c3eb24810f5e4c68660871313342fb98570bda1d243c3941687031d24369435997ca27240f68b1a849b01fc5bf423f8aaa40a2099cbab085a2e1a095c12b066e1d5c1c0890082570e243ab8133067247fc11f824d272604acc1d8932825704cc1ac91ff049a08fc3ab833927260e048488dd5045a04444538b1502561d948ab89330cf251ac962814712aa09cc1d383a330ae0a4c36886cd07560f3c1eb912b0e5d0f5eb4c82bb00fa0e5495f8ff51aed0e568bd905486b347fc126838106720f44b2c8395020a0dda0b4c2a32afd04de04884fc826704cc1c08b151d5604aa099c359066e0e040b49957026647fc1268e2d2a6a44f409b435982560d641c0833707ae34b4901879b0de244aca5748eda78213f21acc12b1e3e23b4453812b0eca1d5c8ff822d28920d621ecc0c91cf60f648af48ed8eca229c19b812b23ae48748ff93a103de029c11686630d0627245fc824f17c90ee67f883b886b30d6447694b1164523b6a908d80911f0be4acc47afa4920a2a127c5c72a0d04ae0958757066e655c56891fe825704ac19c8381129e41841268757047e4e4c127979f0222223c116876502d251ac476867904e6060499393f1074e0eac14986cd0da242c43ba8be906565a6494487ae929f0e040959061049e18bc126823f06721d5c47681811ba11ebe4e98b972b7a28ba127d65102560e043d7833920c208fcbcf824d0eae4e4c499814706ee0f3c33c9523049e4b3cabf86cd28d609cc13b82a702d2253c3038e6b0ef238543d6494f8cf22b5482947af870204ac830823f2f3e09346ea83392afe1d5c3d7874f2a461b3496291850746181c3bc878b2ad904fea02898c825704accab8381027e38b48ff824d2b2d04ae19b9957274204aca334943a016253a359cd7317f9088e132826906a904fe58a8757044604fa2cbc07101e90d6e1ec80c8827f229cb7289430eca0d6ccab811102d20cdc1c087571c5a3a142cb96bd23fe35d409f824d01fe1aca2cbc35926922c8cadd86b10cca) (q (ReplayFast.packedGroup 6 0x3e22830d4cf213e44e4a6b4b3d967a1d3a76bd8ff0191043e1a1810e9a5b19b4a80869094c30eac1d889cba5622b72126d53508f21dc445494af20c24cbc09c867714c2272c1264a619336273c4e989d713421ae436f9366849b09347728002849b34b45308577049a2862530ced700fe298459a4ed793f629862e093ac8cef17f43a9939c88f31eac100888d222611e476b831322a619dc3118a6122f64e5aae0c421045a1a42adec96d265e01fc92455bba586539aaced1f124d6265c21e8ac0aa6b584c3a9866d2a6a5672ad5d6132f862d74015559dac2649ac4cb979326ba47c2accc66d2a8d3a362fb84cd1d19565e02695eaab231b343679784a26315dca0686430ba6108489852d1a5a24ad2abfd0f72719554622a8690a95f19acb34826d0d56149c8d894af22a546c6136866b0ea646c43559835158210348f855498c1a190aaa0c51f21194f669c294270cd61d4413693d9236210345605535867e548e345868d00aa4e4aa83c259308e581a050c01b004a028409d9590aa035a9c1aa54f39c6e13ea8a3c679228e05a2a73cd870e55534e5dc8123139d52e6506812312b952ce11996ee9c871d341a08343212a167c29c81349c7b000c71e82b51c8552be1e2814906f51b6e339899301921b6c3574dab867e0c74b7f925d25660a8c04783cf294a36aa473c33f24ba630c95983cd294a4a2418d88e6a94b19e40bc8933218a02546d852e78232257276aced508ae522c35b832725ce1eac8c883fb1b0e523439882690c9e5daaa51c165150152460b288aa9fbb11244a184590e1a15a47ee4f6586863d922cbc0930b2d37762058ddc9b0302ec2638d81045136b65d581eb135926fe1e280c5018604ac3879491063220144df81d32f8e5eb43698dad09aa26ac2d15491818a030c387822909aa00a433c8354a91b03246c3959d04514f9e3ba880527ce0ffaa3ed3df0a713dee1a08f7aa8d7180c09796cf311d519e26387e4a7bf04bc226988ea03f264cb4a46778f5619da4dec12b137a4ae48e8901f026919de44684790cee454a23cc3c527bd08ae1a0826520ba4a6c115441f8ce611e4265841e937b234c4de9060883f10fc20f49a58d6a2692229c2952356114c09785a4a03f0d0c07e901ea8cb2a743588a98934b14f485c44c5898a2692a24c33f24b9414e33c9052a87f2e642168bc0919b1dd41ff470d919a2fbc3868b6a9ef708f47bd46778bfe160433b542984661a0aa11c05104b1505e73d9394a80f15542fe84f7106e12f403e85d3297206729fec44d258d4fee36e92329ec70cfc7b1539b93261b52701c96f12d6429c701410f8b0a043a9c4c58300554bd63a39026a5cf07ec4df52c58e9a4252938c02f309d49b63008253087e132c16184fca4b30c6484f87ab0bfa155492984030cae5d741e186231076353c82a4e9d81924cec31184751d3a54443a693928a7314e497350a1a142552430d523f8d9e1cba8d4d62913b643de21f84cb0fc9435e33d86d4a047117ca9d97009f271e6c92c4e6b8c0a025ca794dbd85423f9a6dac259043646a25c4cdbd0da52dee265802a96eb08f41248b8f21892d5615196ff04a638149414a6ba21e47f21c4c38914d52a160bc8fe294d72a143a48a6a871318141c4927115090e260be838884875d7c2658242928b17e4a6e89448873132c21c86792db52bc62e196968ab3156484c4683a7361a0a576c4c70a3a1f92555c5951271044e3cf83c12e7259dc9a281130f212a8e33d86790022477c551805328a12a8e33d86790e9618141d080110da213f2542c4cd2ea129d62e185c914dd253e36a86d3054e253a535c605099a505ca52817d23f636d2468d38703150f2618c8201023a2bc44688e8f0791299688290d71155130e42084c293b7276c8ef4a61a1ee2bb40c54a5f84660ada1e9c2a31b620264049825321e64a0cac283d3114e131c36b4a4b85266312521c32f147b08b41df47258546094cbf0925d074a1c947c944c5899a17dc2c084c5216249cc0ee8a3d09f6024c0648d8727f528f639193fb225528ce04c845e93b70aa494149bb8aea46f24d4c6f12b8126962fb84cd11e21d143a185e9247e505c0ee86f51b0e44ac5aa499d8f56408c3d2497f899a143c7f687491349080ea3287d7280e1bcc101496988424b1a3b0d1b7308d0036095800d24d61d844b480a32a3e046405194b5137525c6a69871a92d31d84051800d24d62a143b347618ec24ae4088921d12c649ac00694c715291d86051926b001a1d824b1c0a32a3d257e3ce86299366229c3c787910c5249b22b6d33527fa4e82006c12b001a257c2b680a31546028ca5a8a6092bf00342b694c701462a8c90e8a6a8adb04ac4b1800d01462ad44af856d14be556c5304963801a531c0518ab512be258ca8f812316f650bc9da8b7492c729aca1793b514c9257e4b1899d2ca6547a1dfd25d034f5764a2c400d82560efc0518ab50842257c00683d1067e481c9638775034d257e4af80a3317200341df83d1067e4974051895292bf00341df80a312be2ad42168a4307a2028c6e38a7512d23c8c9db8a6e92d30be4180945913b50efe006833f01460efc4bf90a50ec61d6c77f8a9a877f028c4b880a31e0500361df800d01462ad4216896912ff028c55149698146547ca178119318226a21dfc3bf00191c2e3399330877f) (ReplayFast.packedGroup 6 0x267ca45893b054e0a4cc9383bb210a0ffc3b98775099e1b4c36e939f224a4ecc4e186eb145e218438f46eb82561bac7cb894f00fe25b452f926b1391253e5cc860d2d7a2dfa375c9c11ac62e1a267c7490bd223aa171c2e322510fe615a886085c74824adc833f222a1bac3d5946112761b3c3688383054e649c1dd9085071a0fe41fd921f03424e84171856b1a9a3cbc267877d1e663e0415a8e1c899f3cdc7c282b51c410b8e7e48f7f1f8a0b8c7ce43f9ab7205e449d82a9067e05d48a984cf0056147c1538325219a522c36786eb0f561b444a783f92e2e48243ba899f210a49ac8be804f00924ef40dc517d87064e848be52098dd61dd449d82a9324e56e4894817926ba48241fc8b3923e23742904c93b055256e4894817926ba5c5c37587ab0ee61b441c1833f133e522c15383bb210a0fec90f93a127265b5c735825122fb5334224969ea2530cfc1c183bb06ee1bac3b9893b0da20cfcadc96bd2a5533b613996a88dd724ec3678383054e56e41dd83ff07fa487c192883b0dd60e0c1dd83ff2b720e340d1877919e233b46748ce119de1c4c17146eb87760e0c1ff95b907fa07448a984d10a3e24ec153832510765602171c2e30a2a44a43be86ea87b70f6c87fc1fd01912db6076868c877300ac8c483b896af5c0404b859909f92adea1c839527b926665ab812b14b2266455b92f722fa2db45a0d26b03dd26668be8b6d03de26649354b3187a25964b2a81792aa20aa487f4999a2fa2db45a089992caa086cb2c8179067e07bc1288753166145f6b2890a516d543fe8be969b23bd2d0687f8b572ca22dac0c68b411c5b00341168b5fa0221d8a5abd65101462daa5a0ce2d16be19b4b1d965116d62d04ad08b570bfa028cb288b6b168256845ab90a511f22db271cc66d29de1d4c4bf82a324ce143c71c928321e664cc9599585202e1c2a716d6510cfa07bc5b594c716d93716336802305461a446e2846f1c5947862de9472a1ff04ac52c507d823207ac84b5019845a49aa750c3852bf127b63a989ed241937ae9878daf9bd60ada6b7cea1136650940644b538c4215ec96f94f12aea4a846d74b37a646296a56acb6f15ea0ec455c494585464782326c257048a00aa246c48d1add18463a590ff2f5915ae578960e875b038cad942c585aa3f820efcb5303e22bba0a1c1b9036a03fc9e840ed8ad603b42ab8e6b075a3742076c1df1ba2011c02a856b3086077c6e88051009a0b1410d856b054e03b43d4814303623b2c0ba83db25861bcc39541438f5207dc0fe95ba81db077c1628143067e0a9c6e8804700aa15acbb180ed0746074456a40ed83be374402680510ad619340768e050eea4ffa0a1c2c5054e077c6e88051009a15ac0a181b102ea4b0c9ff832929cd0b169f181df1ba2014410d82ab01861e9c05c87a9009a08340a141df8ea651742b5821b23e20b142548611054e3fc40ef92c291a3054c0aa8d6e8c230b14c4a856b043647c480c8055128e4f8cbc987750f5240ac4a2861123f25ec2162c56b23e2086c1628ff12642564439742c58ad6086c765907d058a1bcc468877531ca484a468d1f1203219b43a9976512010b16395872f0eea1ea416281b503aa3da2326c21b1d9624022b5c56b0bfe1e9c9f190ef1ba2007402a8051009a2ce4969820f03fe07e432646ff96de35d459b464d8f4e4af4a578d8724d115ae3b4821b0256193415593e30172030c06397130dfe1dd42b58f8f1ba2611ca54801911a23762326c7690c9a46ee59581448c9b0a9ca67812b0ed2086c1168dd1308e508ca54801d008e4b2c3ba86030c99261697f92090e55193696994af16566234095898501760314a7391bb0c99261696994af16566234095847d0c9b1934224898512862d844fd8b6723d2296a965c21b025652a4a1192d31ba2011c00e8769308e0a9ca67822d167237640f381d11d96371ca8092cb0dde4bfc3e985a5089226145a78b6f25c22d62965c1d10e5e4b2c7b45501a052460491b86d30e9247caa67c7690c0a533c8958dc902ea53b66ec8dd0a99f39ac7c98f8f1ba152be36795bea7c7086c15593213091374610d812b04b12cb62fb8b2d1ba14f26959874b0a1d4d3639e934d1dd549060be93e10e8e0e9a8f4c23323d148eeae882b6a3d71d4c810512f859e47ac9f15041a18a23526b6ca8b0b7a29da6b2c5a920b91eee26f90410f75351e06895789a6700c491d4d3181be42ac89782ad09ae5f02275c4eb0ef1209e4138d651a6235b40ac8d3c9a6335946988d32920b351c4824b45853a0b3259bcb45166e50345a84b3783de2d8c9208b369b37366c0a7815b1aa136de00c8db6a7834f0426a53ad8b2a16825a4c9ab16914e7e28e870e9c930e0c7248e5301be0f0c1ee880100060a249cf931f0422597c722539f9c92394c72c80df0e323834427881d0616618c156907d1c892216442896f273e25aa9cbcf831e6a46347b34ed190e6100e3ba8402876f3e7c7b38e59076e3b42357c8710d5d4d9e012801904b13c5e0538f9f1f065d241488fcb1f86368416b80d7204a565c0e7850700b23d9c9b4807921593bd6945910d05953bc67788f0f1e2e1c5c77a46718ce24d9c3d24d9987da3662338c671048a1a3a9b3c74929da1652830c9ab279136666cc834a93f341841258e9f167609943a9866d29ae53bc4fc51138a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ac29c40dd86320c9c0d180dd0af2475c126915308ea16bc114c9030a4208a2126c5790706068cc9289be81bb421418c83270256093406e8223878a0524111424d871e4cba06ed15308ea140419283830406081c095813903460c64842832708fe38d4727824d07564f9c91581871c660b8c72980dd239a3914155902506820dd2171c1871c660be429682f313e2396c1c3872113a909360958383040604e48a984751c9e1404192820708fe068c726824d165e4334a818e571ca2060c20598091c6620d42e884c2849b0e0c0958139040638d418c9085064e394c1268c011b5a164c39f834f15422a748538a98849b04ac1ee856b1a9a1904a63898315162eacae48be484070e0c09581a305c60f1c1e183c50ee2080c1938325063242ec8a984790c460ffc4de8139049a10e41fc898d0cb1093617183c50256080c192915307fe0e0c18c8479064e0f0c1e387ab0346567412691eb2b324c844e1420385c60f0c1e38383034622344de8203076e19b4ace91b113f2551c33b931f1a590ede101812b070622344de81390ee20b8c1e283c3078e1eac1db8f7b1132427c06483ff087231441fc903708ea496474e8ae329890ede17183c507860edc06483fd07ff19cc136901e87fb068c1c187ab05c60eac1e383c3078a04ac44689bd04060edc1fe80c90a021dc409c863908720fe423f898d07fe409472482868873221499743ff8c4611d4a88954687fb0324311812b02721dc498f83fd1c060fe44c6935f08ea12c42fe85af082266221fec26d0db50ede1c1909e84070b8c1e283c307060edc101909f0aa50ede1c181a305c60f141e187ab213e5232171d19107060b8c1db81fb07fa55acbe385b304d2147c06443fd828e0edc0fd83830f56494c76a82e302564abc4de813911521dc48c881a307fa0c4c8a9883b0a3e131c29188b70872003499783ff1cb638fc6c68aa1146208cc5fe443984e64c84ca4954687ff04ac1c192af137a04e43b887ab24a6093499783f9814e39621dbc3830f560ffa111c383034655acbd690c104450b8e1c187ab24a6068c171874d0e8e1d2cc1e42e382560e0c95789bd02721eac9298ed5244622a43b8919103460f741bb8375215e05241368269204a03248e4862305c60fec40282291b023b5c9cf8dff1e2e029c7be931b272d0b8e134826d0ee204ac13d82e3014e396469a8a37076d0b8e4c6882283470eec1c182e303464abc91188ea83470b8c4cf948b12760a9c15495b907764214257817503460fe457b80a7228610e4008935887f312bc0d186052b7205e40c682e307060cfc88a899f291624ec15382a907760f741fc83fd07f61dcc0d084fb09fa4e7c74885dc87f312bc0d1860505c60e0c19f812b12760aa41dd8cef24162a8c9c98b570e9d068e842833f077624ecadc992705520a9ca45899f222a0e0c17184af02f2068c80983fb07fe1dcc3ba817501920fe41dd8383067e0ddcb54986b1b4251e47e343f987f24e7c55685192a221b4a1fcc3f923e2029c5c88e172656010c23a84b487f343240dc80531b29068eadc84af02f25c5c0c682e307060cfc88a899f291604ac49d82a705520a4cc9383bb210a07f40cf81a103465aa49d484cf07f22bdc1c38b91014e4adc23a86eb308e205446085af2b16160c8ef48c1ab1624cc5c4481582564e7c818902d2f1a0a446a68d6d05f2297ca9046eb9c2e4e7c8188f612cda1bac26e8e130efa3882375cf990efa3ef21fcc6eb11820ff43b983f9000e09dc6cb8e17102a11d459a43f99f86387c7c183f91e69230613d8fc30e1a208e23a84b88dd74e7c2b4851908fe2054375827b1f76387c98e8fb12ad2368240ac27304ee3eec70f931d1f063ec46d080d11bad133e49d82a72b7212bc09581a32e2e4454842948b05c6267cc9380a3099e4e7c818856910464ad44608766899f028c1c18fc3067e12bc49d90850776522c4cf838305c656e40cf81a1054e07f49d483770146205436693a1099d230653a8d693172353240ad2b5102a14ac23a85ab2d3e5cbc20c48158b525cbc26746eb87ba17767cf8fcf1c3e3e0c40a8f34899f33b45b88fc6895f4454a4582e30706267c095893b054e0aa4c9395b9077612bc1fd88050bba1bac4e180a311824ad43698259308e508c267802d008e23ac5a385cf1f763f0c72c8fa71f8e12742c793c691830e0c1fd81d1118133b67dd84db1c3d1bae1dd8383095e0fecadc81d1222a522c4cf86eb11833f6410346eba10a649c88a8383077612bc1fd88050bba37fca45812b05c6267c49d82a70da65eb4267904d0c122d1c6768e1724220a422eec2e3070644544cf948b12760a9cc9385dd0da6133c4758b472872038c89245dda73e3f6489244afa22a4214a4582e30706267c095893b054e0aa4c9386eb118217742578f2f11d512be7dc93b31c3a33b4b3684db1f824e7c8198569256a3f347d784af308e3f2c6cf92a31e6533b65c98b9727f22e622eec33f070656e41dd8e0f2a5a454c2ee922a91831bac19282e307060cfc88a899f291624ec15399272b720eec0518ced1c1e240c4f891530a4a54b42ee91252766270c13982811eaa2e546d08fcf1f62230470f4ced81460e0c7e546eb870633b4adc98c90dd53cbe1718383222a267ca4585f7099e2cb24a7d4b913c51bae304832505f20b8c1c1833f222a) (q (ReplayFast.packedGroup 6 0x4c3c51584b50eaa2ee4a3b85772c060224a8544b5858e2b74ca98c03096a0a8ca2c8eeb2e7518a622d8b210bfe0b1c56e80bd17fe4c3c0118a2a8bc7116c59085e317fe4c3c515862387c60f840f382f9122a599446a45e3869217fc26087a721de409c8f28bf517725d3cc6983528bbb17fc28fc51f07c5154e3ba808f322a35ea261c7e3045a0f848e082f92fcd0b1e16383ab02562a643f1822d3056188a23cd56127762452163c5531806116c59084c30f221e745f58479139e18a4149908707220b1a23cc5531806130c3c8879d17d61e5c304877508b62c846e38bff08f204ac54c8331071a1f8c1a7822d022251a45c9853726c6191c0f381b30372178c03e972f09ce163c5dc44c38aa6300c6e38bff0bba18a423c855318061c2438386dd08b62c840958a9906621f8c881834f045a058c0889469234e2e4c5f585371b4e130c38f86cd05f21a341678bf500fa19fc273462982562a6419889cf2206058c0b28bd729c20d3c5dc8111032617d42bd80c10bde615c21084bd09ca2e4a2eec2930bba04ac54c92f70c4711e422d95af16411776149855318061b746e38bff08f204ac54c8391058e1f8c261822d17d60b343ce808f0c51130e23c812b15321f8c1168fe705922e4c17c96cc858f116c590847902562a644e784c317d61f8cae9822d05f20b1a261c553098511e609584788b074d4c9874567a0321f8a2a9c3ff0fc6116c59083b1238208b42a982f905260abc1648a2a8aa7116c8848b208a3f079c53244c189820eaca24851e8a430c74c9544c3a3ee300a260c7a723b2147c26187a709821e34a8d44c18dba300c31b851f1b260eb439384c08a3f364c56e851f28ba4ddc54c8bb931a6441228fcd931772273c1ff952715b9130e3d384c317721d5443b44c3946a2d9c26189cf0b1604ac54c81230a3e04e4629451f82461e9ca498d9d17ae2e4c213950a899f597434044c38bfe130c51a8dc8898728d45b3945d0eaa0c7467e92fd08b21aec67944c18a5a15842ad8bb916ce2e4c21384e700fa5bfa25cc2a32b310d860c08360896b108499a9476895f1834a82890f0efd11e654c87e32e9e2bdc5fa445b87fe116c0d1910515b9116e22d811130526344a1a8bb888cb634495c8bb888b704ac54c81a315ba0cc4be989ce88af0594b7d43ff82562a621fec86d09390eb60958457075a11e41ff83fd08b64e14337868a88b71e9c32b94e90ebe17cc46281ef298e1bfa22bc7a70ace444425a8658875b11e422b865929d21e9c32b85ff07fe00341d683fd08ca17cc462863920f60154ab2845b0006103425780a31cde39cc26d85c3165112d637991690b6912be0018e751ce234e47368fe92826644a23cc7a70cae0ff42ff94e907fe003423288c508f2015469b4479a9d21e9c32b85ff07fe0034232849c88af1e9c46286570bfe0ff424a43ff87fe11e422b4495892a258408d8a4e892b516c08c898e88f31e9c399827f0ee11196140873288af0ff43d386570be617fc46294e908ca19f44a1845708f226845bf950d16f111e63d388c529d20ff4232867d12860ffc11686570bfe4cbc23c848d8e7657b223ccb4327061bbc5dc445788ca1e9c32b85f3118a53a45408a6914ee115c2bb95ec88cb0ffc3d386570bfe53a432c81e708ca2a4c4b68a6908ae4e9c12589e288af1e9c46284570cad11963d388c507fe195ca7184578bfe4cba1ffc3fd07fe1a443469427234254421ffd2ef0f4e195c2ff94e90cb210e418e8dff07fa231422c85f312860ffc81c8139265e39947318e610fbe128459a44398f4e1cca1ffc4950d22296c5b08b35133627ec4a18df687fb1e9c32b85ff0cb20ff48a48329064e12ec102905b04f60a140ea837a87fb1e9c32b85ff118a04e4a7483fd001a11fc8a482f907fe12e4034827b050a1dc49978e4f28ae390472b8e590a22084c34c91c687ff19643d386570bfe45241948327040a07540e988c5027212ac3f38279286e16c21fec7a70cae17fc46294e90cb2452483983fd050212e4206998908ae09fc10281d303aa5ef21fed53722910e3e55d87e314d10d8e2f2983e86ab0e14095836306aa09d493583b686c71da41ff838f06aa0e0c13c827d04b604ac54c8aa10eba0ff4549866506c611e421c872f09721b7423286a0887304ac2968561151610e4304860d17c22a0223cc57927be099429c4439949254244b6436382560d5454c838f15421d741ff827906c62e142ab8a8b0e5e1b74095877f0c12183478d8a8086c704ac1aa838f15420e0c52483ff04f229a48a48a8b06c665b451f436382560d5453b827507062a643ae8a4904f251644f183630dba1cbc296928486c704ac3c0877f0756183454083632e5656f21ffc35504ea04ac1c28a5b24d657721c7c38f07fb09d4935438f86aa04ac1c793e9076f5194549438f84f255ca1aac0a305c609d4095836724d62a3ca17812b296a47dc54342e38256531c54d826f8eb62fea126ce3d12f108ae246822b0926122c6b5422b9e0a12946b34229a0ae09ba111c40b09810376389854281430c94a0b959d01ba088c8a9847504560c6419381a3014208a418c81a300360c9ca8883548143088c1928d3f0346080c8bf818b22a60c641938383025604ec49982290b5e1d143a6939304ca0dd485d91750141088e18c8327044508ae3aa857927be) (ReplayFast.packedGroup 6 0x215c37380088dc715147a280ef1dbe070c37f8f4f0a0e1f7c06580bb0dc61b943dd8f490db6212c42d85410c2e135c2e787cc8db71f7c86c8de48d473b7c7ab80750dfe3d3c3ef88290e263d522a2c07500be1bfc7a785070fbe032c05d8caf05b21c5c2a28829109621244238edf0f821f2443382db230e03a408381cd1e8e3b246bf88051d3200bc7a681050dd6135c26f8f49314641749ae44bf81ca038414741079afe041c78c40639ea6223c0318f4d097e37f407286a2897f3d4c44780631e9a12fc6bf80eb0d473d1416c82d30e0e3d5a25fc6ff1e9e141c25f8f4501de21da25fc7df0fce212c23ec7c123f9018e37f8f4f0a0e208c42588490f8221043e480631e8a03bc0758884844321b46bf40638fbe1bfc7a78caf05ae0b641698f471eae3d0c1108dfd09b6248478c821b00c63d2402a91fd1afe03a423e86db1dbd018e25f91bf0b9e17440c680631d9111f605d840d095600ac23e86a32ec908867a186ff1e9e32bc07080e31afe3b7c7aa8e7f02ae3d7c78c8e4105860882411c7df0dfe3d3c065854109b637f407288231e89223e3c48dfd111b038407188859afe21de76f886d82ba3d423f3c7df0dfe208c7a747898dfe3d3c7a985070fbe032c03a87e71d32016c0e687888fcf1bfc7a78f530a0e1f7c06580bb01721f9c76f80e91d8635fc7a2802f00da1f1441bc851104738347aa481582b63902402cd7f005e1bfc7a785070fbe644a3f3cf53038601d437f8f4f0a0e1f7c06587e70f13219c7f988470b9e150426b84db0f111f9e0f387df0dfe01646bf80710cb223923efc6ff1e9e3d442508f548e4b39043928f4c8f1340e47a6473b8b5a3d2a392c18d03223b2407f943c8e0f1b3c7a146ff81e65eda375c08501060ac40c693291e851b6e0678e408d77317c3bc46a18d625b1a33bc0a3317119be98b81b68c6f05f4c29405780de015a310c17b0b12615a2c6c09708aa13f22bfd15906e915f60118e38898353e445643ff83da0f9c4479514858f0ffc14a80bd29a60b1c4e7862117710b1e05e89cf052a2ee42c682c715ba2fd4260812b1532534ca5d8421085651dc5b3883700fa18a40cd445b87560b960b188ac852b0b1c56e858d052a0b9405e82a312fe58ac95c429588b62c8405e89cf17d60b1c56e858d05ca479414a87ad0c021d5484383ab0e490b9617284c197d6116c59080bd139e16341638add0973421c1d5944885cb163426085fb017a0a541638add1c760a8c17284b90cda02e4bce834a85cb08b42c68bf502562a64b8d857d0afe431214ad21d05ca0a545ff42e58c6e1d542c682c715ba4f9430082e4852b19bc5c9845b17d602f44e78b21058e2b7484383ab052a058ca65811128350a5614a860107464b14875466f88b62c8405e89cf17d607b431b82c715ba163426b8537210e191c1d586090af216bc81c8fec8c6f04ac2c6845b164202f44e782c715ba4b7c5a9811117d6532c314c16330a5163605e89cf145616345dc812b1532534cae48bf50c4352ecae094de8b1b16345fa9623145604ac54c845b1642188405e89cf172601fc0f4819c8c4302f408c89ce8b1b04ac54c974f096b0d341a9873d022225a434240bd858e2b7405e845b16420a7c5ff8a2b060212d45fa812b15325d3c52f83e105ff0a4c1d595f2817b02f404d82ff08b60b1c56e8b210546094c1658db105f201541f083ab250502f605e8b9305fe108431042ff85fe163405e8b930c430a7c5ff8beb058e2b742f1850f294a4f222f1c4bd10d50bfe0958a990bc60bfc5dc45e388b602f414f82c715ba485c3d6860507a649b45ba458d896a2fd4b339476896b0a7c5ff845b017a2fac1638add1642008c5158301096a600c36e858d2d9a2e4a2c6c4b530061b741638add004628ac14f8bff017a116c590966304a61eb43c49643250614b4a7244b585260b1c56e845b16420a7c5ff802314560c04232c66d24750a7e1ff8465053e300c22d80bd17d60b1c56e858d17ae183425a8a2b0c420a4c15380ed24d62fd411985e314be1b7417c8be90e5e0d4c19f92c3022205d4b434621896a28ac14f8c03017a2fac2c68bd70c1a184c5fa82330bc61b7436b834d097a5892309cf8f1d0d178e11990110efd16361638add02fa1634c298a2a8b1b02f41638add071205f42fc82ad0b1a2fd4935822d292e24022c6c45b16420a7c60182c715ba08cc53085e288cb0ffc25a8a2b053e05145fa84652e422ee225ac2c71b562b72232c29f028a2fd45b380bd17d60b1c56e85b9085604ac23292a515bd1196ba7858c85ff02f4b7a8bea853f0b1c6bc8adc817b0ffc1638add017a0eac22d8b21096a300c19f83a10746058c1da83b3053e2f5c1a486210baa176430982ff17ea119480c835288cb044423246218e7e15dc1a7944717710bfe22d8b2105260d241638add127a0e641518a2b2e9e297c972834d06a60bfc01b873d06660cd485e84090d0912d69a980bc853f0eac16389ca817b116c59085ff058e2b7425a8bd702fa02f45ff930f14560f8c0f393eb1bb6044414f834f0e7218243108783180502f625a8bd70bfe0b1c56e845b1642130405e8a2b17ea08cc2f1c3e303ce525c9f544b588b62c841a485e3172618a45fa83e303ce12d45ff84c12e9e0d3439e868528ee10a4c338b66896b116c59085e3172618a45fa83e105f2))) (q (ReplayFast.packedGroup 6 0x44ec3ff882f033e518c21b8e410026047c11d40ad80c63b7c0e8812b084200040c682070c724b242a094c910963904417811b086d02167aa812b1bfa137c21080d30a5a018c76f80011e8a0a2438c80851d920744056854310921f248df818d040e081496487ab29921ccc4b58e40815b14b40318edf0002141428185071e963d347a9841506c621d427f40858e32137c06980631dbe000404287b52296151c2a18f4d1eae18e4280850704c63d4c7a3883b2a660bc40c6816b1e85021626f803b01a6212c424882f0f9246fc042818d03260ab41588e411e8604e46e8858b0cfa10da031c063019d02ae140932b1e323d0c020867f042a10d2031c0631c8205647a8406390da35fc000804501fa04ac03993d1026a018c05596512cce10ec7aa80a3185a15fc14a8b331f6502ae4368d7f00020114039812b01fa4f4409a8063015616642d740ab81fa21b46bf8045025604d4b3393d080c712acb334009825604ea000c063015a3b7c0008dfd01c235fc004818d02ae390419b804b169100260008dfd01ca3d140598f53015a3b7c37f8f4f0c7e141c3ef8009106e1fea004c0011bfa06f40728f4501663d4c0568edf0dfe3d3c0318a1d07be0dbc7a3400181663d4c0568edf0dfe3d3c31f85070fbe032c03a818f0a822124423884d0f921fe40048a1d0106000401c802f01563c646bf82811e8a0bec0434009832a39040568edf001202dc0c681910309063e37f8f4f09be063c7a441958dfe3d3c0598f53015a3b7c31f85070fbe032c01b819508ce3d240c797110105063e00486ff1e9e02ec26b84db0f9a3d32056c0ad1c8203a409ecd7f0203056c7a840ad801202cc7a98dcf1d92072403180ad043a02dc05c80bb1a9e37f403a80e91afe00bc0778f450dfe3d3c0598f530a0e1f7c8fe8e190f7e0b5c16c82d30f923d1c7ab8f4307360aac36782ad30723d32056c0b7017202ec6a78dfd00ea03a46bf802f01de3d1437f8f4f01663d4c28387df1e3247f470c82b50f7e0b6416987c91eae3d0cc1c86cf1e9900262e78009015a3b240c78dfd0322064c76f8e4101d203bc0808051050d040603185cf001202b4764818f1bfa064c7208101016651bc09e418f8166018c3a685cf015a51bc2f88ec9001206340718edf031e3904080804b330e134c19d40ad8012063403180b702160cfc0c14009801202cc2a2400984423b7c074835f1bfa02cc7a985a9015a1e244028f4b00123d322d4c6ff1e9e1f7c0598f530a0e0d7c6fe82211dbe03a46bf861508fa216a110c06304423d1c1b780ce88cf137cb8891be844302cc7a986ff1e9e0d7c6fe8467143a0f7c7a280eb0441119e0598f5303861bfc7a7863f00ea141c3ef80cb0fee1fec42b88510c2e15043be84db1eae3d3436793090f12219c02f8f4a86bf1bfc7a780b31ea6141c03180e501c63d1476f863f038606f41b78f4707be28743fb88570c2906f607180e11ebd041e0de8f508167041c0748edf01663d2c2d680cf9ea2054c74c40b381663d240708dfd00761bfc7a784df11d220d442087c9019d041e0598f490dfe3d3c6bf810706be3d2a083c5ad2a9902ce37f8f4f016614147a585ad06f61bfc7a780b30a0a3d2c2d6810703eb55346bf40b38166018c0838d7f06de5532083c0630e9a012408385b3081a456209ec18d025604f2083c36f00c502ce03180bb01723d1c4468dfd01663b7c0748ed31afe3d1416b8f51020e071c76481bd82b6390419f9220820f35fc01780750fbe032c89340b39e8e21b46bf80491ea221b46bf80eb1e8a0b5c4468dfd00ea018c3ef86ff1e9e054c74c85ad1e96456402f840508cd018e0318dfd1ea202cc6bf80e302ba3b7a031c0b31afe3d4403186ff1e9e041c7a4954d28aa1cea083c1f50176018c05c81bd1dbe3b4c0598d7f1ea21bfc7a78caf2a9a056c72080fd0b5a16a48c48fd5020e3d2a0fac0630dfe3d3c26b84db09be3d347a4840f30f202cc6bf8f51195e55340ad8e4100a607d407e893283eb014c8ee41bd844202ce0598f4b1ea203a476f806302a616b474c40b381c237f403a80e91dbe03ac7a28f5100c61bfc7a780cb195e1b6c7a480490d46135c26d8f4d081e1784c3c83630b9e3b240c881bd016605b407b89388167141402f86410fea1fc43f5885101661fdc92b82fd03e91a8e37f8f4f0a0a03a476f8f5100c61f7c8ea884b1092436442087c9236a033e0708dfd01d23b7c0678e41019602dc04186a3031a06442e78185830a3b2236dc0e91dbe03846fe86ff1e9e137c8ea884b21b2602a083cf451e32041c88789208d47032c05b80cf0106492c39240dd8a120372031c0630a8b1bfc7a78f530c7e3b7c07480ef051d12fe77487ca80c73d4c0318f4b097e37f42a28edf01d200244028f4c801303a46bf802f00121bfc7a785070fbe468c0778f4501d235fc37f8f4f0a0e1f7c05d8caf09ae137c36786cb1e923d0c20787cd0d4620443e0810700aa4772351c2b105a6017c14b92e904223c649ae847d1a8e07240e68ec9020a3a622a2c07500be1bfc7a787df0a8a20a44368d7f01d63d1438c8f548a8b002437f8f4f0a0e1f7c4368d7f01d63d141698f430fce212c86c86cf30123d32004c6ff1e9e141c3ef80cb00123d3420584db1e7100267ab85451e8a03bc76f805f0fbe1bfc7a786a30dc641e442588470db6) (q (ReplayFast.packedGroup 6 0x428409c904d1c82053c74c400580c63b7c0008039013a001401d8d7f245a20042fe88750632082201dc005013a00e40318edf000200ec10385fd1ea2372c40a4005800202740318edf00760014102403b80c63b7c0ea81d306f50016657800100c63b7c04e800503f6514a002c09d00763d2c02f803900c63b7c0008207041206ec0e881d703aa0f747648f531e8e01dc002880123da0ab4a418f44800b00ec7a580631dbe000404e820703a63a640e88ec900ee07547a381bb20d20824a99850500be00e42968caf1afe552c06c814d1c823734854921909ae41ac3eb8f451cce0b5c7ab90db0e1e4364002409d8072018c76f81a91c8204f401c80631dbe06a472080b3013a3a640a78f50816700e49e5847f00c63b7c0d6803b195e482c7aa8edf1e96141402f80b281a7028c36340b39e8a06847648077035a1c6405983f11e8e071c16b8d30816732bc3bc409d80724f2c0318edf30c21dc431c81d3025611fc0d48e4103423b2401d8f4b0a0a14b47a893f11eaa12c404e883921b220b44258e0d1e8a02cc08f85c31502034c7ab962f1f661c4c14f8bfe81a747bc3ed8f53017b17447a640b38c7202cc2e6409d9e9660242368f4d0fe63eca01dc03900c63b7c000803b2796010c255812b1e923d440328e41029e163c74c809d034206b4a218ec901f202f4c3087710c723b240c68f550a5a00046579715242a11d42d585ad08e2496c8b48f530cae141c42c87a70ba23d34a669415254e2ebc7fc8b731ead02f601c80631dbe000401d93cb025601947208f51029e3a6404e81a11d9201dc255944303a63d242c78f5508fe080423a85ad22d2454c7a982d11e8a141c0e4863b0e3223f4698409d80864f2c916809d20b6496482640ad809606a49028d4520e900ee01c80631dbe04f4720804b035237346bf803b000207d40e9920520922674103403b8072018c76f8001195e00ec042c1011c8100ee6e681a909ea514c0e9954c807302b40fa80631dbe02f40ea8f4703ae3d4c0e88ec9018a02b474c805b010a00ec7a48dfd01a601d40008049050201cc7a88f5502563c6423f84ab029e3d2c06e8e41007204e4222946f0f9a3d3426d8fa0807300e4069818d247a01843838f4c817b02b4042852d017903767ab8fb30e261bea05ec0631dbe00041bd82e907da08147b4863d0002018c76f837b07da08140c68e9921760e347a8814f1c820dcc6c18ec8815b021401d8f491bfa018c76f8f65015a390401b80dd031a3d54051811b1c0a476c3b881851e9603842458267247a02f47a685231f6506163b88f550a5a149c23a8f511eae4dbc250871316d5046e6fe803b1e92021405680dd031a390401b8f6500c63b7c1ba834101c210342bf8f510092056c6bf40e19eaa00047a5848b247a3d3471b80491afe4c1c7d982eb0a4645a206ece4100c63b7c0e98001227608143b892b930524cbc059c0a31ea902b601d8f4900a63d940428dfd0a5a018c76f8001195e3d5405180ad00521044209840f081a456c7a68f4b20ea5ebc26d848b0ede14e421f8b34815b014c7b281d3005615fc17483ed23b604ac10283730b3218f494d91e2810b3d1401d8f491bfa034c03a80631dbe0004657812b010a0a3c0248f511eaa5d24144871909563d2c02f8505015a3a640a78e410b3202cc09a8139004a03fc439844b1d92541c0e282ad21560b5c7a381d528a502ce0318edf00763d247a8814f1c8212ac7a5850500be3d5438c812b1bfa32bc0c6819f1d9207143768f4304360984aaf80dd2d66135c81f80b281bb06ac09585990d1253443bc80ed01ba2be43b7931881bb19442d740cf841a2be48289318815b00ec7a4828f00025d247a28f550e320a240318edf1ea20124095852d195e074c0568e41019e1a2412094d10896261c08280dd01c2083482888b101cb2be498c40e1888e17fcb5540dd840e45244b540cf80c63b7c0e9803b1e920a3c000974909563d2c2828f451eaa1c641448049010a37f406980cf040e081431c83dd1c1a213c40e986306163d0c1568dd0819f32bc01d8f4902560a3c0009749051202b40c68dfd00763d240428f4500020a3c7aa87192e9212ac7a585051c8200dc05984d70512018c76f923d1e9a103ccc48873256d02ce06987d1010502b6255804901fa41d409d85990b5e35941304085800211fcba4403b8076125c7aa403b9bfa021405682f91afe016426f803b01a6018c76f80b30532468c3df87c50f8218e43e48851237e21bc2a1818d055a1c4489d93a503763d1c74a97ef056d02b60428d7f1e8a37f423e84df0f96210c425886f22960ac47ab8f430d9e3a8c7a640859bfa137c01d8085008e011478c8e411eaa19fc0568f451242513c3e580132fe102b626f803b00c63b7c05980ad105e10dc2c78f50815b137c06980631dbe1f2c42591bf0a8206340c98639101e3b22042cdfd09be00ec0698f55010a0a0478c867f015a3d5c38980dd109620bc43184370d92170c7a840ad80c63b7c7aa8085016637f41408f19015a3b2433f806909be00ec8f78f53019e1ffc417946310be004c7a682390d9e54e2067c4df01a61f2c42591bf0a82064c31d8160816714242838f5723de3d4a056c0631dbe00040e880ad0a021424a4e915122a60cb47ab40ad80c63b7c0e88f550cfe137c01d80d3015a119c8df86390f96) (ReplayFast.packedGroup 6 0x44aa0d2cfb31c9506560ca808c82ff1de43a383a0811b17dc2668edb1b7e370436c86d706c205fc3a486f51b0e44ac2f4808d156d065626685f70ef217dc3a291350bd206540d29438832b1d142fb85e9226a06540d2c54d0abe3f449d7872c832b1d14ba8897f0bee44b4892418f8be617a49399290830b4cbc5c54143a796050a0b5c5e7202d053e0f989270c9104f61258dc48207040c05190a50ec64cf454f411b8cda143c1228257068e134c01541038146040a083c5bb180104060518101020752d4544410182023bfc53885fb0b96390c4cc4101952e1d6c0808b0f2c362962080c75f152e1d6c056876281ef157484c40e1809603fc0d2813481bb08b405e4021aebe132c12183571b7a0082067c577139902f6302809b0cde3f9a059c029003a0962056d66b076d001e05e80b3019e04ac53780bd000e28143b48385175202b4bef826d174a3bb4116828905f25934c1840ad817a1da45d4812b14de0f740038a05174e02b4bad8ba4819f033c5d680bd0f320cac05e40cf800e281406e8afd019e0eac1d894491579037684280bc819f04ac53780bd019e0e141f0878105f21ce43ae834d174e08b4c1a40cf817a001c50286dd1d5250445d440bd9756028c3b187670eb62e9c9a58448800f001c57e80bd1756028c3b190a50eb62eb4c558ba6817b001c059d08515f9001e1ee80b3157a0cfc05e8751019e2ea4180812b070a29bc1f083ab1d420dd45d380ad174a19b459e926b000e47c2067c769017b2eac05190a5175a04ac53798b9174a02cc55e83d11b8e2ea43b196c70eb61b74b348ba6816702cc3f1822d046649ac5d240b3825629ba056cafd0d623bb41168233140a50bc5d580ad157a0cfc1df40adaeae4fa45d640abae16356a04ec5fd0bfe0032042c6332a7d018e293851d0961018601289c4807f02e41759132807743cc1d34039aaca2c8a004c5290191001607e80450011000600080631dbe00147a7803f1afe3d44aa681d3007200ec1069085089215e48f991812c4e54a201cc0631dbe00fc6bf954d1ea2056c72080fd03a600147a78001013a153c0428039033e484c0c1403980c23d140318edf007e35fcaa681d3000a3d3c04e854f0002021475b8f4305a6193c7a986391ea2056c72080391bfa033402c8caf1d924fc47408f4d223608fa042c0051e9e018c76f809d0c9e3d4c2aa863900c23d1401f8d7f007237f406680591e8e0dd4bb4976b05ae021204eccaf0002018c76f80051e9e00e46fe803f1afe55340e98f5102b639040308f45013a03f4103820d031a067c1ee8ec901563d1cbb4979102d647cc7a1862b2532475c7ab93010fba3c62055c0631dbe00fc6bf8f5102b63904000954d03a6081c0d5820d195e601a04ec561040e08340d5941c80c300fc6bf8f5102b639040318edf2a9a074c0028f4f000232bc03085610e52081c10691db128101860318edf007e35fcaa681d3000a3d3c00080610aaa153c7e88e05000a3d3c0318edf0c9e3d4c31c803f1afe00e46fe80cd00b23d1c1ba97692ed64c24042c1071ae640e47648e811e9901860318edf007e35fcaa68f5102b6390407e81d3007237f406680051e9e000410391db031a067c7a397692f223b248f98fd10c563d0c8eb806126023c6201fc0051e9e40b40318edf010a194c04e803f0b4a011409580aa807f02740028f4f00c63b7c042864f1ea63d448168f49015a11fc25685610ee23d547a5840727a620d43fe812b027239044b5803f0d7a4cba056c09d010a3d440028f4f2fba390409584950b961dc4997409d80c63b7c0028f4f010a193c8168f490002080404e8e412f5602b4039801d016640bc28c8b6517c65d22059cf510b1e3d2cbb5848307560f8c57440ad9ea200147a7902d1e920274720858f010a018c76f864f1ea618e423f84ad1eaa3d2c9e98839105a028c2e6409d831a00147a780631dbe02143278f530ca63d448168f492fba067c256855502563b247a581c927a6599c41a93d12abe1fb407b9891205202f40b64085800a3d3c81680631dbe32bc0428e412fba0114256812b013a02acb3393d102064592055c139026a040c2ce409d82561dd40d5918b041241a409c81d5214257544ef40859ea200147a7902d1e92018c76f80010222053c74c81d3209a6184a2180850eea181404e8f4d219a145c50383172ac502767a880391bfa13745b890470ec902160028f4f205a04440318edf1ea2053c74c904d288661847a480391bfa06dc0828f2d2d52421443d84490b9e160423f84ad0b5e3d2ca308e311e9900e60028f4f00c63b7c01c81a91c82027426b84ed09e23d347a48409010a35fc9e5847f095a3d447a5850b300a500c415408580c63b7c01c81a9010902760318edf007206a4720813d0076018c76f803903423b2403b81a91c8203e40d680051e9e00049e58043205a5f0423f84ad1e92510c7a88f551e96163c0a7805f080e3a6405581d330ba3d146c4856f019e147438a8f568077018c76f80051e9e32bc81b4039800a3d3c0318edf000200e46bf803b040e3d44aa6815b1c8237342aa80ac807700e46bf8059000a3d3c8e78f4900c63b7c0dd81d103ae07540e98ec91ea63d1c74c8077029a39048e28dcd1e8a135c27680d705ae3d34204850d0faa377a01cc0051e9e018c76f93cb008648b409585551ea2)))) (q (q (ReplayFast.packedGroup 6 0x9e49ff81690c561854a5d80ac82d3366c62f40f5828e1614050810f0b62077407a92b925be4adca36917f0eea0f4417d879081eb051c2c280a1021e265c00c8025004e4decc1684a90db602fc05285b103ba10848b680f51ff2527441381a10412415436882ca81eb0064012802726f6051c2c29163021e03d4104882681eb594409581dd0c4a4b7407a80a3104e061c0958ea50342516482a82e30da205c44a940f583ba4b740c3932f104e3a940d0945920aa1b4412681c8817f12acc1640a5814a0284c14810f0b0a051c2d881dd00320094c1686db095212ac6c793410bca02fc1e180c901ea05a434487532ee105a6012916d308e024ca1c40f5a2a62c7a05fc14701570d0c87c40a58142043c2c281470b6207743aa92b925be51b431a917e81431bec0a3982d01424bbc07f93f10b0a50142d88625095612a400c80250db6458c30481110686108409581390eaa1114587859b207211b405581e730ce029474e8d2f089652740b480f50586003416380bf0a09112e2109847001a112c16340a584d20df41e680a488db0d0c27a826930a102ae0a3982d01fe02849f886fb025604e422290390b362c3c3aa92ef0b0a50142d886250952006401286db22c6182408884210156611c00682c7257a112e05f810317f25cfc1a940bfaa1e44fa055c12b02721d54bb892ef01fe4fc43128147068628d4a4e81690ef219440528173001a0b2428286cd1de1029676c928b0dad028637d8147305a12ac00c80250db616142d880ff0686028409581390eaa11142cd844b308e05cc0f180ab2ca202fc3bc92b30f161eb48c980a51de902fe0a3834302e6078c1c18f2d2ee245cc3688d991ac102ae37d8147305a12ac055838327e502ae1a181470b0a028409581390b361d542d8965102e64a3405190a513161e2c3bc40a18256028437d8147305a12ac09c8445001a02acb28928c81570e0c0a393f281431bec0a3982d095612a400c858522c616c407f8111004e04ac09c84450896166c055838312aa028414840ab828e006401286db0b0a458c10480bf03c60034b288b1f058e45448e1865f06ce19c405583558d2e173205fc75504125dc40a3858522c6003400c847f06860df41bb86112ca209a405f8e7b1f2603d403e87790f0e3bc437340bf801a08241aa89c916362ff45f294d91ab202fc56c846d328228a21aac00d058e24146ac8671017e0b5c1aa86b1314208cc11b8307309e20646a990cb1a791bee1a1812b0272166c77f8f2a8ce33c4c46886708deb19ac37b46ed8146547c375c7670b920c2a373cb2517de54544e946e58f361cca371c6e3174102164ca92f9010a1c2473d46e38b7a2f2236dc4750d8f60b49c485b28d4731443bc468da5ce278a004c1d7001119c66a8815d1d11117e22f804f059d19be7708def09ba3b8a329c0631f0d16d640585b48c9738149c5463faa1e0b1a31ec12b020518ee88282568c6701f4a6a462b825602b408f821d023204443159435127d18aea1a8617b1ba272230ac0a70c3608722f0c6bd058d02ae0558e7c8b9b35c4b868e8a85a701547fc42158fc6095a103c2d3042a442a0d0c20703423b7214fc7a9053d15f6c61857c8b5349ac116859981462d7a2c6c7e3046610422bfc60d0f09157e95b87750ed915762dc958e840f07441034061803201822a7c6050b19153622586708a8b19cc82944538c06114a2a1c67b1ec515061d6936e8207040c54e400f8e06003a297c52f0c95141686389d289eb1eac56b431185ee0c4222ed33508b91286bad92fc892b1d548ff44879ad25482241d207089111f623f956e88db0ad4a8a4467823258d221ecf6f256d10dec0184358526403220fc3b12699104e11683fe88232bdc0ef42c58ea6548a05ac033016a0b12203caf5060227ea1dcd27515e9077e0ef8769080d077e0ef8aef077242145b0440787722d821f8c5792572474408e90750b61077e1f883dd0822077c4cc8407067e510492e89f688232acc5b183b107ba077c1f1440787560f8c1ee81df07e30ee49778b608773531c5b143b78706494a1cdd21328910cb6a8b83d286170cb41854389870a4f62196c32d04de2a1a1bdc94702890cb605198c106590d86a988ff086bf10f49c2433b8eaa15e420f870a866f0e0c1368b3a865b429454643178af251f2185d65115150bee1e8833f2cea489cb2c42ab82224a7454542a58466575a14fc7530cda2db49f0861284c352b4c9f411b8236371212bc26101460a7c0958a3904ae5adc003425781460444a1a8111025628e412b89770246001c30d8e2c853f04aca8f8a38852b1084131c11f2975095eb288ad31802095c130d65115a5095e2e58ab0848b30a4121cd13090e341a11dc0ad023e087211cc0cd25f65c0a110c9e3023e283210ec0a331e9081e0d08e2a8403028c16341fbafa626da0fac1190fc107ce296822d013a48520e4c9e3141a253ca5d41c7974217045a741c58256296a0ded7a10d19063e4d38753031e19b419f96d72d7a4d24a9a418f8cda1a2c336868d037a1e9c33681c50c3a4bac2c0818e838b1e9c336896729a24f8a0dec66d24d6452434592032642259a0ddc9e914620ec44f7408d811a16048704195854a582a046c97f032a1e9c1c48773011a0aa40dd804f2746615c0c0839f077106ee2fb84cd011a47ec27d81ab854e) (q (ReplayFast.packedGroup 6 0x1d448c924f1252066c08892932572242a19bc90b24f20cda17dd6510682227c17d82e911b601d403c91b3129a063c49a92e5066d0d061a086372ca20d0c48c4341aca20d0445f4343aca20fda17dd6510686246417d889f07ef01dc03d9245014a242a1a1d651068222fc95883ab05d2236c8448928868359441a142fbaca20cdcb2882e911b64b544a6965112520bec48c949f117e01dc03d8d7906810beeb28812b11660becb28812b11660ba446d82ad00ea01e40be833f25620e9c1d5930f129a4b94076926b12690f6627692e2878f1da449243c3814a0f0a0acc15926b90f0e48e924512190ede03b807925ad0e3e499850e86df02940034355a7da0322174c20305d10d0ea4f833686834a544a842e985d2421448c9293121604ac1a082e9210a24644598755252e25447fa889320fa18d445f4341a10a24a2174d085025622cc17d82e92e2e224a174c2e9066f04ac45942e980ee01d419b889f24f2242c0cd82e910610cdeabb890b125201ec03a9243129a494447d807700f225fc88188be85f7527c45f42e9884201ec03a807925ca24d4ada845111f50b063608a6c857f1084216966714050a1e0518286855718143f284ff012e2dea143c7670b9204ac33b830a849b316c627871718c103ee81280fa848f1d542248cea84570f0c96641dd93422bec0f68b86835f1034b0a4169a94628fa0acc83d059d03d631d830a8143028409a40a58af204ac0528341068605640b480f51c6e4f3207ac12b014a1d2c1a0834302b205a40d7833f0af21d5436986d9053a00ac11584430b36103421d8f270ef216bc2d981350a5205241b8836f275e023c0ee94c10e961b4c36c829d057e03d20eec61d21f503d611685290f0e182436e833f03ba45cc91083fb0ede3ff4a2280f5166e028ca0c87671dfa3f0c3208b5a81eb0cfc07a80a31a5503d615582c7071e03d477c422b82d202941a1812b02b215e49e641dd8e4615a20d7cb7b005626ac21f975e82d305643aa805300a2012c8e8816923ae1804aab84ff098e44ba0b4c15900a605a40ac804b1b220564052833f025e04ac02980510e96012cb088a91059a0b3c5a28045003a15e40d78e431bc21dd436981dd08ee11d47c3864b06360f620eec5b30966052417941af8256029419f815900a601440979611001a474402282e90ad212720acd2df03ba029419f8159035e1d2c2bc8d85257240e436986dd258e0154226804f291e00341679007311a10f438682f90e3e2fbc5ed8c0513a6115c57041dd82b209240ac81dd009e4b1a104c6d5289a1b620eec57902b23614052833f035e003496f82fb257204ac5a282cf258e0cfc2bc844d00920ba42d785b302920d944f88b94835f485c04a91072c12154c5a28d3e82b34ae4052834306820cfc3a5857902b200ac0c181af1c6e103436986d9053a09340ee8603242e154c8e5887b058208240d9822b00120fdc8a6828684573e6c9ed967884130d0c19f880b27b6062a0eec0a506820d0c0ac802b035e103417d874b1c6e1b4c0c1922525720cfc095800d048e077410482e9251a08aa17dc579262a157a0eec0a506820d0c0ac802b035e1d2c71b86d90da6060c91292b903b908ae17d824d04550bee794941e849b4f2c742807283bb0cdca7a9115070644e49938fd8835f02941a093ac82b302941a0874b0eaa4dec0ac818388764b1a0acc0a506824eb40528341068600ac95c833f0e96060c0ee8247035e15e42218e37081a1b4ca4292b70eea0edc19585b3041205241b290f10de21c04b4f83f9014e056477e41dd8af2180cc4781dd036d06be0c180a506860d0419f874b0af251bc0d78603311e21ec0eece3705861b620d7c0a506820d0c015812b0af25dcc83041838af2060c0ee9900830702941a1833f0af25cbc0c140f5a7061aca052c0a5035e4ae49d086790cf63bfc2bc87552e5e4b1c8de92b70eea03d40a38e91001a00ac226804f1b220824336856906564a34053824c81eb06bc2bc972f258e4e843aa854501ea0d52052c1af274219e433685792e5e4b1c17d805521ce029486242fb835e4b1c2bc972f0eaa0bec0528355889a24e217dceff163206bc2bc875512720e0c18c94f50116013c76885a2849b1c3478741af82564e8433d8679035e093417c82fb06aa00ac2bc805300a247440978de32c2205a4006928d07ce2c2c5548989162641f45244355825606bc18c824d8af21d5449c812f04990ba65a78a5b15722d6483e899a835f15e40a38129014216743ba81af076e0f1c22e41af828e4e842bc85b102520284c1685250cda06bc30882e908ba0c6c87242fb8af21d5495982a301fe03847ea82cc849b26ac7ea9239026906be0a38343274215141a185790b3a4e846f19611028e60b481c85b10a4a4cd496381690412458c1268be90dae0bec0f18eb700e212ec0d7865f0ce20d9c0518b91251a0b1c1aa866e85f7051c1a1837d06ee05cc13e82cf035e12ea126d4850d9a05cc16441699ede481a07ac99701ea1d548b68773028e60b42548019004a1b6c2c291630b62028408781690a42093444e98c32b4909363bb87430ee607745c48b2d323651840c38b550cc105a64cb80f50eaa45b43a18147004a16148b180bf0142043c2d881dd068610840b48ecb0daa11bc8e1878d24fe43c20b4c7570ee61d441be837704d2) (ReplayFast.packedGroup 6 0x251c5d1421f83b219dc50d41d981460764bad8bd283b31d7c10f8b0d03b202945d1421fa71e08b418c9837285e2f6210dd65117be30042e585c717be4bbc5e541d983b22f7c160942f16a2564c5ec41d9825659445ef8bdd0d7a162c54181d931724e3c50d822d156a547c216811128d22e020f2c12b150507665d189b91506048c4b18bde8327064c15982b51981064e64b82b1193104d670387551fa903ce7008e1105663c92054c08918a1013628685110a020ab40c9821f03ca0d9402680a901e60bac09580af00d23eb46758fb7219a3b0c8bc81d9119a3bec365815706de395414680fd312601440da813481530ab41c180ae809b14340548f910a020ab4026823f1c4e0ad479e821b076e3c2c09581571cda03f46d243b783a64a6211fc2f101ce43748b48f0b02ae39b402592e3025603f4a10813a809b0ab48e48f7305620abc7138f3d009a04ac6da40a981520ab411f8cd90d9e331c8c682b1194e0fdc620436f86e2352a11fc6cb0d9e144428683c7047e1b2c36782ad09da0fdc81c836f1e6108fe11f8e1a873312a4cb3436583ca14342888515015218247ff8d251fee3f241b2814706d63d642d5874f127219cc368802d24c23de423f91a483cb145475f850d1d72144475a821f0a020ab40f2839907f23ab21ccc0af0e4e03cc042903a83cb087c05485010c121a4c35281e500623af474d85b1076e01b43de90c307310ede24f980d09d23aca1ccd0d5073107967578415055a31cc71798931bce079475682b107331b3c75341e5855a02bc17983f507d20fcc13f84eb03ca1b3c26a85df07310d5e703835723590e661568d5d015e50ac6178c68843f141c75d850d0a22141c28a8fbf200a3fec7f785ab076d064e2838515032640140c9850d0a2214541cc8d2520023f247fb821f24c216ac1b298b4843f144428a8ff71f92143480080a901620ab423f84a91fca00d403687bd21860fec07e98931c52087c7a082b507863e5210fc3571b4a086c10f86d487f714542888ff7201212a47e483dd1cf2055c78a80f103a608342b08655065647c41b598310c550f0e13c8fe11eb10e660c985151d7d064e28682ad07320f0c0c98ead1d720fe63678ea705620abc6f383f71d2d064e1e183990a1a064c1568fb70d9e386c79883f7809a0f620c9c3c30732143428081931f220fdc7b982f107f203c478583df06d23f4a1fcd17922d259f47e943f79a2e0f741588e2701ce45e47e983df1e16074c8cc419383263364288850d078e1b2c11fc3651a95064e288850d078e064c20a86cf07ba1b2c1fb84ed08de0da471183df1be603c40e9820d273608fc93043f78d961b3c81c83f7055e0fe4620836e87f30ab4c4a8ca706dd064e288850d078e1b3c05482b11eee1b2c0c9903905620fde663836e832701f46fc82b1005e135c274846f1eda48d43df87c901060634a9591f51d9a064c72343c79fd63e341e38e2505621b3c7b843c7855a0f6402686cf1e760abc7b843c38a1a14442838ebb1fde16ac7fd8fbf076f34741b293b881a71c4434980d287330ab41ee80af0a0e3aec80182ad07ba02bc2838fbf0c120bac2808ec30cb23c34051812b04fe0e1479f81f1061608cc9358be486df0d94b5e434181ca420c24386b1058d0cde28d8dd485f71084a8542e9a9c2290ca6f42bb822202f201dc17d170619b40de8b6d007509562fa857b32e65c6a085c67308dd0306534896d00fe278a04ed1e50272026cbd840758c82403a005c00b013a49ac11680748017027400594c70146030449b98b90215030604e800b17f61d6c1cc80a30ece4ed414385c9123d02760058bfb0eb60e640518767298e027445093b50b92225a04ec09d00162fec3ad839901461d9ca6380a5121a16fc9a588f4813b002c5fd875b31820e6203dc4c715da1b4a03cd0af00c216d203ac07500f20aea03bc22d013a23e2005c07705d204ac452807501820464005407784aa01dc060807b249e225a12ac07500f246cc19b807b078e493c060c2fb05d2220403b8879066e1da496a889080ef0cdc9f48077018201ec1b79293122101ee977833680ef030417d807700f6095444a929511110956060807700f60f0c92780c105d201dc03d92951191030606082550216095417d82e9025624c443e88a5249e0c2a12ac25501820cdc174834111be0edc3d1924f12550ede060834105d2237c12a8077076e24ac0f6989720c624321dbc3b7066d0d069f4833684ab030419b82fb112a1e64c4b82e905f6220406088951262222c19b879923c2221a085c12b1169030619b875105f60ba41a0825511ae03042fb897f099a160485892731d1a042c30480250032397c9fc839881830d04174825511ae030492a88c284ab0ba417d834111020cdc3a8807700ea1e84c4b88f1118e230c96d88cf24d6095493c88a486830304927834086870a8c959925d0bbe0eac9ab86d68683030417d807b00ea0d044bf88830686494444843438ed20cda060c3370ea20ba406088cb0f46524a060c33705f60d0c4bf811b076e23dc48f888b00ee01ec03a84e50336108421681110182001a1dbc5f32aa50d0e19b82fb076e21fc12b87a30be64cfc451807700ea49e445c963103350d0617d82e900ee01e443f92d711010cde1a082fb112601dc03a819b02224b7c19b434185f6224c17488db00ee))) (q (ReplayFast.packedGroup 6 0xe64054d05f0d0101e603c801f01461d9c852875f0ad62be420c812b2b3a29d46b494992436353203cc383014642945fd875b11521d9c7b58d75138e172c01c84770346234c16989af02ca04ac09c896f015201e4719401f886e086c5fd80a30ece429400f8d930eb63daa00fc4370436028c3b390a5003e62346ba87550af24ae48e8911b0e1510de10d818f01461d9c85983fb8b9607ba10dc0a30ece2cac10d926b045a0fec2e2812b0b320c2a1fdcb2b17f61d6c0518767214a0fec2e48bec87f7028c595821b24d608b4852984d02560eb62cc8a5c84370eb405280a30ece2fec3ad90a504ce17141fd821b145a0a1c5fb43fb83be0a1c4fe426797ce0a1c511421b8af21d5423b916304ce086c03081490af24b0c9798a532e290eb60518767214a2bc21ccc75f10ca0a1c50442d38b862b1214fc75520ba0b4ca1185a0849704acace8a40834b0a7c0d2824b0756371c5de8b032dda001a14fc1a516065c140d28b0307c20be4ab9424b834a2c0c156862523ee46141d5947b261e2ef41d694e92166063c2968b792b862d0c6e98bb2834b04ac53b81a503465e24119926b1765069609581a3045a5e22076c0ed23360b1c1fd97e51f2655ccaca866d23e20e640d240ed81da04ac53b822d265e0d4a076c24b045a04ac076829f160629dc3f18353158604445138612853f092c14f4417884247c21fdcb5d254e1e6c8cd8b43130a0fecaca919b058e55cc0d2c2730e4e06921fdc6e5050209fc5ca43f98cfa10421fbc75321a5002e0058d3087eb002c29742db80160b6a1f9c00b1d9d0fae0058eee8793002c73343c78016449a1e1c00b30490e2e005919c86cb002c3db401580160052191c00b10cd0bae00587b2859b002c85542bf801642b2138c0a919d509be2b484590e1a250c7d1421b84e21ab20f2d68b14cd05b629b964324d61b7411684368227632c1634107a7d2076201cc1d90072041c08493e917b5042659581d8820f041c0f2821b02562df456580a304de2f3c084811302da2f1a137c12b0ace29fa10dc12b04360bac528421b8256086c8cd826f14f9086e10d82bf158e1bd41378ac8857f044c10d87e3045a49ac0068bc301461d8c3b3875b0b762f345cd84170ded086e08980a3271e08b4006838b23362b420f2c1e503de26a4095821f014602945cf85c30ecd041ec6181070256086c0f7821f0f360f44bf488210dfa11ac8a89194843f028c084421b820e07960f289992a5e09bc5ea41e5a54e466c1378b4a820f04ac08381e514a216a40f741e5ab3a04ac05183d10212428c10d83d12146028c095821f014662e415f410994fe285cc5c8bce820f041cace93b7014604245e78bc716fa05b646e80a5173d0426b2a829b067e0f443cd97e910421bf4707832327fd041e5958998807300e4bad80390212041c089c91317f5041e08980a51786041c5cd4057812a015a089c6bd11e64f52084c03903b24fa4084816d159a4edc1e081e517921e7c9a287910226182436e92f516fe07ee29b864703ce1c7c17c8e8e83cb4edc5e489b7272a182405286e3213905b69f481e5169e05b41989105022207ec5d094e1079226da0fdc54d0bf616945e883eb084218fa0b6c1e527d21e7c0fd91e502d907ee9f481e517922dfc29b833103f60cc41a78111071a0b3408f8ba0859b510c3198d7c82db2e8419887e3069e53841168111017a26da084c1d927d22d3c01c81e531862b34198834f16165d6c5e88109045a630c566811106ca0b3c0b6809b136e048c30d8ba082db04241168b0b2eb62f44c618acd02220b341498365059e08c411b8b7f0986440c1d780f902da04644db416d801601f448b818d011e05b44af87ef17921ecc29b842309cd0d9617c831b12be2f24ae989b7017a2dfc79186b131820b1a166d75b17a2631416386b105920b3417c831b06ca257c5e443659e46574c5bf809b136d04263f1810905462b32084c7e3021108fe0528ba082135954566403983b24fa411f8109169e2c2c01c836514320c04c01829308c90d9658583650cda47248f88f8b2ac90d963668a1905265afa01cd3e9161600e40f28bd12cae2862084c1d9047e00e40f2836529320f0c1e386dd02122c1405196c6821349ac19f83d102e659543a986cd0e9e042430c43c7867e0f443c89659078e49ac6c6810502e50f1e3ce9499160a5bb45e143c381462bac0f796c70dba1d8c3ad966916950d964f980a3057d005e3018016857f1d8c3ad934b142900e69f481e506ca00e41e182bf045a0f1c9c88a12878f52643f18ac6878700e450c8bd1046652c41b7d34b058d0afe0f2836500720afca4c80a3279e2afc5e642bf9426279435e82bf06622ad41a787670b1e475c50142bf93fe003415f8ab4807300e4935436583ca0bae55792f7168100e6120866d007247c2160d4e1174100e6a408447007108fe88a81d884374f3c5e641e5a22a04ac9f48a8114a2028c52281e506022774051812b0436087e9e78a7c8437028c10d812b04da25646b786ea843704acbad8a7b285e29f423990c52b5a11dcbe541e5a7d204ac5288a8103ca1d6c53e984d102629ec36e952483cb04ac9f48763150107660ec965117bd07660f281d91436086c33b8bd28437087c4dc821b16a24064a6f8b111745087e051821f12261d8a10fc21f17a6086c5a88bcb2ab6) (q (ReplayFast.packedGroup 6 0xcfc90992b32e9605e4499402387460e848d481750355005e00f81c501ba005c57a80f91336008c0f7811b11ce2ae456a84c28237037400b89990046077c4fd84070466046a011c0230ace2ae2011c0f91336008c4fd801701ba26642039019023703744cc801715ea1f8c98782b705fe2ae208ac60524fa11441288241171e2b0207cc0f9022a2dbc00b83b8822b07bc2b380f9957204545ac83f903be03e44fd833f002e2bd41748f7b077e2d0c11682490bf61654b8d411581f227ec00b84b915e903e600b8af501ba26641528410802f005c4fd8d4514b6046c2088d4514b603744cc801713f603e47ed4017802e266c6a28a5b014a2d0c09181a3220a2ae207cc99f28e9005e00b81a31571005e6a28a5b002e2bdc07c89fa802f351452d833101ba080c18c834f0fc6044411680bd29ea0b2459a870d00fa0254150926b09ce108400b894281bb0494a45812b14b604540c781df01ba27ec1198121133657241a98b4302220d3439e8145add65eaa090c1150bfe04845a187552579048608a818f03be04ac52d80dd13f608ccc83835281bb04540c781df0256296c06e8b4f1b262d0c2bb812128ba0c742508b351286580c04494ba824304546c98b43031e04ac52d899b02421824ad394e91285048608a818f03de2dbc0928d8b28920b1c1d5908e822b2bd4092833f16b205144cd89f5165627ec57a8b59028a266c06e8b4f0256296c4778b6f0c1a10440f68233210e191c1a9834d076a0ecc09081150e7a1ce419983e70d0a1dfc1fa83c8828b03745a78b590256296c092833f02de27ec6bc8b6f028a18340ef8233069a1cfc39c85d504ab5464b1c416f9b56049609289fb157205bc0c7930d16b22bd412a899b03da53645958b6e84ab46ec0b7c12b14b604944fd8ab901ba07bc5b7816f04aa266c19091050f52485cc84425596b22ae45a78ec504a905be0b7832183de2b5457a8ab90256296c09284c313f505be0958a5b15724afc5a19907220904960958a5b0237163455c40f9ad82077a06ec1c501ba27ec2e78349023606342fc832103be08cc1cc838d011a05f45c182d3064a03e42bd946b235503e60ef88ef1686250c22c868506a23b1c334866701f204940b787f106c90e6606e89fb0642077c11993228643046c2fc8dc882370fe44cd80dd13f6077cae49633168503760e2832102362ae419880dd2b3e49aa190c11b15721f8c1168289863a0b24167829d051103760ef80dd166a266cad48255814a2d0a08dc0dd0546046c57a87a906424904ad1411b81ba046c0ef863713360ba412a8b4281bb023455c812b14b60cc40528b43220a53843f1811101ba266a182c0d1056a0c121a3c01f27d22eca192cdd904b10b8e30280912d1a06d209bc605114e1b3c09b42d3868a616a144c08f1a7d0a1e18591c104ad099e33687532caa0aa4b2c8179067e5ce4095860516623a4403d80c901225a34bd840618b7e0182125c75332a5086e2ff8778808f62ac1c1804684232b641198a3e808f2bdc90d801f0ed60b1c595812b07ba086c1258f211f06099c143828f2f82011c70f82591ba203441088f6726d22032143c22d04324094a549369145252c451742679f060a441448f352f82409470f963f1ecd086e10d824b864a021210dc01f16561dacae68f2104360a4414497c1204a03ce70080f31bea382210dcb2b0ed618ac09594e3015907ceaff845e83cb4624476410196da184a054c5c50b722e8203cc66d068e0a8c8e49375252101de0b1906280af19b402b4075803e594458140578ea60a8cba5850f0afa573c9e0401f80ea015c00f933508424ae4088921d17f61ce439a80a3214a04ac1a78681152901d602b801f243a028c8528b0f24d604ac11683ad01462e7200fc057014a028c852801f00ea099c935822d02562d7c1854075814652d200fd1150256015c052801f01461d9c03a96232b3a01dc080830b0b8a0794125900f13b101de05182d300eb028c3b383fb00ae02940958579053e475c006972f02221bb202bc0a30ece2fec39a807500ae1064ace84771ad2295c340842104da49dc03784b680af01d49da805680eb015c095801f01461d9c5fd875b00ea4cf403c85c314e501d65fd875b014621543b340618b8a001a02bc07517f61d6c39c873501461d9c852805717760b8c054975b17ed015e0518767214a35d405187670b8611dc03a80570ea649ac030835f0c99015e05190a503e6028c8528bb508ee01d43b38bfb0e721cd41a4834f16be3c0c3408111011208b4210806104da015c93b407580ee028c3b385c300ea028c85281f3825629e203bc0a316be08b45fd8739069e01d439a8767214a01dc9358fab29321a042c78a0e80ef01d400f80a30ece42942e18bbe80eb01dc9da807480f3461436e871b03e62d7a03ac0a30ece1d7c03c80751a9901e600f80a315f21d9a03ac0a30ece01e4143821b073201d4a20421b8ebe086a1ccc0a30ece170c003421bad2256746a040778256028c3b38bfb0eb601dc10d8f1105a740645af421b80f22fec3ad801f01464cf48fb9185276e0eac36e82d3043628244f3952728f6256a10dc71d261e2d7c15791c1154d01de095807917f61d6c00f80a30ece1ce439a821b267a47dc1d58077162e4c3c51242d382562fec3ad89e1261e291a03bc077271d086e3af88651e22) (ReplayFast.packedGroup 6 0x49ea18dc03f02b6313a189c31310321f0491a831582aa31ba189c0d70e8e0c1c38a837d02aa057463c90b518c5084e11c87770ee61d546148d2304261aec70380fd02aa31da186c15719210bfe3a196c884f3005c13c8c2905e7091c0ff427984f2005c173c49f0936309213cc017183a091c68142438ea61d5420784e908c108e611c803f0ea61d5c60c8ce300aa09e410c8cef308e0a14672849304861a5467882e732360a32173cc19007e333406b874319ce1b641618c3905c300bc6eb424399c601541428ce5007e333406b87770ea61dcc3aa8757048666242078ce71a66557c3514243807e333406b8ce309d2090c9a18ce6850b1d4c3aa84a9231d09e601f828e84b30b5474997f6847308e401f87770ea61dcc3a887550eae333460c8cf105b200d41478cef04321c5424f984f055a508c3518ceb0b1e658c10e4239807e0a3c13c87530e861d5c10c823929520b0c36c8421096e522211cc21904f2108401f87770ea61dcc3aa8757050a0b8412c86cf284600b46668c191872330c35181db0562350c11c42e1807e0a3636782ca850b10843bb84fd0ea61d441368cef1872339c26e8b9084f300fc3bb87530ee61d5c14786a5043209e461c8ccd183233bc91a920f0f7e1f24675858f0d46508c15682cb24621b3c673427984321d4c3ab94a901ce0bd4352939f0e860b0c36c895f23a5090e67184f11871076e03481db0485091e253991e83ff340c0f7c49f1a45077e01a8033193d07160e290dd048a076e0ed943b183d076e2428493183907166218c3b0926301a0a3c04307b103ae24f84971845036600b87770ea61d5468f8c290902341c22c8db710360124a79406b8466645a01fc03f0e8e01ac88e80d9007e0fa407581db183103ae01f83ed07d2320c0ae8cea81b301ac01f874706f20fa41be406b84da01aa01fc03f029201ac3a3874504da0df40f185b0807f01ac3a180d9018e00fa06cc0d900d609b437c915081b301ac3a180d901de09b4064847b0d550366035875504da63b400b80d9014603acc9b80611a4503ae3a182f30d5d0366035826d31da1ddc3b980d90cb627c433040d9802e01ac3a987430ea21d5412384491fba0a1464686ab0cea4a344389023093902be3bb877322c26432035c0af01b201ac18983830ea21d4c31580a70eee1dcc3aa87570d4604e4429814681b301ac1c18cee80d702bc3a181df03de33bc0e28285185200ccbce806b20764e7c29385231a3e344c6ee8d1880d71d0c057801f03de07146778285185209e465e806b0ea20b1c69486d305c21a6c689926108fe036407591d3019a310a0f7c0af00d6051e90787570ea61d440568755068218aca5e406b815e1d4c3a8874500d6029ca02814706360c3499d41478ea61d4405387432f3a1ddc3b9904307ad01ae6778285185209fc13c80af0e861d140358d2331c650140ae8df119225e74821406b99de0a1413c81c503be007c05787430e8a01ac06294a124c23e22035cc29002e01ac0198cbd0eee1d1c3b981ef19fa0df4a38814710061f240ff86bb0427022469141ff8ea61d443aa875702723a0cb70818d1a0e310c04184d7128507be3bb87730eaa1d5c1b4910d18ee0e340a681510d76324409c81ff06e606346c18c7a83bf1ddc47c8751003e0b1c05787530ee6077c90782130ea21dcc35881ee83bf1d443aa801f0ea61dcc0ef834704272f948f08b1a83bf1d440578755003e1dcc0ef8bbd03df2fbc8f08b2483bf33bc1428751003e0b1c17c8c292a1e1c8421084990a5a049625d801681b3347c23f80d881d7084c8cf917681b333bc0e282851fc230a486180330f7a382a057c0d9015e03ac0928751062a0a141738cef19ca000434c820081b302bc092828501b1076e3aa800504e103663a39796815f04943a38751064e007c16381df045a0a3406c8cbd185200cc05780c5029231dc1be81511c0a3242057cc29062a0c743a291510a024c2c69382ff1a2616dc34d83691a5233f405782df039e64a41f98d1e81b30c9c0928751003e0b1c0ef831503b6304c01980d903de454417fc8710a4e606a0f7c747018a05241be8c671c0a054463f40d9863a1d1c3a28cb5197e124c0578cb901b2375c65b852322a2189c9ed41db864e04943a8801f058e077c116828d06520c5418e86990d2e076c0a4836922a24c2c0f7803305ce345467a8d11015e0b7c0e783eb1a190b9e438905883df307c2938c2a83b71d4400f82c70d2e1a64092832706520c74388874706fa0b9c0f78c2b181602bc59985271846309c8a892131c0a076c35b8c0f181a11fc83c87e921e90b9e68a8b33285907be0928747064e1d4400f82c703be0df4194831d0e2207bc63c80af1666149c6388c751c0a129473f8c630f8a214483c41ef824a1d1c1be83150ee605440f7872b1926075443841ef824a1d1c1be83290e8a2ccc2d841df863a1d1c0e281df04fe304464a86990d2e3284655852722a20524632837d02a2075463e41df8ea61d543ab828d26ce4c0413841c5995209fc67741ab9a3e30a400b992923421264683416f80a6463a092c27b04e60b9c18e8279065233ac60c8cef024a129c93f8016824b1d1c3a28c9b19de028c8a798e3019264040a481e306ed04861d8860d0ba615fc08dc4bd27f503e61d884c2802f005c1c2876f002d037604780952892))))) (q (q (q (ReplayFast.packedGroup 6 0x329c6128cd91a1e00ccbfb87bd1066035468b840b232e03441d48693168e34948e181c081ab00fc66c8ca70ea61d54207991b09d2078c96782cf1882003413c40d183fe11fc0358c25007e336402f8ca700665fdc3de88330952343c12280810816465c1d48693048e3492035c1ff095200fc06d806b03be08e411180d501a2320211cc05f03fe12a43a9875503be45b403580db01ae090c019823932fe1d543ab97ae8487035c25487550eae328411c80312f5e312211cc47f1bad088e02f81ff08fe00fc11141df80d6036c02f81ff095211fc01f84d709e203340ef822399a636a464c41df819a077c65082e11861077e01997f70f7a1efc41f87c9124230ec285822280d7036c0ff847f00be00fc03584d709d213c46518cd503be30f2035c0db00be02040ff84a9048a09a423f803f0ea61d5403580e7319a646c0278d0b1946335423080332fee10143de88330752346c28e856f16ca0574644406b8ea61d548b680db00be07fc254824504d211fc01f87510eae0b3c11c9983001a090c15f8c99186e313cae180c100d6253a15fc05f001a00fc16787510eaa1d5c0c2808100be00340ff847f331e09e63a987510eaa1d5c10b82b5129e57349eb8c4c848700fc16787510eaa1d5c6518cd5187a316415a894e8473033401f818d03c6328c66a8c3d22ee443c8b841e38eee1d4c3aa840f04864b3c0f140db80be091413487770ea61d5406d8c21081e646c2748243259e0afc0f1d6cf243e06e206dc279007e305c0ff84a904721ddc3b982ff01ce633486e856f01920634156863916ca303c32d80db03c6306a17fc27903fe12a460f805f182200fc60b847f180e0afc0c684bf22e10afe608803f182e301c15a82cf0ea61d548b687510eae660c006894f181109e60ff84a9183e102c285805f182200fc60b84d709e2301c3e3892083ff02043a9875103fe029a12fcc110cfe30720c9c03f032630dc61882af1869091e17a805f007e1dcc9cf829106ce1e4a122c05f038908e63a2851b0b5d0206040805f007e2c7a040c08103ff017c01f826d0515018600b875500c2453a0bfc7770ee6005c123828500a6032e04486ba8103017c01f8081019630a466e8ca919fa349c06b82d70066073c0ff8555002e348c0bf82472066344a0ffc08100be1dcc3c980cb1a4e33f40e78c29195200cc01f8cdd05ae035c3bb8d2302fe344c28c903320ce091c11c8653042e33220bfc4910a220f1a068c03f01ae03346e68089189d032e3b980810f26017c0658569140e11fc9cf823881971dcc040879300be00fc06582cf23a609e2065c4d70ee602043c9805f0eee03440ff817f1f0e032c23f8239807e30a466e8ca919fa349c69480d700660b5c0e78515078d032e040805f007e15c406580e7185233746548cfd1a4e310c694805900660b5c0e782b5298507fe068877301021e4c3a18f891b8613a40ff801723ce09120ffc7430ee602043c980d11f12474c26b805f007e11fc6148cdd1952310c0efca6b1241033601f80d7019a30da0e2c03f0515034626b808100be00fc28085190a92005c0e28c2919ba32a467e8d27005e034415a805905ae073c86f40818a36017c01f80810386341c6148cdd1952035c0ef80f1208a193c2b7847f09ae01b43df87c90ffa248462191d31a32102421887770ee61d5c691858f00ca1aea0efc03f19ba30a402f8ca901ae02040e18c9103fe1f0c40e81df051507fe036815d03fd077e01f8cdd19fa0f7c16b8747290e433c1828cc9055a310c176902501ce0cdc1d141c1994e309467c8d0f191a035c16b81c100da0f1c3e185130a1620746928d17290e1b3c66341c383be30740208c10810340cc02f803f185233746548cfd1a26035c0198081208a2d1c327847f140e01b426b84f10f7e310c3e48920810330a4019803f19ba0b5c3bb87530ee61d5464881c10102142c68c991b081e13a462192cf04be1aea040cc29007e337406b834680bf00fc3a987430ee61d443ab823901020154142824304ea1aac00f82c705fe14746da86d91f120ab414e83511a2634646148cdd197a017c28580d705aa070c3c98cfd168e32440e083df057d070e11c808104ea1d0c02a82850d56007c3a882c705fe1d5c3a982431b6a1b641a88c290586310c0178cbd007e337416a80d71a26346428591c3216a349c64881c3068f0d1c1e343518842483c3ab87530ea2098c05643478922348a17fccbf331509e63a191130da5084e3a1936c810308e43a180812d9208e4109808105fe1d443aa875704ea028c16383131c0e04e407e827885ff1d4c3a882ff0c550c8634c82c68627315c34c8c4a84f3028c3bb87530e861d1c3a8875504ea381c1ab86ab06fa03fc58a82c7197e14748d782f706b50206189821304f208e401f87530eaa1d5c6128cd91a06035c01a92350f7e1f241908c5d1c0e0d5c09c80fd055a06346398081188201940a88c8c86431d4c3a884770c550c4e1098279047212dc28c831332fa00fc3bb87530e8e1d543ab82751c0e0d5c09c80fd01fe302c58a8153181e06a4165901506f90c4e01f87530eaa055419082751c0e0d5c07e82ad18d6319c16a8312864305740ad815518aa3114623827506d2312c19087530e8e1d443aa875708ee0d04056920f058e155434b8b9118c2441421683b706530e8456c432188ee) (q (ReplayFast.packedGroup 6 0x1dcc0f8866117dd00b601f913718fe00b403687c3103a41dc658836902a2319a016c7530eaa1d5c0168031006a00bc0198c4b196630cc64a813b027203841ab8b7722d902ce01f806b0516034403587530eaa02cc65e80e7055a0d5c05199311895039e03580b3197a017c01f8087226e02c43aa8757014664c46258139031a06a461980df805e4bec8fe40b3807e017c04391370162020416a80b3060e169c40c40b38102034411687510eae040c04380b10166028cc98835281671d4c3ab82ad26ce02cc3a88103045a1ddc3b987550e8a037cc5c8bb1026a047c35d40df8ea21d5c081875317f2037c12c80311b75037e3a9875111762fe2068c03f00d60a3a043c0b100be049402f8c230102021c38c8c28810f0204041805501a2301c073806b18260b5402f8c2301be02c43a98755060e205c40f87c910a2021c11e80eb09ae136c8b6935d184103ae01f80d10162017c611808101be020c603805501ce01ac60982d5060e205c3e4881f10a2021c165980f2296140c61586cf1841021e3a8875702061d4c3aa9167141628bc26b80872b42151a073c753055a0ac46e88c1481a330a4068805f1846646c6108503010602040358c1305aa037c05887530eaa1c64c07830709ae2064cc490d9081a307c34c987281a3020c3a98757055a4d9c02f8c2301021d543ab9301181230a438c80a3326102c6035803f051611fc3a987550162034460e805f184657fc2068c1f091630a2068c05f0162308c24b8c288163017c05880d11a0203ac68f40d5835204e2068c05f016211fc0688d0d0926347a068c7530eaa01ac01f8af3231d02c69a8808380d60712040c05f007e335c60b913701021efc3e4803f0106313c0ad8cd8810700fc3a987550eae557c09c818d016230dc01791bf0106334426b92ce81631d543ab8139007e5b840d480fd190205446354081807e1d4c3aa875705323344040917723fa01b464c8c370062313c66683572abe04e404d92ce810300fc2518cd880d709b402f803f0ea61d443ab80b119ae347c05680a301a201ac040823317f20c041c18b1a810300fc02f8081226e09b43a987510162347c053847f01a201ac8bb87c3103a09d466b87550eae039c1678b1f047633dc62d90cf027206a464540d180be33a4058c03f010209b43a3875701a2035405882ad027e40941c18b1f06d60e8c0cf8cdd19520ad462180e10342052a0cfc03f0ea61d443aa8757014608ec0d58c6b189e054409c819f190106ae3a987510eaa1d5c38c8bf9164a5cfc64e8c4907be04e40cf8c7c827f0ab40c9813f03561d4c3a887550eae18ac62490a9009604ec63e80fd02a231920d5c0a30eae1d4c3a880ad0eaa08cc5fc871906d608ec0e0413f807e337465482af199102c606a838301aa034401f808104da1d4c3a887550eae04fc58f836b035602b490780a301ce08ec16781c10e3202c45928c49193a0f7c7ba81a918f9070601f8755189e31ac7ba81a902a23202058ce7f0f8a214401984a50e32613c05896f51c1906ae01f805f226e016466e8ca919fa31dc01982d703960e2c69486cf0356346423f8503078d04fe068803f00be020489b826d0592039c66e8ca9199204fc23f81ab260a34a209fc03f04da034416480e719ba332404082171951039e3a987510146573206ac0d1007e0a42068c08104da017c01f8275199a09d467780a326a2086438c80e7055a034406a82c319c230e416b927081cf1d443a98bf90eee1d543ab98472952338c27f91b881ab1d443a98bf9241e1d5c056822d0eee1f8c570839d054628bc19295c90c2d034613a8cef0e321d4405187570ea602b4134822d0e86551c3a896550fc62b82040c08104ea3062040c26d1852028c3a88753007e305c02f8c230e322fe44a48757015a037c1488c1104be5cfc11982cf3236308458f836b0a06306c60582d703960b32035cca504ea33a202fc1ff00d612dc23b805f007e02040ff806b01a2309460b825f05161d4c3a8875501462fe438a8c2b05ea091c9cf8a3b0681034604081ff00d612dc02f803f0ea61d443aa80d119b23264668867f05164d540518bf908e20d043a880a3058e00fc3a987b1070e2fcc36f8cde81a3017c01f828b03fe01ac25b847701a207fc23f805f00d6070c04087530ea21d5c056920f0146035438a82d917f2613c11980e681ab020405187510ea603440ff806b00be1d543a280d503820bb409f834083831d443a98bf9007e1d0c3aa8757059228bcb9f8193193e46e427686d881ab020402f87510ea6483c3ab80ad01a201ac06d80d501cf5c1c64f40db8d62178206ac0810ea21d4c9078757015a03440ff806b08fe035419894e101b6039c10b8cc481cf163c88240db8ea21d4c3aa82ed0146185c429834081ab020402f803f0ea21d4c14880d103fe11fc03581c301ae01b43de90ed096e14643a38755040e035417680a306ce0dac56c83410746158c0aa815d2752318a06ac7530e8e1d4466582f5273e091c00f878d065103460ff847f00be01ac0408ca71a0619fc0688d1701b61c5469286cf01a9036e3a9875101462fe2068c05f194e02040358d030cfe07fc23f81c301ae01b43df87fd096e146401f94090812310421980e709ae15bc068828b05da035610b8cc681a302bc064406b83fe11fc040805f007e12a4122826900d6) (ReplayFast.packedGroup 6 0x45249b695cc80671d4400f802f0002004c01f87770ea61d0c3aa827d0092018c026805f00663124627867f090e45245fc88f926da1c643298f8918b60b240a340338026010c01787550eae557c09c806527a2001401280332ad9017e009802f0eee1dcc3aa87570d7601940028c9102a631da024c013005e1ddc3b987550eae012435d93d1000a02fa026c013005e1d543ab8c5500ca0014643815318dd0126009800104fa00bc00f803f0eee1d4c3a187730ea21d543ab902d09561ccc3558341058e19840328312800700fc6248c4f056a000a017c049002e007c0008013007e1ddc3a987730ea21d543ab82832796050c167932f005e06146248c4f056a09f402686bb0f5e39da024c017003e00040098069007e1ddc3a987430ea21d543ab80e90506419403993cb00920b3c0268221265e064c3dc82f10d9e074484684fd1b0e264c91b900b014e036467f404d807e0b3c3bb87530ee61d4435d8c49189e3154001867f056a28a201ac62b02c100ce00080130e8e08a48b7402f8eaa1d5c09c4001800200b46758cef002600fc3a987510eaa1d5c3a2827127a203f42d99163095a64ac1a0402d99de005c0198017001200b4671400980261d4c3aa99108003000400987770e8e1dcc330865701d22ccc00482f506e9000600987430ea200bc2568cef19d6339401a80010d561a6493d82c6806b00bc17a80af131900be009801719de00bc6718049050a00ce672848f19d500be6778017005b126c6754013805e00b40198013007e1dccc9598e70a360184396402f802600b4019803f0ee61ccc3968565005e18c46c3402f802600fc01691490ee61cb43a3802f00661f64009802d007e1dcc3998565125d00c601f9822805f004c016802f0aca00cc28d8269019200cc0f080310e8a16ca018c03f0066149401680130e8e1dcc399872d0aca00c4030837d006a30a40198525002600b401f87730e6615943968061006201343a987470ea20bd43e78c0f0802355c0b980a304be2c6a026c02d002600fc254992a806b00b4018802f0952013418a8031005e00b4254804d007e00d40aa8c6a806b00d40198525002600b40178565007e1dcc396806108fe035c02f806c80c30bdc4b9405f8f86207406b8031005e00b4254804d00be018416b815518d901860098711060e004c01f8773005a1cb417a85650066149415680c90066004c3a38e0f01f5017e3a3837c809b004c01f87730e5a00b42b280330e22340c66c8d23246a035c3e18b33103a33e416b9077061232341ee91f8806316b4019402d805a0184026801700621244251801300be156c686402d809a005c018801300d600b2030c061009901ae253817e80c31d543a884488063013401780610062302a030c0170282018460e82e71851018602687530eaa1d1404485b302de3022026cc2500661d4c3aa804d00c2340c20685ad2a7631cc0a68c5c80c307bc00b405f802e1d4c3aa845903b5013668780170926348a019c7450b5e013400b8033005e004c3a9875500be156c22c82f280bf00cc026801705e6017c0268033005e004c388803f0ea61d5422c84f1081a135ca9d95ff03e6663c0308c4118ba20240ab82d12666323202fc04d002e00cc01f8cd9094e3372026c7450b5e1d142d88013007e1dcc017872d095215842b280330e2245e40268cdb1a0a349c67d80d705ae48d43e1881d061241dc1ee985f191d01360098711005e00cc2b28561007e1dcc396805f095215443c9804d19e6333c6428cfd01ae48d40e9904b0f8608341ed881d07ba0b44184404d80261c4401780330aca158401f87730e5a017c0a0847f039e01ac01a808119b2035c16b984f009a0f1a040c013007e1dcc017872d0ac2159401987110102324466e81d3076e083466483dd10d241bc65e4081806600d4009803f0ee600bc39685570ac2159423f808119020edc434831b198232b46e680cd2349020601a81cf0e22035c16b9235078e1f0c42e80d30ea61d443aa856b2106183c09986c880d712a401f8cd1190e074c1db8869041a331465983dd20dd017e254805f02ba340a02fc03f02ba3364691923522f21f0cc368cf880671d1401985b080b3007c4a14033805e3094018c03f182e004c3a887550eae022460480fd2dc24c0460382cf18220ad46a6847d0ac2005a017c013005b00fcc954013805a017c04380b1002e02040358013005e00c438c830c80631d4c3a187511a3e4db4315402f802600b402f808701021d543ab8083005e322c62d930101fa0544638402f8eee1dcc3aa87570e32324435d930101fa054463b401381a2021c058808100d6017c3aa8757002632e40188c5b027200bc0c681a9194a3b0461f40318062017c00987530ea218ac68f403180d602c41098016805f00fc89b87530eaa1d5c09c8357031a06a415680df187d004e040802d0e2e1c64068803f00be021c89b80b100d61ddc3b987550eae32f469480130f7a47f40368c430062035435d401385aa01640098d270a0e0b6c1918cfd039a0da463b4013907e430c16a81d70a52450412e8cc900260bc43678d4f1a325564621402d807e01ac14783830102017c03580b1010e02cc01682d50ea202d4019802f013b007c59240338eee1d4c3b987550eae31f464880a33262311caaf8357055a027488f9989190d00be00f87510eee))) (q (ReplayFast.packedGroup 6 0x484c008406580ae002c38d96c70a5a2c2c6a490990fca025c26584c7077a276a030c0570072002c129805f0e365b1c2968b0b1a9242643f28097098e43f202fc6dd0dbe044a02dc00b0072181402d801b003239ac59c80971bb20154296846902ea13f438d90cd0dba1b7c153811280b7002c33e803900b628646e8825313b643cc1d583a7214e05e41638fe30dba5b1c4cf8b0a80b7002c04d82a32dfe094c17c90f30e3a4acc36e8a84807300e402f8bda8073018401c805a80c70aec88240398072018c5e886bf02563f6c540406380c22744005406182562a045d0811f007211fc0e394bc80bf00040ec97090015015e00090270015013635f915e805f14d400b400d8856005a005c00b0072531c006812b1502002c01c802f161626dc08c81e929b22b34022d3ab08b66562021c45b032d002e02280a5001a002c02b8bd10086013408c8dbb1431015e021804d0232538c017800d0016010c58581e9009a0464022951316fe4414566819d00fe371450c404d82560034540800b8b964c4c0054045801a04ac022801f15010116021812b1346003423f801f038e52f45d04043801a002c31c89b712365572006d2ef001700343b4800a801b00bc02680450016003400f89b7159a010c3368057132e017c00b868b1f1618644b3405f97421574ad58b7e80af010c336801f001a58645664043803e2f440068acd0086015c02dc0a51431015e00f800d159a010c0958a81009308cc25a404382562a044db8ba10086572450c4043897226da006c12b001a259454081ed29b200e42e28c00801b007c4db800b24ea0422005c12b008601240058a7f136a2b2c02b8bdb2b422e7c3f1822d001a016c052821e80b75584a194057959600bc58489b503da5364083404d803e2c2a005c02f008604ac0058aa513025f54522400b80860124026800b008601240268039020e26dc2e2966e809b07b4026805703b200e489093e90a7a07b4b258649143202940544057ac9607b4a6c89e52eb62b1a026d65103da0134a6c801f159901360ec80390a7a1afc0f6872112e20f8a024c04302560c2c4d8811901e9011600f8bc880870cfc00f8043009201148744049808626c4017898107564222021c0010092010c0ec802f003e0cfc0268057161627ac03083ab079e4acc4a290170032009c38590a7160d015e00f833f00ae2f2402d80010092015c00f8043009a28440ec833f07560f3c9598945202e0064013870b214e2f1202bc01f0086012402681d9067e017c02b8a1900c20eac85383891429018619f805a80bf07b40ec84b91432284c1f183ab070a3a84a4a8a1504b61d74358928e80b70e8ca95838506ed013601796511616592c5e44049803e59445ed4043803e1dec021810717b5010e00f804327d22f22021c01f00861dec01c853d07a2630c02481ed136e255ca5583012c9d01263bd80390a7a51043239567143101161c289b6808700bc9f48b0a807f00048104031932e19b42bc86011de64e32017d085003e00bc0958a81136e00c45668331014a0b02018d927005f00bc5ed948b159a00c401aca19006704acb608a80805f28640958a81005e00c657b8bd0805f08cca5887e3058e267c566402d82562a047ed8a18802710b4246400b92ea65b44d840098cf60094154834505a611bcabe4005ad6a005a001c6b90d860b1a000c7450eaa1d443b98777002600040058003000a12b4af48008800b000c00087432d6a000c0098001007e1dcc398802d00161d4c3a8800519be34246908d2919e21c6493d828317f219fc65540058eaa000401f87730e62002c3a98751000a03941a08030800b1d540018013005e00143a285b1005a12c43ab8777027200043b987430cc218740d484ff20721b4a018ccdd0e2e347a017c013000600b423f800b000200fc3bb8773011209c46308c55049a0a0c13e8c4918961b1435d402d8026000c00084ab2bd2002c3bb87730ea21d543a280098b6602240028c6118ae1aec93d8008800700bc016800100261d4c3a18751000600cc05340038026000cbee800b0eee1dcc0654003805a000400987430062000c019c27d0d5100c6000803f0ee61cc400b800b0ea61d44af480a71a26122468f400b800200fc3b9872d0016000400987530e861d443aa8d23000a33ac62e827d0d5218aa005c00100261d4c3a18751001600bc69180a70d5209f4675402f800200c2005c001007e1dcc39687450b6663e40058c8d03ae004c07487511a4601a43a98525019200d4000874304d5002e0008d25007e3364691871508fe31cc02d82d9002606fc01784ab095a340c68e85090792137c0058c40805f348c0008d250ea2343caf486950401002634a82c68007002400b8001007e1dcc39887770ea61d443aa80a724c234a466e8d1f1a0e13dc38b836c8003004c000828300060224691801f0002004c017804304fa00ca021c089000500be001802f003e004c25684ab011200fc3b987330ea61d4466c8043194d000e017801f0002004c01f87530ee61d44001827d19b2329c6918033095a12ac39980439a3a340c38c867f17f100ce65d8d230e861d4468786ab0641000e001802f00261d5c3aa8071000209f49e880fd004a557c02287472ada2ccc1be4003807e00cc167802f003e000400987770ea61d0c3b987510eaa1aec0018d4d04fa) (q (ReplayFast.packedGroup 6 0x2a4c01e89c90232056c58d81e9008600f40958a930277272408c813a807b00f40a9877b027d00f601e8ad882bb0c7ca8a415b82b6272401e8ad9026222a45f2415b82562a4c08c812b1526068c09d415789f2000a021c04307c505561d8851e82a704c45f24151814a2eca0a6c203163504fe09f80d1163504fe5fe83dd26a604ac54985dd163504c609f860302624adc09f40dd97ca07c403b94d915b101de06e8be500ee05345148783261e560c58e8bf881bb053406e90932dfd05361d583dd0ef61acc19f83a302f20534301857901c204bc95b414d87560f743bd86b3067e0e8c0b192b100062f9403b908b176501ce03989da8297020c01e8b1b0e221eb4095930f152605f40ba81790756201c15382a922f646a415582951765051e0409741000602945d9809b163605d40bc816302562a4c31183ab248a201c25e829b072902060409649028d02062ff808128f62ff40578bf916362e34ba0800302c605e40ba814b176615dc2ea9245097a0534514930f06020eac3be9643100e136c45e414da94a143a0a5d1d1126658620a3c0af17f217fc0408b1b261e614c5144131822204c48828a9282873c7c001414195ce000a09fcbb302565bd4549413ba20a2b6203bc6390c1249bcc08406582562a4a01ec03d2e861e7c9a283c117ca23643c880830c122fe436e81fb171900f601e8d7917f100f6b2c8b1b025604ec549816300ca2e3401e813f15b100f629b87e322064414455803d05ba460c14982b32c86138c36e940e80cb019458d812b02762a4c0a08ad9020e01da0a0c13b027f630c03bd6ed1451019658d812b027618e454989c906b2592c51480a5176604fc03292650c5e16043ba80770bd501964e4812b152602945d981230006630c032413f93922c6ca7c813b82562a4c5f2921d23ee1e745d983ab261e28a407e89c929c2549ca6f832f147a2b6209bc45b2df504d600f8bbc824b2a842c5811f2c1e52f208ac5fd0101044e3e984b3002d04260399614820f1f8c882822d057504064988002800300040f240fd8002086a07dc001155503ce000826081d7000438540e9800236e2073c001283903960008d7681c3000449c40df800237ea06cc0011fad035e0008e5e81ab0004b7b40d380024aea068c00107dd033600086348197000483540bf80024e4a05ac001257902ce000933081630004ae740af80025172054c0012ee1028e00096d681130004bb24087800259d2041c001204d0206000939c80f70004976407380024622038c001206901b6000903680d700043bc406980021d3a032c9c906b2425c56c4063a8920a8c1cd8b3307a90186228913d00f6045487b84cb28be094c9e281371f11016e2fb800280af4424157976680075944001403981ba5bfa010c1b51f520b2a005c6b9002d000e00f800b00062f44010867f007204ac5408263047d0086005803900422dfc0018bd100ae10b411f405780ae005c0018bd127020dba02bc05700062f445ed86bf0042457c5bf405780422dfc0018bd1085208b401c831d059e01f4273852d0a661ccc3d38bc8801704ac54087e3159a00e400588e702562a043f18acd007236ac005403982562a040108b7f00062f4450c8233069a0d4c39e81110d0a108421692c7174100ce119846280075d6c0958a810006159c56640039432000c0108b7f00662f6c00581a31616092c0b68bc8800700cc5ed81d900422dfc01c80170a6a015c16380032171015e01c8021284e090412889ed23e100e6000866d004200e4154805706be4e14227932480af0084019803905522f6c0ec800b058e1b7c3ae836123e100e633691c9083a0822019c10900161dec011c66d0201008600580390ef600845ed80231f1e2f42011c00100422f6c0058605283a008c566803916160ec40058033143211e40344033804600cc5664023800200845ed80390ef6002ca2e8bc91f1e2f445b48a1902562a04119802317420d3439e873f0d0a58042108017005a156401a4023801600845ed833f00460f3c1e6912b00ab43dcb1491ab004a55fa01ac33f24260e841d182a702ea0322010c02117a247c40108bd124d600d4566822d00c100d6000802117a2110422a866d006a09049924035804249ac5e8402d8a92519a010c02101b61afc9a58016804300e40058035005a4464a0a822d0a5a1c6c02f829d132204440108683150100d602b8acd006a016c0328057159a00e4005976d0da20a8403586df058e0154095806315010156005976d0996026c302805526ba00043859765021a06da035c00100b6002c15080652eda1b44265871d05f2235402a937a80b7016c1168057159a018609587e31501016e210803900163f9c50c805f00b65b1c38e84ef16160be41c180f280b74b6436c40578016016c030805701362864210940b00d304ac540405780c2019402b800b0e2200e43bd860526b201a49be806d054e03240ba806b2af501b601c8db11432017c38e82f902e101a626580570e2200e43bd800b017201a4154867b068a298caa3406980d21eb480e9247210101a683f81fd02f24efca284065807214b4815871b0dd21b7491982c680c3002c01c86052232286403082a9054e019436e86df28be0b1c007923300d214b4276900f161604ac540806b219a5a34a288111285101ae0fb954280d3015c0058d492132) (ReplayFast.packedGroup 6 0x58c0b48393031a0cbc57f85ff017e081c9888dda800b5d6c010808f0616010c0c58207022a08a40e7993b0ce600120c5c1bf00420b0485382bf050505264568200804300840e740e985821e02010c6dd0e061c140528673011e0c2c00181bf03fe15dc163820103161824010818d02d2491425e86d905264b5c1038115044e08a2010c673015208040df808f06162bfc2ff8b6521f6081c0a483b122120be47bd8021012a03a20c5c1bf0f0a438c160818d15fe081a047c003037e18349fc82830ce6062c36e857f0efe0eac1608737040e0b1c16180a9011e0524860418b837e48cc25e9505014a07fa047c99303fa023ca7d8703061e062cb4986030806381c0d842cf837e1b7436f95550505093e57f830b09ae5d6c02180a503fe09842de93630c12178cbba41cf837e5d6c02182ad048a0a0c06d875d0cca1b7c85c869f214e4fe438e82df039e0b041e14121824208d63ae8282844f000c0ff857715fe0634128816921a1050ea6d8200810b0c2c04281178c121834075408582060c2c8eb80170a7a171c3214031849e050c081830b010a005cb44967b040e00c43cf8226810b0a0c04292a70159021604292a7008502168eb81ff02060c2ca589381046a08bc21084250b7a475c0ff85770402173c26b8245266e02140c6816921c6045c922860b108a0052042d1d703fe091489885590c160214103900f224614b429f87e502ce5b52127c2ad157d089ea5b911681a7080406980030c1a3b140c6810b8b7a44c2069c2ad01a60a0c97893f881a71334339810b2a8a006c012822701a500c6185824f037e040c8eb80170c0200c402189a505060cec2bc909480630ab46e18030849f475c00b81031fea093c0c642cb8a6e08a2163c2c7097a18a42ec42c78a1e3fb433983ab214e0a0a161c18d0c1a438c10082c30346081a161c2a300be15fc160c3ab0762512410042bfafbe010c33996b5002e0afc160993b04510b0635f811526ca0c2a15fc6bf2f32080410383b1014a07fc21584ce8577475c00b89d10d7e010a15ad71f00850ace11996c70dba10d4c6542b182560632155c12b037d0a8607c81a8853708240f681ee853308a481e8238852310a400b428f87fa005a13ac229046608e201cc0a50071082ead98e3a80730a8cad883d1007101e62998016807300e4151820b075601e47d2828300861994116828f04ea1a12147c0431f4a0a0c3ae8665045a1a143c187810266182436e94ff24ce000c3a586790686566c862413f869a06fa01ccb69007102361d5833f074e0f840b181ab0496066a01cc08d0072155c18e8597027d0236151808d2b12010a046c017011a000c151820b261a3e9414183ab0d6a199433e86810856001c02196e700ea421c0bf41dd83ba0f8c111420b863a0f3c05787a7016a0c448b5873281c70f8c1034039863a0754986829100721ccc8c9872e80730a3c0ea930d0072082c07196fe852b08ec11496f504350a4614781d5261a03c4106428f88721e9c85a872c82f705ec001401f803e633a01ec01f0079010e00f8042824b007c092405f803e017a076c01f01d9084600f8210834b007c0d240c1803e0302145c01f0d1909be00f826e83bb007c0ee4169803e05a2110c01f04410a1600f928c830b007c0c241c9803e07220ddc01f03750a0e00f82c684fb007cc794279803e519213ac01f287d09c600f973e84d7007ca5c4269803e53aa130c01f29ed04ce00f813284bf007c386425d803e46e212dc01f3029096600f930284a3007c997424d803e2182125c01f1aa9091e00f9780848b007c4574243803e226a11fc01f155108f600f8b128477007c5bc4239803e2802114c01f14d1088e00f8afa843f007c5cb421b803e2e1a10cc01f1341085e00f89c08427007c4e94209803e2572103c01f1491080600f8a3e83ff007c53b41fb803e28320fac01f145d07ce00f8a2083df007c4f741e5803e28c20f1c01f17dd078600f8b2683bf007c60241db803e2e620ecc01f15c9074e00f8bf0839b007c5e041c7803e2aea0e2c01f13d1070e00f8ae08383007c56141bf803e2a820d5c01f131106a600f897a833f007c4eb4193803e278a0c6c01f12d905fe00f89ac82e7007c48341718d6a005a0b7c163036e06cc03e81e724a21744bfe41618c5e000a0add4dd0005054e2bd800282a30cfc034414d9b56239a061c32f017d02c6034974b0a1e5e6c28782a3016102e633980b901860a749cd414bb28a0dea075cf1b000501ee03d80ea828f13ec51984f6827f0cfc151839b2b0a582c3798e14827715542fe84cb255504c625e80f78bd2000a06fd46f0005037617e97f2812f19f419f856d012e036619f85ff01ee00d42a5802d098e037a04bc083067e15b421086870d0208b43318543015202fcbd78097203a036401dd37d0069008e01d80228103109c00b40658e6a1a12021c06500860532032cbe501022b6409880650276020602181a31635010e032803d807a27240218a2900ef07a40fa4043808600f44e482e902a100f6021803d17fa0f7403b85ff01ba02940a38bb30102026c5bb806b0caa0a546a440dd808600f45fe8077015e2fe4514830107ba0f841d5833f0746052c040404395b200f41ee8bfd008603741ac94d881bb00f402180dd17f9010e01e83dd0d662b642ee803d17fa49d44e4403d8256)))) (q (q (ReplayFast.packedGroup 6 0x22205bc11701f61eb405b82c303ae45ca05bc0fb022e032407780f1016e051c91f91e2828f48fc1d240c9819220ec0ea958d000503ee0fb90fe818f051c0fe82c081230b440d2833c80c307bc04e88ff040d017e2bb82e6809f475c030403d8c06052c0a982c105a651ac0fe91aa80030cfcb2c965502f20aa400080fb1dfe04bc19f83172742198c33694430086055c9314001acaa0aa419f803d2a3a1b34162947b07a200f4a8e812b05da000436e8fb5009e010c0a6812b052a017c21682e680bf0a0c021866516561a04131821c80030cfcb9c88a72caa1b3c1538267012200049ac84fd228648dc063403d82562cac0a681a305da01acb2c814b2caa0a9c14981630c121e1c01e82670086422c0fd8075026a07fc1808a5e807b04ac1e88b2b00be422c0a881fb00ea04d40ff866d0ce600f406d8fda85db0534b2c814b02c61dd4301951b0c12422c173c1a503f5062e168940c83030284001818103160322161c14b022e0b0a172d585074e03fcc3b42e1823e095c16fc5bd2979031606280bb2a810b6684b82d903390b7688281c685b30b640e242db801a010a16cc07f038d0b1e0f288ff03bd0afe0df96c3020508ae0df8123033d0616081802f045105c60a981150b3d055e14181710085052628b8066827303741038157029245542aa854b04560fc40ff82510272005c72e41498042055c8a280c1029206340ce8111257206120abc0dd040e00840ab85fd2581055e3d588c5018219646ff81848293079c32c8157031e010c0108149018208a429685610522139a0abc021029208a406e8207272a06fc0f38193031a040c8538283216e4dfc2109335084209849c280428293008406e8207272a06fc0f387ab22aa17f4838865d020614b42a590a7050608ac4cf814905f261fa0a4c1030e3e1b747ad40dd8042064c0a48103261e00840c9814902060c040ab80c101ba0ae414983ab28fe06fc1d889230401052601081570182063459581bf057e06641f1816307560ec40a442bf804203740c7804302ae030411481e72bc60a4485b84e6851b1e7436e96f10f29055e0ab8103051a07a40c6428d804251040c94157a9d203760c6830b01ba055ca658111051a18f459581bf01d61834b5085d5137607fa146c30b031a0084b25819282af063418580210326583411440dd82c60372071c0a10005037618580dd040213040c640dd831a0c2c0f6802103260374a6c81be81bb0e3418581ed165600c4081822907ca0c046b183912c1900860c680051656040c01b822901ba081c15f82c7061614dc07180a10042058c0018115250a07fa010c0dd040e00140c68021057e0b1c18580e30142493403e90872ba6055c1d582f9051a1e5a163d47f07564eaa15fc0051656040c01b8229031a03741038609009a18941854157a97e0afa06ec0dd02ae001206ec005167e03720a0d75b00850376002879f006e0294163806a806f00841008005031a00dc3cf80cb23ca016c0ff816506fd00de00280dd006e038c0a042d78142058400140e3840e0c2c0108201031a6594052825081bb24b4002403789ae001401080dd006e0c2c08089b3030d03763cf80cb00b665d40c383cb0f2500de0108201000a2cac081818d2452058c1568245040e532c0f6924d006e038cae980dd075e0c0c86f85310c8e182430580a10b61005e2e0801685ab14f400b42d18b72005a167c6bf002d0b1e2e78606830f173c0c341898b9e0622001c5eb00050b0e2f68002858317bc00142bf8be2000a144c4cd0005093e268800282ef05dc00142278bce000a0fec4d30005073e30f80028363176c001418b8c5a000a0c0c631000505f630e800282d30604001414b82fa000a0a3c587000504862c48002822f17e400141158bea000a076c5f3000502862c0800280a7014c05040e98ed203b2072c7690295031e8118458811f031c9d8405f8e92455a026c1ed2ff90086002804d00421b74484813d009f08a41418b2b0206010c056950f1b4e098490e830a809b0014595810312120a0c2be83d32a2e010a010c0051656040c4848283054655c493386d700861d243a58679074e0cb4595810306c6543c3c7842104c21dd42ce4005800a040c02686dd004200e4bf04021837e5d6c0028103261a081c100804f0616017c00180210762010c3c18117083e02941308685045a0a24843818c80bf0ec4b1c87370241013e0028103261a081c0df82010762013436e80af031a029407281ff000605a42bb839726b61762026c00502064c3410381bf009a013c18587a700be03f410083b1031a1e040b4932c80bf001408187a72eb6010c6c5803f1b260a0c56f82610cca5cea027c04d00060014081930d040e06fc2bf83ab07625bec1728200809b00840028103261a081c07481be8043001408181bf0e6e1d741419593098a029400b80e5045207fc8ae830a800b5d6c00280430042073c339804d002e1afc8af82290bee0b3c4bf84cd09921c6c29685732872051c0278494809b4d2c0e74021aeb600140218021059e026c2668621270e5db4210852d2a1e1c6c38f82830d7e0be400b847320810086bad8043045200840268016804308a40028637040206fc12782072eae4d2c14140058042023c1858003037e5ca400286df00be0a0c14982a30ce648cc10084bd014a07fc90092450efa) (q (ReplayFast.packedGroup 6 0x740f081df006a076c09581bf2966073415d82b3058e0a0a01ac01d025600f200ec12b006a015400e40358256010c05785ff00d60044033808f016e52cc08180b3001e0cfc01a930f01b240741d58072811f010c8eb80af00ce0044a5380a70166529c141903d0021019e05780d100860044103809d0466019ca53806da9620a0a033c043002208cc231842101b1007605780d1029a00440218067046609c4103944103ce0072033c0d1015e00440338103040e0c046f54067802236ec1a681110e7a03ec0a280b6807b00440218001037e08cc01e846280ab1d2c0338055073e1b6202ac33f00a9019e0a680d10bfe02d40018011008612f403382d300aa1d34197833900da02dca3e80be80db15dc036806f845209d41a6406d885a57b49a784e480cf12f4001816300ce491405b4067825603440b184bd0bfe02d40018011008617642eb85750c125c7c05f8207217e02ca02ec02b05523f8c36c852300cd00762ff805502f2000c05a877b029a01b400e8b391ba23f8c1d086d905ee0174291807b0836019a00ec12b0a8603442ff80b500860044037801d011e165429c80bfae3e040c103818506020b3c390408f8bfe02d4001805502f201b40ba81630ef6053405b908b0c12196492292e3097a48bc0478111131a0164a85406f8bfe02d4068800300aa05e403681750022010c015806f23a203ec05b406f8ef6010c0818207016602fc167806f018619640a4808f1319030e03896b8817f0c04b6387210dba14b436983630cb102ce0818283015a252a036c0430e92198c33986790cf624cc59c909506ba02dc07d8261015a1a0202ac5ff016a010c008814d05a60e9c14994ed00d601543048651036a376c03e92e5017e035c33c828306ba4fe40814055829a01b42ff83a707460bbc001865916ca015433986790d9a1b442958475176e055c22c8059250d01560628055012f0b4c05f406d8bfe01b46d14055ad9e1ee4089403d884210b499a80b6807704ac1034011829a00ec0088179007a000c095819300aa08e404b8a5503f603642108136812f19b4560868f08aa00ac8798265055259fa02aca5500aa2bdc0214055825607ec2bb80e2807700a400e8679067e02fa008c03d0bfe053402a8239210200ec0d981b703f201b4008813b28be4f2c4c9828e8023053402a8239007a17fc01d81b7125a079484082d3016a07d400883ab006a429c00782828077053401e80550472020c8408097215201b401d4097829a00f409582d300aa08e422982210bfe064c6ed80970cf2030c1a74097807a17fc6ed814d05a6015411c845303f604ac11081930056406c059804306a652ec33f8096816719b40594055829a01540f7803d0bfe000c26b815103f6048408881b32da2079c77392ad07c504860a6803d0256064c00185ff016a07d40a881fb069e0cbcb2c83a303ca0eac853812082a304ac0c9858b0aee08841a995ed045a051e9358042826f0884a5d410b80ce34ba02ac203007b068c01e404f9abe013a01ec14d000200f43d680230086042c296812b0326052c02a814d007a00043d68023008604ac0c9814b021614b40f98775047201e409b82a9028d052e05b802d01f5051e99c8538826f0cfc0a6800103e6000cb7e81e48217053400081f303ca000c30681ef03e2191a01ec14d0002020c0019217016e15dc11c81e5067e04dc126803d021619b425e86d905520b1209bc14d0002020c90b80b70046010c07d808882174de40f9403d829a07940f981f5067e042c01e963d02433bfc141410b829a079402181f503f610b437482830ce605442ba8d4d0b2103ee0a683490b16000c2bb94b30472038e11095ec818f198c39a84ae816f05340fd812b03fe038c09a80b70506031c0688075060203ec0218233067e36bc0a6930f03f503ee05b82830cd6509c120833f058902de0a681fb01c604d400081cd0eba1b7c05b80d100ea1e0435083ab00860cfc1d181791b1a002cb6340e3829a07ec09581ff0002073400180af0046001c021860d01c65c9cb7440c78ce600040e68003000e183406384bd0da61b7409b8784818f000400181cd000e18342e9857502a102de00380030002073430693f6805b031cadc814d018e02dc0418605011200043d68023008603ec0f980070466118c1a9833f0842003408883a305c600b41aa40fb829a000404187ad0046010c06380892dea038a078d4b30085038e0a68003000207ec0e696e9065e1ce450f83a2818f020c044814d000600040b181a30f5a008c02180c701c607ec0e696e90c1a426a071c14d0002020c3d680230086000ca5996a103c9031e0f98007046615dc23185d90842003425e85570fc9022600180010112031c04181a30f59000e0a58002818f04ac114808902060c2c0ff814d032615dc0d18207018e03260b68042811304ac18581ff000206fc04481632d42052a044c14d0002008c021812b03fe000c2bb80890452031e095830b03fe16f4b01408982560c2c00081bf0c1a042c0ff4003822e01ac04480c905a6031c001874d02420e8c1d3802b05de53f2001c11701c6031c00186511bb602ca071c7490e963c1c16040c9822e073c0714089822e01ac00080b70112093c16182c10a520e0205bc2a7074e0e943a599348113045c06382d3016e06cc6ed90f300560e9c09082c10da2) (ReplayFast.packedGroup 6 0x14c30080a50c06010c08a85fb015a12d40c940ad815a02dc19f83a32b720e9c1d582932b6e077205bc20104ae07ac08c82d8815b05946f487e30181014eb2892b7017e014c094812f015a02946e1938c815b014c95b812f025202b43ac9666815b3c9c05292b700a604bc2bc80ad266a3c243b080b70b6502b60528053256e04bc05f81110af2031405691b7035e1d8436380b782120dc4a1840ad80860a4424180c7016e02b406140b7816e07ca063c56904be3e8a062c2dd0451030e0c99105038902fe0168053a56e014c90340b780860c2cb608256815b2cac15a81bf045201e432186090c1a04c42704067ad82010a02ac03d045219f40818193048a0c0402a8283015a019c7ae950f29625b1c3909123061607fc2108423085e136411786e10a7604043d281672501015601e810303260c049da80550e3e1b74c19403d816e040c0c981bf007a4fd4103403d83260e340df810304060c2c01e80d303fd02de0c9838d006202dc1018206816f064c1c680310c4a0e34018879d02060a34b6388e104f102be0c9838d289600c200ec1bf003a02bc09c40b38f061d7478e8282803b063c1d5801d040e0c9c880401d81ba0ec400e8200811f07fc18585bd2c06164420b804280e707fca5b80810b2101be0028b2b020607fc1ee806528f60c2c2bb8073022205bc92284bd200e0a0c94f80432b3a52dc037407383fe57b42c980432b3a52da026c207031a0374304804c80db04d4095810300ca084c10f95a7085a020c021406180c2020c021806500da09a409a825d297501b6032806d043208ec11c952705d2071a036c065015201cc047806c81530824ad481fa811f08c411b822d00ca1dd4039828301b6543c7ae9123084604cc0bf817301da64e41758811052e54f40e081a726c101ce3ba900711c2242425e8609036201cc90081c080c3088c03281ab0256020c021808f03de08cc03095b70147292c141408f844601940d5808300860294ad4807481070194095805f010606ac1118207047a0274935808f03de028c97b823e811f49ac116964709e656da041c05f02560194041810304520c2c047816d0325023e09580208107017c33680650eea159c0548083011e06a2054c257011f546cb2c80f32ca9020e0f6805f0eea421c1d587930c12191cace825e80e3596c831405f8bf603b4041808f016601c4054805e816704ac336806507ee06ac1258223047e04f477297ff03dd01c604780830bf603b403880a980ca025c05180a78352048c0e040a38cda02c4b628dc4812f19b41a78353065e08b4058869105f60702038c08f010604ac33680650bf60fdc7728071043e084c13497ff03e901c6032812b0bf619b41fb877500e21e4c1d5930f0eea546c0e2407180ca3b9407685fb0cda182403885d3097a472414996bf047208240fd826b044a569a047c0ed025617ec03280210206081c06e805f032603043048301057213cc2e94083825617ec07680650ace00840c6820701ba017c5264073a402175c0b2817e80cb045c30285ff0c06000c039812b0106023c2ff80730006025c032823f2da6095a032c5ff0256025c09281170bfe01cc04b812b00ca0ec410393470479025e30180730006045c0e08075039a0ec4032408f9656025c044808f0615025e03a8007026a07c4bfe408f81123bdc12b405580aa0c2a041c5ff0c0604ac302829480cb1e0c11a87830e6e0192039c12b0bfe045c04180730c1a000c12b823d07620c2c14383e109861f8c15781f281071dd430486030f260eac0958b2b022e18140418089211201d2044cb2b02564d1c103805525090216040818a810717fc001823d04ae0c2c0f1930f098607ca039c5ff022e180c0e981cd02564d1c0df406f81025032032c5d302361e1202ec1332701008e16895488007000c000c14d0002008c016400380020cfc00183a3075600b4adc805d07c6079c336833f000600b405480a315821a3c471809680bb078404e90a7050619ac06a80a9159d013e92284f3056d000e027833f0146000a027c66d0059000e0bc817502c6013c05b8003029a0004016805d2cc63e3c0d187ad2116491430484bd0a9e00ac0ca917b072a4f0c32c405d82f2000c01681bd00b9013e0169019025600b4072806501a2013c01680652b72000c33681790c0615e477997bf00b9019690b802d000203943d68011257204441a982072de6040a016c065005a04bca1a402d8256000c000801d0022010c05b80a7005a01bc3428233011101be39e80c700dd00b605b812b005a010c07d826080df06fc119813e80cb05340d1812b003a01cc339802d0022010c000800301060cbc879806f010a1eb490b80b70112023c053842d0466019425740858ce6623437784150d4d020e0168003010a035c039c283005a010c09580731656000c0428083016e15dc047875d0e82029cb50832f04a9029e00e8043002252cc185408f803a010c0a581be810b0094014867b00b9020e8d586792c3101ce095801d005a068c0218011029a00043d692170506018403983012962036c11982be80e7040c12e91e880cf0c0406d8f22805b007401681a3003a020c00087ad0af2497c033872321ee55fc012897c80cf497ca2f897d1d56435a02ac2cb020500f68eb8d45010a06fa01ac30b0b7a07fa00ec0110086053400080af01a2))) (q (ReplayFast.packedGroup 6 0x52fc16b402b80561e7401f8026805700ac022800300610116023802b023e52f42de8217008a068c11e4047805600c677b82e0805704ac00381a503f600ac128817f220a0704b2d846680575d6c02180270256000c0e091050fc604441168031017a07ea013d115003600ac013863902560a5201cc421085a0142015c039034a07ec02a802b004e012c02480471656159c02184c307564d2c13e8f231b4e07c4780405580ea00e601580270096011c2b38039008501361259104809704ac025826100865674024404b8056009c095804d040e08a4023886b097a012c0378193005e0322025c0270c7204ac026806504520584047857501ed012609580270c72011c0248229009a07fc0398065010a02042ba8161026221aa024c02b0ace009c31c8b2b04be15a4023804308b201641678fde808f009c0958b2b0206011cb7a8134808f011c0958b2b020600ac1988049069d011e0138b2b0036022409a40279656009c0f1801b008e01b447c40479656009c0f191f707561894080812b020600ac08e9491042500be595812b00aa081a013c05f0256012c185802b071a44140888027008600bc38098cb05260a1c1d581611f6900be14180db00ba543c0a981152c2d009e095804b0616011c01587e3045a4414088805f005e2cac041806100d6154c013820d1dee075c0e880df000d0186025802b02560c2c882801b003d017e017804b00be0a0cbad804301b6006c02e405fa00e4dacc57404b8f3a00bc07e812b00421e740178047055a2cac00d806100d500be017804b040607cc57b804311fe62ac141404b8256080c185402f825600bc185802b02562cac10380550096010a017c02f03e608f40318043046623fc051900c805f00bc032805f00c7159c015405f805604ac02193b50506036c47f82992a1e441494f8421022216940fd402f805604ac017804b00864ed414191050fc6044413a82330152543c21097aa80971e74595805f21dd00be1c6821b03e608f410b9105054a01fc00f804330d200ba015c02b0052012a026cb2b0256040c026822880a347c4021404ba22a00ac595804b0386071412b96ed047d00be017937f09c6108414884bd008647243488b012569012e01581c51656070c1018583047d012608881708057630c00d81c70256080401581c10aee012412b879d01fa029c04b95ed008501260e08b2b038e070c0a08039885a4a7c435949b050500aebad80433186071c0158b2b038600e4c608282807300e47ae81c08073054c08a92a92a1d00ae59581c304b662dc06d4027836635ec0dc817b02ee229c04a92b52e5207f40154019807200260a6833f256600246d8801901fe0144013401980125bfc6d8827f00125bfc151960b1b620a0419f801927de03bc94482732fd500660048db1067e4acc0a681050492009a004c2a32892053403e80190012424402480990116082c1a582f9011901260a6800900320cfc95982a32c16009c086810500f6551cbf5804903424fba024c27b04ee5162013c33f25660a8cb05958712660e3caa3816b00f5002619f92b301fe451c025802b126600240584019867e4acc151814d003203fc172804b01c2089c1c74019867e4acc151960b029a012400c802702d2018c04f80bb0215018e024833f25660434a2483690546024c9098063098e41b436b404985460534024800904a634ea024c14d067e0a8cac3944906d202c491689330116081441340418256001201cc039289100a60018014802f016c14484f6802b01241a4801b04a2006c0248015034600a402081e5034607bc0fd820903ea0cfc0f4807107ce0f8c17c83ab297a005c2b095e50a820e8ca56808680e307a40fd824303e635340af814f21125abc6d996d303960ecc28382cc80530054024807100ee063c014407784262b6c04e407180e208f403b821680e3006c03882df00e901c6142815d2dea05fa020c01500922cac06693b703ea084c04e81e304b2057200ac049069201040248353002a02ac02440418036094200ac1a3003607ec1048049002a4edc0f9829b00e1005600d804904d607ec121834903ca07241a78353297a1084020873d06660cd41168691008619fc006842526960054141882527f24f4c34e40ab845a08cc0a340a58d22010a03cc0eb05121824968405384560732024c12b0346006c10380dd0c1207fc0c681930092040cb258301261e510418583ab02fa422c0b18191117a0e92024c01b01ba18240ff818d04a207a4b69819d061601f4060820f05f605f2018cb2b046600c2014cdbb0085009633286852a1e09c200dcaf70256014c3ba832b0092006c0128029271901260528579053e014c30080a50c06010c08a85fb00f2058c02480ab050a06640cb8119018102ae05681a3031248a405540ad87760f140c3407980a61804052860300f24dccc5692c68093180c052804880f3014c0528603008602fc03c8049831a01241044079814a014c2fd8603022a180402180ad04ea02dc119807f0616030c088896909ce4ff403c40bf80a6180c02181150bf602fc06280490319031602985fb0c06045430080a5017e010c0568275046601fc18580c3022225a4087802b09ce060c03c40c3833654540b282072b72080205fc0a5016f07cc0c980b7220a0d3c0e2832f0e7259641d18a1f03c902de052828a815b) (q (ReplayFast.packedGroup 6 0xc000812b004e032c30280368007002c003800d038a00040028257000606a4053800f045a53d403e9248801b068c000400b855a00a40078007000a095c0e080030352002c0e381eb32b5002e00381c1000a095c00180a70012002c0ec8349042208b474f82d505a2008c9cc807880170d240038211045a001412b8009055a00040138e9f01220b54a1386430506182400598b32a7d001e001834904a24412001c02b00065d6c0218003029a001c0e0800d038e10b40008aff04ae16f4a00400d8006053400381c100020c6446a822d2ddd001e001810725ee000c000831900122bfca7a82c9053a53ec14991c122060eac0b1800d03ce06b477b81cd000e08ec8278180801b10043ba96bb2209000e00690190006003a006c02d001a003eb7787e30381003601680430466071477b81fa801300041c1800900020c9c73480e6801300cc3bd8009009600a2004c135038604ac77b8102800b080c000c001001a18f4007800500020034109809d04d244140e18009004e24b40f1965b2995003e0008005001a18f413491050052070a006c00d001e00440028048801f00441a48005001a092c0009105047e630c004400d800a0044009800d001e0064023400f800a003400887e3001e537c00a81a8801b004c0078005002208b40068029045a0d2400b95272b4e071421086910421005e0cf81a927ea0822006c0130022001400c800d0542067a006c01100260064007800d02465384a9394bb0e7e071c21095ed014900360088013001e048ca7094bb003a1cfc210869100860034a038555002d00760918019000a0d241ff803e802700ac008400f801e004c116801d004e0f4c014401d802608b40078011000a05fc000800903f60a940a34013802200140bf811906a5003e0088349000a05fc0e0800f0fc60734116801305f20c040fd800500625f9ca9e401387c2574c1d591f7000d004600282b1007604ac0028021032607a4a20400f80ea00140bf927503fd001600f800f004e00140f081cd03b600440f2830100ca000c0ec930f2882079c00e87e3201a0af40df839100fa06e4088812d024e004c4998043009e02848ad401d801e009c00281cd0022079405582aa802300640ec812b1dee06fa002c12b005e0074008800f004e019400281c5032606ec28f4005806a0074008800f004e001401c81c100b2098a01cc00f004e01940028155005d00d6017801d0022003c032822902aa071a017c01d002201d411f812b1dee081a00ec2ad0052007401d823f01561f8a00ec003003e0074007830107c20ec412381c70072098a00ec01f00064fd400e400f803e00bc007812b006a011410381bf27ea064a022c00f1dee00d4007802f003e073403a93f503f500d6017812b001e041c002400f825600bc000801f001e000c6e181c5000608fc10080350ce60114136804305664db412d403583b20a0c36f86a100865b1cace800a801f000c01781d9003e5d6c021800f0506036c36f94b1045a4dc446a400f800608040e080352dea095c05c800f16ca525c48a40358136000c100802f047e01941168fe72f6a19cca348111253a09b41be8b4d00d100be001812b005e00ac100402f82560004015820703fe00bc04d947b061600d494296af2da6033c29682f90c12056cbb6941502b22352017c12b005e02bc021401f8002007c019c12b020600ac0ef401f800218f4000809d00ca000c0aa81c2803b04ac1004001965604ac026801d003e00cc0008b2b037e0804cb6830a80670c2c00281bf031a00a40a1401f809a0144019801f06622cac3f18263039a015c0fd4051803e01440008263038101460198029003e0704ad381a88067007c1318b2b00320144026401d809a04ac595801d03fe00cc0fd801900a3016c0e04033803a04ac0ff818f0086007c019401d809a04ac5958051037e014c10083b1165600140df801d0c1202ca029cb2b000a00a2028cef7031e010c02880650169014600f812b1656569c23181a9046600640e4404d8256081c03a8263003f04ac00f8207165601440f78019047e013400f805103de01d402a80590445014600f812b040e10840298001047e01443f140538256007c10382ad009301d40d59527005208fa00fc4210256007c0008049038207fc02d805303f5016e59580f90399014e0e0806701d21a42024c01f0092014c0958001165606fc10083b132da0f8418582f92291014e00691bb00850126595801f0002012402a805300b3108421694d700850156210975b2be20b6a029c1db01f2071a024c01f2dea0004024805301e2063c10a405380221f8c0e24049adea10841168691008610b41198239009207ca028c22d0466029200fc05100a60154095801f2dea063406e81ed0c1216f4322405580a6063c021842d001a0144095825100aa063c02187a706a63ac413a40558f4e08a40c6919503d2553a00fc12b0616007c882802904ad014e028812b165607340bf81ff24ea00a40e0405182562cac00c802100a207340e0927502fd01465958019025600840288053014e06a4209835280a704ac0109105165604ac029802080a32cac00c812b00420144882805381f2014a028c257031e010c51a800c8097068c00440499656079401481c5262237b2023c7e3014e0d4a022c997159d00fe00f80f48063009c02d81610142) (ReplayFast.packedGroup 1 0xc3b7800080070e14000c01b0256000c0048711000a0004014820115ee010c01e8261004a0a0c1c18203269609ba002c0030082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40981 : (runProg 6 (evenMask 217) (s40981,get4 s40981 0) p40981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h107 h108 h116 h117 h118
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z7839 u108 108),(R u1 Z3 1)⟩,⟨Z800,Z5266,Z800,Z800⟩,⟨(R Z1656 u94 94),Z5867,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6972 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z268,Z4071,Z268,Z268⟩,⟨(R u84 Z1008 84),Z5395,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z6306,Z1819,Z1819⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7191,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z421 65),Z4570,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,Z5612,Z1197,Z1197⟩,⟨Z1977,Z6610,Z1977,Z1977⟩,⟨(R u117 Z2862 117),Z7462,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z644,Z4983,Z644,Z644⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5731,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6814 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7694 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3609,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨Z2430,(R Z7000 u28 28),Z2430,Z2430⟩⟩,⟨⟨(R Z296 u69 69),Z4251,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u117 Z1056 117),Z5417,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1835,Z6374,Z1835,Z1835⟩,⟨(R Z2639 u179 179),Z7230,(R Z2639 u179 179),(R Z2639 u179 179)⟩⟩,⟨⟨Z457,Z4654,Z457,Z457⟩,⟨Z1223,Z5645,Z1223,Z1223⟩,⟨(R u71 Z2018 71),Z6686,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7508 u108 108),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z680,Z5010,Z680,Z680⟩,⟨(R (R Z1495 u94 94) u125 125),Z5766,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2186 u108 108),(R (R Z6846 u28 28) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3301 126),(R Z7742 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z5340,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1744,(R Z6086 u108 108),Z1744,Z1744⟩,⟨Z2472,(R Z7097 u28 28),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z329 71),Z4422,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5546,Z1105,Z1105⟩,⟨(R Z1894 u53 53),Z6450,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2680,Z7295,Z2680,Z2680⟩⟩,⟨⟨Z493,Z4703,Z493,Z493⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5669,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2052,Z6752,Z2052,Z2052⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7563 u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z713 7),Z5040,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1583,Z5788,Z1583,Z1583⟩,⟨(R u12 Z2257 12),Z6885,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3353,(R Z7760 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z941 u20 20) u27 27),Z5366,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1763,Z6166,Z1763,Z1763⟩,⟨(R Z2506 u108 108),Z7147,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z361 71),Z4474,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z5584,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6534 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2831,Z7415,Z2831,Z2831⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),Z4940,(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R u91 Z1368 91),Z5696,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2073,(R Z6783 u28 28),Z2073,Z2073⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7639 u108 108),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z749 71),Z5203,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5838,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2332,Z6903,Z2332,Z2332⟩,⟨Z3424,(R Z7812 u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R (R Z7851 u108 108) u116 116),(R u1 Z7 1)⟩,⟨(R Z807 u76 76),Z5272,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),Z5958,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,(R Z6982 u28 28),Z2401,Z2401⟩⟩,⟨⟨Z284,Z4091,Z284,Z284⟩,⟨(R (R u84 Z1018 84) u116 116),Z5400,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1823,Z6326,Z1823,Z1823⟩,⟨Z2596,(R Z7200 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),Z5629,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1987 7),Z6626,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2866 117),(R Z7472 u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z650 u69 69),Z4989,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1435 84),Z5738,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2128 121),Z6824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3246,Z7700,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z5301,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R Z6022 u116 116),Z1724,Z1724⟩,⟨Z2435,(R Z7033 u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u7 Z306 7),Z4274,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1067 117),Z5519,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1845,(R Z6394 u116 116),Z1845,Z1845⟩,⟨(R (R Z2661 u116 116) u123 123),Z7240,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z473,Z4667,Z473,Z473⟩,⟨(R u84 Z1227 84),Z5653,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2023 71),(R Z6710 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2924,Z7517,Z2924,Z2924⟩⟩,⟨⟨Z689,Z5016,Z689,Z689⟩,⟨(R Z1499 u125 125),Z5771,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2228 107),Z6858,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3305 126),(R Z7747 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z5350,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1751,Z6114,Z1751,Z1751⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7118 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4439,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5561,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1902,(R Z6486 u116 116),Z1902,Z1902⟩,⟨(R Z2692 u20 20),(R Z7322 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4721,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1288,Z5681,Z1288,Z1288⟩,⟨Z2057,Z6757,Z2057,Z2057⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z720 7),Z5045,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1588,Z5821,Z1588,Z1588⟩,⟨(R u12 Z2261 12),Z6889,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3373,(R (R Z7765 u28 28) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3822,Z141,Z141⟩,⟨(R u91 (R u84 Z948 84) 91),Z5371,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1788,Z6186,Z1788,Z1788⟩,⟨(R u57 Z2516 57),(R Z7156 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4491,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5588,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,(R Z6550 u28 28),Z1951,Z1951⟩,⟨(R Z2848 u53 53),Z7428,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z618,Z4947,Z618,Z618⟩,⟨(R u91 Z1373 91),Z5701,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2077,Z6787,Z2077,Z2077⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),Z7652,(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u12 Z770 12),Z5233,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1637,Z5844,Z1637,Z1637⟩,⟨(R Z2342 u125 125),Z6918,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,Z7818,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z5285,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2411,(R Z6990 u116 116),Z2411,Z2411⟩⟩,⟨⟨Z288,Z4111,Z288,Z288⟩,⟨(R (R u84 Z1022 84) u116 116),Z5405,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1827,(R Z6342 u116 116),Z1827,Z1827⟩,⟨(R (R Z2612 u116 116) u118 118),Z7206,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z440,Z4623,Z440,Z440⟩,⟨Z1212,Z5633,Z1212,Z1212⟩,⟨(R u7 Z1995 7),Z6642,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,Z7482,Z2878,Z2878⟩⟩,⟨⟨Z654,Z4994,Z654,Z654⟩,⟨Z1461,Z5744,Z1461,Z1461⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6831,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7719 u108 108),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,Z5312,Z873,Z873⟩,⟨Z1734,Z6046,Z1734,Z1734⟩,⟨(R u107 Z2440 107),(R Z7051 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 Z316 7),Z4306,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5525,Z1079,Z1079⟩,⟨(R (R Z1865 u108 108) u116 116),Z6414,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2667,(R Z7261 u108 108),Z2667,Z2667⟩⟩,⟨⟨Z485,Z4682,Z485,Z485⟩,⟨(R u57 Z1242 57),Z5658,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z6731,Z2038,Z2038⟩,⟨(R Z2928 u118 118),(R (R Z7527 u28 28) u108 108),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R Z699 u94 94),Z5029,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1557,Z5776,Z1557,Z1557⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6865 u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3319,(R (R Z7752 u28 28) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5355,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,(R Z6130 u28 28),Z1755,Z1755⟩,⟨Z2490,(R Z7131 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R u7 Z337 7),Z4450,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5567,Z1129,Z1129⟩,⟨(R u117 Z1911 117),Z6502,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),(R (R Z7360 u28 28) u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u12 Z551 12),Z4731,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5686,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2062,(R Z6762 u116 116),Z2062,Z2062⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7593 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z5050,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1592 91),Z5826,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2310,Z6893,Z2310,Z2310⟩,⟨Z3380,(R Z7774 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3854,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u91 Z961 91),Z5376,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u107 Z1793 107),Z6214,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2542 121),(R Z7163 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4506,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5593,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,(R Z6566 u28 28),Z1963,Z1963⟩,⟨(R u117 Z2853 117),Z7439,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z625,Z4966,Z625,Z625⟩,⟨(R u91 Z1381 91),Z5710,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2081,Z6792,Z2081,Z2081⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7669 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u12 Z777 12),Z5248,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1642,Z5852,Z1642,Z1642⟩,⟨(R Z2347 u125 125),(R Z6936 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,(R Z7825 u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5290,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5990 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2426 u43 43),(R Z6996 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨Z292,Z4235,Z292,Z292⟩,⟨(R Z1049 u53 53),Z5410,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1831,Z6358,Z1831,Z1831⟩,⟨Z2623,(R Z7217 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u12 Z452 12),Z4643,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1219 84),Z5640,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2010 71),(R Z6666 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2897,(R Z7491 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4999,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5752,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2171,(R Z6841 u28 28),Z2171,Z2171⟩,⟨(R u126 Z3291 126),(R Z7735 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z5333,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1739,(R Z6062 u28 28),Z1739,Z1739⟩,⟨Z2454,(R Z7080 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z321 71),Z4383,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5530,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6430,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2672,(R Z7279 u108 108),Z2672,Z2672⟩⟩,⟨⟨(R Z489 u76 76),Z4698,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1268 121),Z5664,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2045,(R Z6744 u108 108),Z2045,Z2045⟩,⟨(R u57 Z2941 57),Z7540,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z704 u94 94),Z5035,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1579 u27 27),Z5781,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2253,(R Z6876 u116 116),Z2253,Z2253⟩,⟨Z3326,(R Z7756 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z5360,Z915,Z915⟩,⟨Z1759,Z6146,Z1759,Z1759⟩,⟨(R Z2502 u108 108),(R (R Z7135 u28 28) u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z341 7),Z4462,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5575,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,(R Z6518 u108 108),Z1925,Z1925⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7403,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z559 12),Z4931,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1336 u94 94),Z5691,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2069,Z6779,Z2069,Z2069⟩,⟨(R u57 Z3019 57),(R Z7629 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z742 71),Z5196,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1598 91),Z5831,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6897 u108 108),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3386,(R Z7801 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4055,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),Z5381,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u107 Z1805 107),Z6230,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7169 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4535,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5603,Z1182,Z1182⟩,⟨(R Z1973 u118 118),(R Z6586 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2857,(R Z7444 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z631,Z4973,Z631,Z631⟩,⟨(R (R u91 Z1391 91) u123 123),Z5715,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6800,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z7684 u108 108),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z788,Z5253,Z788,Z788⟩,⟨Z1652,Z5860,Z1652,Z1652⟩,⟨(R u126 Z2384 126),(R Z6955 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,(R Z7830 u116 116),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R (R Z7844 u108 108) u116 116),(R u1 Z4 1)⟩,⟨Z804,Z5269,Z804,Z804⟩,⟨(R Z1658 u94 94),Z5868,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2393 126),Z6973,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z269,Z4079,Z269,Z269⟩,⟨(R u84 Z1010 84),Z5396,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1820,(R Z6310 u28 28),Z1820,Z1820⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7192 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z422 65),Z4571,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,Z5615,Z1202,Z1202⟩,⟨(R u7 Z1981 7),(R Z6614 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2863 117),(R Z7466 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z646 u69 69),Z4984,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5732,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6818,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z7695 u28 28) u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5297,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,Z6010,Z1718,Z1718⟩,⟨(R u107 Z2432 107),(R Z7005 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R Z297 u69 69),Z4259,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u117 Z1058 117),Z5509,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1836,Z6378,Z1836,Z1836⟩,⟨Z2651,Z7232,Z2651,Z2651⟩⟩,⟨⟨Z459,Z4655,Z459,Z459⟩,⟨Z1224,Z5646,Z1224,Z1224⟩,⟨(R u71 Z2019 71),(R (R Z6694 u108 108) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2912,(R Z7510 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z682,Z5013,Z682,Z682⟩,⟨(R (R Z1496 u94 94) u125 125),Z5767,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2187,(R Z6852 u108 108),Z2187,Z2187⟩,⟨(R u126 Z3302 126),(R Z7743 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z5342,Z895,Z895⟩,⟨Z1746,(R Z6094 u116 116),Z1746,Z1746⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7107,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z330 71),Z4427,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5549,Z1108,Z1108⟩,⟨(R Z1897 u53 53),(R Z6454 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2683,Z7296,Z2683,Z2683⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4705,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5670,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2053,Z6753,Z2053,Z2053⟩,⟨(R u121 Z2951 121),(R Z7568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z714 7),Z5041,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1584 91),Z5817,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u12 Z2258 12),Z6886,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3357,(R (R Z7761 u28 28) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3795,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z5367,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1764,Z6174,Z1764,Z1764⟩,⟨Z2507,(R Z7148 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z362 71),Z4482,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5585,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2832,Z7417,Z2832,Z2832⟩⟩,⟨⟨Z599,Z4941,Z599,Z599⟩,⟨(R u91 Z1369 91),Z5697,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2074,Z6784,Z2074,Z2074⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7641 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z751 71),Z5206,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5840,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2334,Z6905,Z2334,Z2334⟩,⟨Z3425,(R (R Z7813 u108 108) u116 116),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,Z5274,Z808,Z808⟩,⟨(R u1 Z1672 1),Z5962,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2403,Z6983,Z2403,Z2403⟩⟩,⟨⟨Z285,Z4095,Z285,Z285⟩,⟨(R (R u84 Z1019 84) u116 116),Z5401,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1824,Z6330,Z1824,Z1824⟩,⟨(R (R Z2607 u116 116) u118 118),Z7201,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z430 65),Z4583,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1208 u20 20),Z5630,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1990 7),Z6630,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,(R Z7475 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R Z651 u69 69),Z4990,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1438 84),Z5740,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2136,(R Z6825 u108 108),Z2136,Z2136⟩,⟨Z3247,Z7707,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z859,Z5305,Z859,Z859⟩,⟨Z1726,Z6026,Z1726,Z1726⟩,⟨Z2437,Z7038,Z2437,Z2437⟩⟩,⟨⟨(R u7 Z309 7),Z4286,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1070 u69 69),Z5521,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1848,Z6398,Z1848,Z1848⟩,⟨(R (R Z2663 u116 116) u123 123),Z7242,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z476,Z4671,Z476,Z476⟩,⟨Z1228,Z5655,Z1228,Z1228⟩,⟨Z2024,Z6713,Z2024,Z2024⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z7518 u108 108),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z691,Z5018,Z691,Z691⟩,⟨Z1553,Z5772,Z1553,Z1553⟩,⟨(R u107 Z2230 107),(R Z6859 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3306 126),(R Z7749 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z5351,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1752,Z6118,Z1752,Z1752⟩,⟨Z2482,(R Z7124 u108 108),Z2482,Z2482⟩⟩,⟨⟨Z334,Z4443,Z334,Z334⟩,⟨(R (R Z1126 u94 94) u118 118),Z5563,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u117 Z1903 117),Z6490,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),Z7337,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u12 Z547 12),Z4722,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1296,Z5682,Z1296,Z1296⟩,⟨Z2058,Z6758,Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z722 7),Z5046,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,Z5822,Z1589,Z1589⟩,⟨(R u12 Z2262 12),Z6890,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3375,(R (R Z7766 u28 28) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3823,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u84 Z950 84),Z5372,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1789 u43 43),Z6190,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2535 121),Z7158,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4494,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5590,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1952,(R (R Z6554 u28 28) u108 108),Z1952,Z1952⟩,⟨(R Z2849 u53 53),(R Z7430 u108 108),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z620,Z4949,Z620,Z620⟩,⟨(R u91 Z1375 91),Z5705,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2078,Z6788,Z2078,Z2078⟩,⟨(R (R Z3119 u116 116) u123 123),Z7655,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u12 Z771 12),Z5239,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1638,Z5845,Z1638,Z1638⟩,⟨(R Z2344 u125 125),Z6920,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3441,(R Z7819 u108 108),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5978,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2415,(R Z6992 u28 28),Z2415,Z2415⟩⟩,⟨⟨Z289,Z4115,Z289,Z289⟩,⟨Z1023,Z5406,Z1023,Z1023⟩,⟨Z1828,Z6346,Z1828,Z1828⟩,⟨Z2613,Z7209,Z2613,Z2613⟩⟩,⟨⟨(R u12 Z443 12),Z4630,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1213 84),Z5636,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1996 7),(R Z6646 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2884,(R (R Z7484 u108 108) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z657,Z4995,Z657,Z657⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5745,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6833,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7724,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z5327,Z882,Z882⟩,⟨Z1735,Z6050,Z1735,Z1735⟩,⟨(R u107 Z2444 107),(R Z7058 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u7 Z317 7),Z4307,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5526,Z1082,Z1082⟩,⟨(R Z1866 u108 108),Z6418,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2668,(R Z7268 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z486,Z4686,Z486,Z486⟩,⟨(R u57 Z1244 57),Z5660,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2041,Z6733,Z2041,Z2041⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7528 u28 28),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R Z701 u94 94),Z5031,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1562,Z5777,Z1562,Z1562⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6867 u116 116),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3321,(R Z7753 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,Z5356,Z907,Z907⟩,⟨Z1756,Z6134,Z1756,Z1756⟩,⟨Z2495,(R Z7132 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z338 7),Z4451,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5570,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1914 117),Z6506,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7375 u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z553 12),Z4921,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5687,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2064,Z6764,Z2064,Z2064⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z5054,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1594,Z5827,Z1594,Z1594⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6894,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3382,(R Z7783 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3866,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z997 84),Z5377,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1794,(R Z6218 u108 108),Z1794,Z1794⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7165 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4507,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z5595,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1965,Z6570,Z1965,Z1965⟩,⟨(R u117 Z2854 117),(R Z7440 u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z626,Z4967,Z626,Z626⟩,⟨(R u91 Z1384 91),Z5711,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2082,Z6794,Z2082,Z2082⟩,⟨(R u126 Z3200 126),(R Z7674 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z778,Z5250,Z778,Z778⟩,⟨Z1649,Z5854,Z1649,Z1649⟩,⟨(R u126 Z2377 126),(R Z6942 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z7827 u108 108),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5291,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5994,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2427 u43 43),(R (R Z6997 u28 28) u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨Z293,Z4245,Z293,Z293⟩,⟨Z1051,Z5411,Z1051,Z1051⟩,⟨Z1832,(R Z6362 u28 28),Z1832,Z1832⟩,⟨Z2632,(R Z7223 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u12 Z453 12),Z4646,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1220 84),Z5641,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2012 71),Z6670,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7501,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5000,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z5762,Z1484,Z1484⟩,⟨Z2180,(R Z6843 u28 28),Z2180,Z2180⟩,⟨(R u126 Z3292 126),(R Z7736 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z5334,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1740,Z6074,Z1740,Z1740⟩,⟨Z2459,Z7083,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z322 71),Z4403,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5540,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6434 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2674,(R Z7283 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R Z490 u76 76),Z4699,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1270 121),Z5665,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,(R Z6746 u116 116),Z2046,Z2046⟩,⟨(R u57 Z2945 57),(R Z7548 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z705,Z5036,Z705,Z705⟩,⟨(R u91 Z1580 91),Z5782,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2254,(R Z6878 u108 108),Z2254,Z2254⟩,⟨Z3327,(R (R Z7757 u28 28) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z5361,Z917,Z917⟩,⟨Z1760,Z6150,Z1760,Z1760⟩,⟨(R Z2503 u108 108),(R Z7136 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z342 7),Z4463,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5578,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,Z6522,Z1928,Z1928⟩,⟨(R (R u117 Z2771 117) u125 125),Z7405,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u12 Z561 12),Z4932,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1337 u94 94),Z5692,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2070,Z6780,Z2070,Z2070⟩,⟨(R u57 Z3020 57),(R Z7633 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z745 71),Z5198,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,Z5835,Z1603,Z1603⟩,⟨Z2323,Z6898,Z2323,Z2323⟩,⟨Z3388,(R Z7806 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4058,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),Z5391,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u107 Z1808 107),(R Z6286 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7188,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4547,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,Z5606,Z1184,Z1184⟩,⟨(R Z1974 u118 118),Z6590,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2858,(R (R Z7449 u28 28) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z632,Z4977,Z632,Z632⟩,⟨(R (R u91 Z1392 91) u123 123),Z5716,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u121 Z2115 121),Z6801,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,(R Z7688 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z794,Z5256,Z794,Z794⟩,⟨(R Z1653 u94 94),Z5861,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2386 126),(R Z6957 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,(R Z7833 u108 108),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R Z7845 u108 108),(R u1 Z5 1)⟩,⟨(R Z805 u76 76),Z5270,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1659,Z5872,Z1659,Z1659⟩,⟨(R u126 Z2394 126),(R Z6978 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z270,Z4082,Z270,Z270⟩,⟨(R u84 Z1013 84),Z5397,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1821,Z6314,Z1821,Z1821⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7193,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z424 65),Z4578,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5626,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1984 7),Z6618,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2864 117),Z7469,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z647 u69 69),Z4985,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5733,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6820,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7696 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z5298,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,(R Z6014 u108 108),Z1720,Z1720⟩,⟨(R u107 Z2433 107),(R Z7018 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R Z298 u69 69),Z4263,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1060,Z5513,Z1060,Z1060⟩,⟨Z1837,Z6382,Z1837,Z1837⟩,⟨Z2658,Z7233,Z2658,Z2658⟩⟩,⟨⟨Z460,Z4663,Z460,Z460⟩,⟨(R u84 Z1225 84),Z5650,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2021 71),(R Z6698 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2913,(R Z7512 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z683,Z5014,Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),Z5768,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2188 u108 108),Z6856,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3303 126),(R Z7745 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,Z5344,Z897,Z897⟩,⟨Z1749,Z6102,Z1749,Z1749⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7108 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z331 71),Z4430,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z5550,Z1114,Z1114⟩,⟨Z1899,Z6462,Z1899,Z1899⟩,⟨(R Z2689 u20 20),(R Z7297 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u107 Z532 107),Z4706,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1279 121),Z5671,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2055,(R Z6754 u28 28),Z2055,Z2055⟩,⟨(R u121 Z2952 121),(R Z7578 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z716 7),Z5042,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1585 91),Z5818,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2259,Z6887,Z2259,Z2259⟩,⟨Z3359,(R (R Z7763 u28 28) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3799,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5368,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R u57 Z2509 57),(R Z7150 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4485,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5586,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6542 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2834,(R Z7419 u108 108),Z2834,Z2834⟩⟩,⟨⟨Z609,Z4944,Z609,Z609⟩,⟨(R u91 Z1370 91),Z5699,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2075,Z6785,Z2075,Z2075⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7648 u28 28) u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z754,Z5227,Z754,Z754⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5841,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,⟨Z3427,(R Z7814 u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z809 u76 76),Z5275,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1689 65),Z5966,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2404,Z6987,Z2404,Z2404⟩⟩,⟨⟨Z286,Z4102,Z286,Z286⟩,⟨(R (R u84 Z1020 84) u116 116),Z5402,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1825,(R Z6334 u108 108),Z1825,Z1825⟩,⟨(R (R Z2608 u116 116) u118 118),Z7203,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z431 65),Z4587,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5631,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),Z6634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2869,(R Z7479 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z652,Z4991,Z652,Z652⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2145,(R Z6827 u116 116),Z2145,Z2145⟩,⟨Z3257,(R Z7714 u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z864,Z5306,Z864,Z864⟩,⟨Z1729,Z6030,Z1729,Z1729⟩,⟨(R u107 Z2438 107),(R Z7043 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 Z314 7),Z4295,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5522,Z1076,Z1076⟩,⟨Z1851,Z6406,Z1851,Z1851⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7244 u108 108),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z483,Z4674,Z483,Z483⟩,⟨Z1232,Z5656,Z1232,Z1232⟩,⟨Z2030,Z6717,Z2030,Z2030⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z7520 u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z693,Z5019,Z693,Z693⟩,⟨Z1555,Z5773,Z1555,Z1555⟩,⟨(R u107 Z2233 107),(R Z6861 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3315,(R (R Z7750 u28 28) u108 108),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z5352,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1753,Z6122,Z1753,Z1753⟩,⟨Z2488,(R Z7128 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z335 7),Z4446,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5564,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u117 Z1905 117),(R Z6494 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2758 117),(R Z7339 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u12 Z548 12),Z4723,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5684,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2059,Z6759,Z2059,Z2059⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z723 7),Z5048,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1590 91),Z5823,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2263 u43 43),(R Z6891 u28 28),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3376,(R Z7767 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3824,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5374,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1790 u43 43),Z6198,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7159 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4502,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z5591,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1954,(R Z6558 u28 28),Z1954,Z1954⟩,⟨Z2850,Z7436,Z2850,Z2850⟩⟩,⟨⟨Z621,Z4950,Z621,Z621⟩,⟨(R u91 Z1378 91),Z5706,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2079,(R Z6789 u108 108),Z2079,Z2079⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7663 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z774,Z5241,Z774,Z774⟩,⟨Z1640,Z5846,Z1640,Z1640⟩,⟨(R Z2345 u125 125),(R Z6922 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3443,Z7820,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5287,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5982,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2423 u43 43),(R Z6993 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z290,Z4119,Z290,Z290⟩,⟨Z1044,Z5407,Z1044,Z1044⟩,⟨Z1829,Z6350,Z1829,Z1829⟩,⟨Z2619,Z7210,Z2619,Z2619⟩⟩,⟨⟨Z446,Z4631,Z446,Z446⟩,⟨(R u84 Z1215 84),Z5637,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1997 7),Z6650,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2885,(R Z7485 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z663,Z4996,Z663,Z663⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5746,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6835 u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R Z3261 u125 125),(R Z7729 u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z5328,Z883,Z883⟩,⟨Z1736,Z6054,Z1736,Z1736⟩,⟨(R u107 Z2446 107),(R Z7072 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u71 Z319 71),Z4311,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5527,Z1088,Z1088⟩,⟨(R Z1867 u116 116),Z6422,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2669,(R Z7274 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R Z487 u76 76),Z4687,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1245 57),Z5661,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2042,(R Z6738 u28 28),Z2042,Z2042⟩,⟨(R u57 Z2939 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z702 u94 94),Z5033,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1563,Z5778,Z1563,Z1563⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6870 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3322,(R Z7754 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,Z5357,Z908,Z908⟩,⟨Z1757,Z6138,Z1757,Z1757⟩,⟨Z2500,(R (R Z7133 u28 28) u108 108),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z339 7),Z4458,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5572,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1919 u69 69),Z6510,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7390 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z555 12),Z4927,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1322,Z5688,Z1322,Z1322⟩,⟨Z2067,Z6768,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z5055,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1595,Z5829,Z1595,Z1595⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6895,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3384,Z7798,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5379,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 Z1796 107),Z6222,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2547 121),(R Z7167 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z386,Z4511,Z386,Z386⟩,⟨(R u71 Z1174 71),Z5596,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1968,Z6574,Z1968,Z1968⟩,⟨(R u117 Z2855 117),(R Z7442 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z628,Z4971,Z628,Z628⟩,⟨(R (R u91 Z1389 91) u123 123),Z5712,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,⟨(R u126 Z3202 126),Z7679,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z782,Z5251,Z782,Z782⟩,⟨Z1650,Z5855,Z1650,Z1650⟩,⟨(R u126 Z2380 126),(R Z6949 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3449,(R (R Z7828 u108 108) u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5292,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5998,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2428 107),(R Z6998 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R Z294 u69 69),Z4246,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u117 Z1053 117),Z5415,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1833,Z6366,Z1833,Z1833⟩,⟨(R Z2634 u179 179),Z7227,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u12 Z454 12),Z4647,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u84 Z1221 84),Z5642,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2013 71),(R Z6674 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7502 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5002,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1487,Z5763,Z1487,Z1487⟩,⟨(R Z2183 u108 108),(R (R Z6844 u28 28) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3293 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5335,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1741,Z6078,Z1741,Z1741⟩,⟨Z2461,Z7084,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z327 71),Z4414,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5544,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1871,(R Z6442 u116 116),Z1871,Z1871⟩,⟨Z2677,(R (R Z7288 u108 108) u116 116),Z2677,Z2677⟩⟩,⟨⟨Z491,Z4701,Z491,Z491⟩,⟨(R u121 Z1271 121),Z5666,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,Z6749,Z2047,Z2047⟩,⟨(R u57 Z2946 57),(R Z7553 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z707 7),Z5037,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,Z5786,Z1581,Z1581⟩,⟨(R u12 Z2255 12),(R (R Z6879 u108 108) u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3351,(R Z7758 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z5362,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1761,(R Z6154 u108 108),Z1761,Z1761⟩,⟨Z2504,(R Z7141 u108 108),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z343 7),Z4466,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5579,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,(R Z6526 u116 116),Z1931,Z1931⟩,⟨Z2825,(R Z7407 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u12 Z564 12),Z4935,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1339 u94 94),Z5693,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2071,Z6781,Z2071,Z2071⟩,⟨(R u57 Z3029 57),Z7635,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z746 71),Z5200,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z5836,Z1606,Z1606⟩,⟨Z2325,(R Z6899 u116 116),Z2325,Z2325⟩,⟨Z3390,(R Z7808 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z247,Z4059,Z247,Z247⟩,⟨(R u84 Z1004 84),Z5392,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1814,Z6294,Z1814,Z1814⟩,⟨Z2560,Z7189,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),Z4561,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,Z5610,Z1191,Z1191⟩,⟨(R Z1975 u118 118),(R Z6594 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2859,(R (R Z7451 u28 28) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z635,Z4979,Z635,Z635⟩,⟨(R (R u91 Z1393 91) u123 123),Z5729,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u121 Z2117 121),(R Z6802 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R Z7692 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z798,Z5257,Z798,Z798⟩,⟨(R Z1654 u94 94),Z5862,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2388 126),(R Z6961 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,Z7834,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3503,(R (R Z7849 u108 108) u116 116),(R u1 Z6 1)⟩,⟨(R Z806 u76 76),Z5271,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),Z5954,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2396,(R Z6980 u116 116),Z2396,Z2396⟩⟩,⟨⟨Z271,Z4083,Z271,Z271⟩,⟨(R u84 Z1017 84),Z5398,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,Z6318,Z1822,Z1822⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7198 u108 108),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z427 65),Z4581,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5627,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1986 7),(R Z6622 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2865 117),(R Z7470 u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z649 u69 69),Z4986,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1431 84),Z5736,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2126 121),Z6823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3245,Z7697,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3612,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z5300,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z6018,Z1723,Z1723⟩,⟨(R u107 Z2434 107),(R Z7023 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u7 Z304 7),Z4266,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1064 117),Z5516,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1838,(R Z6386 u108 108),Z1838,Z1838⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7234 u108 108),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z472,Z4666,Z472,Z472⟩,⟨(R u84 Z1226 84),Z5652,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2022 71),(R Z6702 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,Z7513,Z2914,Z2914⟩⟩,⟨⟨Z685,Z5015,Z685,Z685⟩,⟨(R (R Z1498 u94 94) u125 125),Z5769,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2226 107),Z6857,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3304 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),Z5347,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1750,Z6110,Z1750,Z1750⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7114 u108 108),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z332 71),Z4431,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),Z5560,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u117 Z1900 117),(R Z6478 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2691 u20 20),Z7312,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4707,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u121 Z1280 121),Z5680,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2056,Z6755,Z2056,Z2056⟩,⟨(R u121 Z2953 121),(R Z7588 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z719 7),Z5044,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1586 91),Z5820,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u12 Z2260 12),Z6888,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3372,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3800,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),Z5370,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1787 u43 43),Z6182,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2515 57),(R Z7154 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4486,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z5587,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6546 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2843,Z7426,Z2843,Z2843⟩⟩,⟨⟨Z615,Z4946,Z615,Z615⟩,⟨(R u91 Z1372 91),Z5700,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2076,Z6786,Z2076,Z2076⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7650 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z758,Z5230,Z758,Z758⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5842,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2339,(R Z6913 u108 108),Z2339,Z2339⟩,⟨Z3428,(R Z7815 u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z810 u76 76),Z5276,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1692 65),Z5970,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2409,(R Z6988 u108 108),Z2409,Z2409⟩⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,⟨(R (R u84 Z1021 84) u116 116),Z5403,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1826,Z6338,Z1826,Z1826⟩,⟨(R Z2611 u118 118),Z7204,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z436,Z4622,Z436,Z436⟩,⟨Z1210,Z5632,Z1210,Z1210⟩,⟨(R u7 Z1993 7),(R Z6638 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2876,(R Z7481 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z653,Z4992,Z653,Z653⟩,⟨Z1459,Z5742,Z1459,Z1459⟩,⟨Z2151,Z6830,Z2151,Z2151⟩,⟨(R (R Z3258 u123 123) u125 125),Z7718,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z871,Z5310,Z871,Z871⟩,⟨Z1731,Z6034,Z1731,Z1731⟩,⟨(R u107 Z2439 107),(R Z7049 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u7 Z315 7),Z4305,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5524,Z1077,Z1077⟩,⟨Z1857,(R Z6410 u28 28),Z1857,Z1857⟩,⟨(R Z2665 u123 123),(R (R Z7253 u28 28) u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z484,Z4675,Z484,Z484⟩,⟨Z1235,Z5657,Z1235,Z1235⟩,⟨Z2032,Z6720,Z2032,Z2032⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7522 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z696,Z5020,Z696,Z696⟩,⟨Z1556,Z5774,Z1556,Z1556⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6864,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3318,(R Z7751 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z5353,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1754,Z6126,Z1754,Z1754⟩,⟨Z2489,(R Z7130 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z336 7),Z4447,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5566,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u117 Z1909 117),Z6498,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2761 117),Z7348,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u12 Z550 12),Z4730,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5685,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2061,(R Z6760 u108 108),Z2061,Z2061⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7592 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),Z5049,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1591 91),Z5825,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,⟨Z3378,(R (R Z7768 u28 28) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3825,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u91 Z958 91),Z5375,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1791 u43 43),Z6202,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2541 121),(R Z7161 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4505,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z5592,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,(R (R Z6562 u28 28) u116 116),Z1957,Z1957⟩,⟨(R u117 Z2852 117),Z7438,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z624,Z4951,Z624,Z624⟩,⟨(R u91 Z1379 91),Z5707,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2080,(R Z6791 u116 116),Z2080,Z2080⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R Z7665 u116 116),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u12 Z775 12),Z5245,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1641,Z5850,Z1641,Z1641⟩,⟨(R Z2346 u125 125),Z6933,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3445,(R Z7823 u108 108),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5289,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5986,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2425,(R Z6995 u28 28),Z2425,Z2425⟩⟩,⟨⟨Z291,Z4227,Z291,Z291⟩,⟨(R Z1046 u53 53),Z5409,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1830,Z6354,Z1830,Z1830⟩,⟨Z2620,(R Z7211 u108 108),Z2620,Z2620⟩⟩,⟨⟨Z447,Z4641,Z447,Z447⟩,⟨Z1217,Z5638,Z1217,Z1217⟩,⟨(R u71 Z2007 71),(R Z6658 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2888,(R Z7488 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4997,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5750,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6840 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7733 u28 28),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,Z5330,Z884,Z884⟩,⟨Z1738,Z6058,Z1738,Z1738⟩,⟨Z2451,(R Z7078 u108 108),Z2451,Z2451⟩⟩,⟨⟨(R u71 Z320 71),Z4374,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5529,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6426,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2671,(R Z7276 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R Z488 u76 76),Z4691,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5662,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2044,Z6741,Z2044,Z2044⟩,⟨(R u57 Z2940 57),(R Z7530 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z703 u94 94),Z5034,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1574 u27 27),Z5780,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6874 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3323,(R (R Z7755 u28 28) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z87,Z3750,Z87,Z87⟩,⟨Z909,Z5358,Z909,Z909⟩,⟨Z1758,Z6142,Z1758,Z1758⟩,⟨(R Z2501 u108 108),(R Z7134 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),Z4459,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5574,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,Z6514,Z1924,Z1924⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7399,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z557 12),Z4929,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1328,Z5690,Z1328,Z1328⟩,⟨Z2068,Z6774,Z2068,Z2068⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),Z5056,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1597 91),Z5830,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6896,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3385,(R Z7799 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3955,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),Z5380,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z1799 107),(R Z6226 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2548 121),(R (R Z7168 u108 108) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z387,Z4527,Z387,Z387⟩,⟨(R u71 Z1175 71),Z5602,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1971 u118 118),Z6582,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2856,Z7443,Z2856,Z2856⟩⟩,⟨⟨Z629,Z4972,Z629,Z629⟩,⟨(R (R u91 Z1390 91) u123 123),Z5714,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u57 Z2089 57),Z6798,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R (R Z7683 u108 108) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z787,Z5252,Z787,Z787⟩,⟨Z1651,Z5856,Z1651,Z1651⟩,⟨(R u126 Z2382 126),Z6951,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,(R Z7829 u108 108),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5293,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,⟨Z2429,(R (R Z6999 u28 28) u116 116),Z2429,Z2429⟩⟩,⟨⟨(R Z295 u69 69),Z4247,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1054,Z5416,Z1054,Z1054⟩,⟨Z1834,Z6370,Z1834,Z1834⟩,⟨(R Z2635 u179 179),Z7229,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u12 Z456 12),Z4651,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1222,Z5644,Z1222,Z1222⟩,⟨(R u71 Z2016 71),(R Z6682 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7503,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z679,Z5006,Z679,Z679⟩,⟨Z1490,Z5765,Z1490,Z1490⟩,⟨(R Z2185 u108 108),(R Z6845 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3294 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z5338,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,Z6082,Z1743,Z1743⟩,⟨Z2463,(R Z7085 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z328 71),Z4415,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,Z5545,Z1103,Z1103⟩,⟨Z1893,Z6446,Z1893,Z1893⟩,⟨Z2678,(R Z7289 u108 108),Z2678,Z2678⟩⟩,⟨⟨(R Z492 u76 76),Z4702,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5667,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2050,Z6750,Z2050,Z2050⟩,⟨(R u57 Z2947 57),(R Z7557 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z710 7),Z5039,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,Z5787,Z1582,Z1582⟩,⟨Z2256,Z6884,Z2256,Z2256⟩,⟨Z3352,(R (R Z7759 u28 28) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z5363,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1762,(R Z6162 u116 116),Z1762,Z1762⟩,⟨(R Z2505 u108 108),Z7146,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z344 7),Z4467,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5580,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,Z6530,Z1937,Z1937⟩,⟨Z2830,(R Z7413 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z4936,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R Z1340 u94 94),Z5695,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2072,Z6782,Z2072,Z2072⟩,⟨Z3071,Z7638,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z748 71),Z5202,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5837,Z1614,Z1614⟩,⟨Z2330,Z6900,Z2330,Z2330⟩,⟨Z3422,(R Z7810 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z267,Z4067,Z267,Z267⟩,⟨(R u84 Z1007 84),Z5394,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,Z6298,Z1818,Z1818⟩,⟨Z2576,Z7190,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z418 65),Z4562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,Z5611,Z1196,Z1196⟩,⟨(R Z1976 u118 118),Z6602,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2860,(R Z7457 u108 108),Z2860,Z2860⟩⟩,⟨⟨Z641,Z4981,Z641,Z641⟩,⟨(R u91 Z1421 91),Z5730,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2119 121),(R Z6808 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z7693 u28 28) u108 108),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z799,Z5260,Z799,Z799⟩,⟨(R Z1655 u94 94),Z5866,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2390 126),Z6971,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,(R Z7837 u108 108),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40981 ok40981)
