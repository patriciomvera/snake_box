import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s12109 : Store4 := (node (node (node (node (node (lf 155653) (lf 13624713411) (lf 98966515908636) (lf 1044949469739221062)) (node (lf 12013707411) (lf 16711950549) (lf 1130494775062216712) (lf 12013707411)) (node (lf 2885984291) (lf 2023603) (lf 1130500274633703462) (lf 2885984291)) (node (lf 12953460881) (lf 3195157) (lf 1071957875511640072) (lf 12953460881))) (node (node (lf 1409392645) (lf 7046995977) (lf 123157516910646) (lf 1409392645)) (node (lf 1252047979033059346) (lf 15101255839) (lf 1130507969470382092) (lf 1252047979033059346)) (node (lf 12416508041) (lf 16577781943) (lf 1130531061228175402) (lf 12416508041)) (node (lf 34638307581975) (lf 3309863) (lf 765694402843901974) (lf 34638307581975))) (node (node (lf 1155205) (lf 5436465227) (lf 1835104) (lf 1155205)) (node (lf 119857237680274) (lf 1900770) (lf 137998776188950) (lf 119857237680274)) (node (lf 11812552844) (lf 2105533) (lf 1130514569895690302) (lf 11812552844)) (node (lf 136902151184565) (lf 3547567) (lf 107764488110112) (lf 136902151184565))) (node (node (lf 5435957257) (lf 14430150867) (lf 8486367065097252634678) (lf 5435957257)) (node (lf 2214846487) (lf 909387) (lf 16844619808) (lf 2214846487)) (node (lf 11879702695) (lf 3514795) (lf 828747002958528520) (lf 11879702695)) (node (lf 105565935550638) (lf 3285391) (lf 855785095410728998) (lf 105565935550638)))) (node (node (node (lf 548899) (lf 14295801989) (lf 123155772080156) (lf 548899)) (node (lf 46732801187861) (lf 16644833492) (lf 1130507969201946632) (lf 46732801187861)) (node (lf 1368103) (lf 1859763) (lf 137999849930790) (lf 1368103)) (node (lf 12282405043) (lf 3293463) (lf 936823494653034504) (lf 12282405043))) (node (node (lf 9463472261) (lf 6107553867) (lf 123158187999296) (lf 9463472261)) (node (lf 117658348609682) (lf 123159933796510) (lf 1130494775867523092) (lf 117658348609682)) (node (lf 15637881009) (lf 25233924214) (lf 138000521019440) (lf 15637881009)) (node (lf 101717107859607) (lf 3309873) (lf 882806692101259286) (lf 101717107859607))) (node (node (lf 1433745) (lf 7449731147) (lf 8264961085922410414108) (lf 1433745)) (node (lf 18143888236557) (lf 61029942616135) (lf 137999044313114) (lf 18143888236557)) (node (lf 1433647) (lf 210014640652350) (lf 138001863196740) (lf 1433647)) (node (lf 4228210715) (lf 3195211) (lf 1044942872669356064) (lf 4228210715))) (node (node (lf 9731940489) (lf 1744981) (lf 8043735284817523802176) (lf 9731940489)) (node (lf 4228112407) (lf 909415) (lf 16845832224) (lf 4228112407)) (node (lf 12819226795) (lf 3227913) (lf 882780298318970888) (lf 12819226795)) (node (lf 105015575691422) (lf 3424633) (lf 1071957877524906022) (lf 105015575691422)))) (node (node (node (lf 1335443) (lf 5436399685) (lf 100067638165556) (lf 1335443)) (node (lf 810733704834072708) (lf 9224362949183415074970) (lf 1130534357481406472) (lf 810733704834072708)) (node (lf 1324114369164197927) (lf 8121147447) (lf 1130534359494672422) (lf 1324114369164197927)) (node (lf 12282388627) (lf 3178785) (lf 101164465258508) (lf 12282388627))) (node (node (lf 1122313) (lf 14698504387) (lf 123159530176596) (lf 1122313)) (node (lf 50029725442067) (lf 1843297) (lf 1130534358286712852) (lf 50029725442067)) (node (lf 127555698294950) (lf 17249018041) (lf 1130534360165761072) (lf 127555698294950)) (node (lf 9076626847213796245654) (lf 3424567) (lf 765696601867157530) (lf 9076626847213796245654))) (node (node (lf 1695919) (lf 16040730831) (lf 9150539909450900865052) (lf 1695919)) (node (lf 103914386186381) (lf 131407277777063) (lf 1130500273828397082) (lf 103914386186381)) (node (lf 7449485359) (lf 17248821441) (lf 138002668585030) (lf 7449485359)) (node (lf 1548469) (lf 3539285) (lf 130849266253856) (lf 1548469))) (node (node (lf 14026940553) (lf 14295802005) (lf 123159664394326) (lf 14026940553)) (node (lf 12819095703) (lf 16040706222) (lf 138002668584992) (lf 12819095703)) (node (lf 16040583343) (lf 3244301) (lf 1071931485487104008) (lf 16040583343)) (node (lf 175926223028256) (lf 3219847) (lf 107764488126532) (lf 175926223028256)))) (node (node (node (lf 872488965) (lf 5436399625) (lf 126455917625396) (lf 872488965)) (node (lf 954862087519248516) (lf 1843421) (lf 137998104821772) (lf 954862087519248516)) (node (lf 1035927981531652258) (lf 16712130791) (lf 1130511270018580522) (lf 1035927981531652258)) (node (lf 103366442524850) (lf 3178789) (lf 828744804740546580) (lf 103366442524850))) (node (node (lf 1206980094371930116) (lf 14027366541) (lf 1753174) (lf 1206980094371930116)) (node (lf 10404368998033204142098) (lf 1892579) (lf 1130496975025029142) (lf 10404368998033204142098)) (node (lf 1400875) (lf 2105595) (lf 138004280049768) (lf 1400875)) (node (lf 12416639157) (lf 3522875) (lf 792724797103849504) (lf 12416639157))) (node (node (lf 2214731789) (lf 1712209) (lf 123157382692916) (lf 2214731789)) (node (lf 990895282651873420) (lf 8121032807) (lf 137999044624410) (lf 990895282651873420)) (node (lf 4228243495) (lf 3252619) (lf 1130534361910591562) (lf 4228243495)) (node (lf 532543) (lf 3440993) (lf 107764488110116) (lf 532543))) (node (node (lf 1812111379) (lf 1761431) (lf 1130484879457419272) (lf 1812111379)) (node (lf 10625612834976808796176) (lf 974899) (lf 138001460477988) (lf 10625612834976808796176)) (node (lf 1369129474381430800) (lf 3211535) (lf 882806691161735176) (lf 1369129474381430800)) (node (lf 1153027620096901296) (lf 3408255) (lf 1044949475108126800) (lf 1153027620096901296))))) (node (node (node (node (lf 286725) (lf 1613893) (lf 100066027552796) (lf 286725)) (node (lf 14161191059) (lf 15034138836) (lf 1130496974085505032) (lf 14161191059)) (node (lf 2886000675) (lf 2056419) (lf 138001058676774) (lf 2886000675)) (node (lf 3691421747) (lf 3162391) (lf 882780298453483528) (lf 3691421747))) (node (node (lf 2483134469) (lf 7047094281) (lf 1490998) (lf 2483134469)) (node (lf 1252047979033116695) (lf 14698602703) (lf 137998105100300) (lf 1252047979033116695)) (node (lf 15637880999) (lf 16577650871) (lf 1130534359763107882) (lf 15637880999)) (node (lf 11437512784544503578662) (lf 3178801) (lf 792716001010778134) (lf 11437512784544503578662))) (node (node (lf 1286285) (lf 5436465223) (lf 1884262) (lf 1286285)) (node (lf 119857371898002) (lf 1851588) (lf 1130514567211335702) (lf 119857371898002)) (node (lf 103365905563788) (lf 1810621) (lf 1130517868430622782) (lf 103365905563788)) (node (lf 16711622837) (lf 3227975) (lf 12348604448) (lf 16711622837))) (node (node (lf 3288604689) (lf 14698586323) (lf 8265096208204882935862) (lf 3288604689)) (node (lf 4228128799) (lf 909355) (lf 137999849668640) (lf 4228128799)) (node (lf 12819243183) (lf 3383707) (lf 74769206870024) (lf 12819243183)) (node (lf 105565935550622) (lf 3252619) (lf 882806693175001126) (lf 105565935550622)))) (node (node (node (lf 1161964990027153412) (lf 6912860231) (lf 126454307012636) (lf 1161964990027153412)) (node (lf 10182981046450943836164) (lf 1794139) (lf 137997836664840) (lf 10182981046450943836164)) (node (lf 1324087980348203042) (lf 1126035161941164210) (lf 1130514568285077542) (lf 1324087980348203042)) (node (lf 12148170915) (lf 3195163) (lf 1044909887320539144) (lf 12148170915))) (node (node (lf 10000343173) (lf 6107521091) (lf 126456722931776) (lf 10000343173)) (node (lf 117659959279767) (lf 123159933730974) (lf 1130496974890811412) (lf 117659959279767)) (node (lf 15637815433) (lf 25233924200) (lf 1130514568956166192) (lf 15637815433)) (node (lf 105015642742935) (lf 3391797) (lf 101165136658454) (lf 105015642742935))) (node (node (lf 1695889) (lf 7449731143) (lf 8486322014807327686684) (lf 1695889)) (node (lf 18143888187405) (lf 61029942616103) (lf 137999044345882) (lf 18143888187405)) (node (lf 3288719403) (lf 25636552766) (lf 1130517868833275972) (lf 3288719403)) (node (lf 172627486720026) (lf 3375445) (lf 1071964470836232224) (lf 172627486720026))) (node (node (lf 11879456909) (lf 186922681647172) (lf 9150566950839874437184) (lf 11879456909)) (node (lf 10671579287) (lf 909391) (lf 138001460477984) (lf 10671579287)) (node (lf 16040452267) (lf 3293449) (lf 74771488571400) (lf 16040452267)) (node (lf 1581121) (lf 3449251) (lf 936849889374634032) (lf 1581121)))) (node (node (node (lf 1597587) (lf 7047012421) (lf 105565196386356) (lf 1597587)) (node (lf 954848892909928580) (lf 14832853205) (lf 1130485979237498892) (lf 954848892909928580)) (node (lf 10847144912193109418018) (lf 974951) (lf 1130500274902138922) (lf 10847144912193109418018)) (node (lf 1482805) (lf 3211553) (lf 101164465291276) (lf 1482805))) (node (node (lf 145136608681988) (lf 119860593516738) (lf 126458065109076) (lf 145136608681988)) (node (lf 6107144219) (lf 23623114784) (lf 1130488178931875862) (lf 6107144219)) (node (lf 127555161342088) (lf 16712016057) (lf 138001461477438) (lf 127555161342088)) (node (lf 9076653869361651826838) (lf 3359035) (lf 792718200034033690) (lf 9076653869361651826838))) (node (node (lf 113261375897744) (lf 1695947) (lf 8265123215508996046876) (lf 113261375897744)) (node (lf 846763051944411276) (lf 1108013067185963174) (lf 138001058578458) (lf 846763051944411276)) (node (lf 3154468903) (lf 3187075) (lf 138004279394374) (lf 3154468903)) (node (lf 1548445) (lf 3359067) (lf 1044949469739221024) (lf 1548445))) (node (node (lf 14027202705) (lf 990909030104334484) (lf 126458467762266) (lf 14027202705)) (node (lf 1302679) (lf 131407076245678) (lf 138004682096672) (lf 1302679)) (node (lf 1450033) (lf 3260685) (lf 101164196855816) (lf 1450033)) (node (lf 106115691389105) (lf 3416479) (lf 936856486981271620) (lf 106115691389105)))) (node (node (node (lf 1409359877) (lf 7047012361) (lf 1474612) (lf 1409359877)) (node (lf 1237015) (lf 1810645) (lf 1130494775330652172) (lf 1237015)) (node (lf 12416589991) (lf 16712130775) (lf 138000118366250) (lf 12416589991)) (node (lf 103366241173652) (lf 3162407) (lf 101165002129428) (lf 103366241173652))) (node (node (lf 1206980094371930116) (lf 120960239353996) (lf 1785946) (lf 1206980094371930116)) (node (lf 120407194837147) (lf 1859779) (lf 1130500273559961622) (lf 120407194837147)) (node (lf 11678343330) (lf 2056413) (lf 138004682702958) (lf 11678343330)) (node (lf 12953526455) (lf 3408193) (lf 101166210138144) (lf 12953526455))) (node (node (lf 3288473613) (lf 123159329751184) (lf 7896071254737473241142) (lf 3288473613)) (node (lf 990895282651824268) (lf 1908967) (lf 1130514567479771162) (lf 990895282651824268)) (node (lf 7449468967) (lf 3293443) (lf 1130534362313244752) (lf 7449468967)) (node (lf 4362592311) (lf 3490145) (lf 12348604452) (lf 4362592311))) (node (node (lf 1812127763) (lf 15101255893) (lf 1130485978969063432) (lf 1812127763)) (node (lf 10625756950164884652048) (lf 679987) (lf 138002265882660) (lf 10625756950164884652048)) (node (lf 1450159) (lf 3244303) (lf 101164197134344) (lf 1450159)) (node (lf 1597507) (lf 3441023) (lf 936856480001867844) (lf 1597507))))) (node (node (node (node (lf 548869) (lf 14295802051) (lf 105563585773596) (lf 548869)) (node (lf 10403111059) (lf 16644751572) (lf 1130500272620437512) (lf 10403111059)) (node (lf 11476983971) (lf 2056371) (lf 1130507971215212582) (lf 11476983971)) (node (lf 434227) (lf 3227927) (lf 7674728314962298044424) (lf 434227))) (node (node (lf 4630618117) (lf 1477237857751433224) (lf 116561118134336) (lf 4630618117)) (node (lf 10256777044239291965458) (lf 14698602655) (lf 1130517865075179532) (lf 10256777044239291965458)) (node (lf 15637733513) (lf 206716307161192) (lf 138001058758704) (lf 15637733513)) (node (lf 11437512784544503578646) (lf 3211569) (lf 101165136347158) (lf 11437512784544503578646))) (node (node (lf 1216014783430770704) (lf 7449747535) (lf 2031736) (lf 1216014783430770704)) (node (lf 1286173) (lf 1900740) (lf 1130517865746268182) (lf 1286173)) (node (lf 12617859212) (lf 140754267373756) (lf 1130531062570352702) (lf 12617859212)) (node (lf 16711688377) (lf 3293511) (lf 114361557975072) (lf 16711688377))) (node (node (lf 5436088337) (lf 14698602707) (lf 8486484158687564480566) (lf 5436088337)) (node (lf 2080595991) (lf 614443) (lf 138000118136864) (lf 2080595991)) (node (lf 16040468655) (lf 3178761) (lf 747672307484590088) (lf 16040468655)) (node (lf 105565935485086) (lf 3375481) (lf 101166210400294) (lf 105565935485086)))) (node (node (node (lf 1204357) (lf 6912925767) (lf 1277980) (lf 1204357)) (node (lf 117110136283283) (lf 190221619183642) (lf 1130514566271811592) (lf 117110136283283)) (node (lf 1324114368627269666) (lf 991351) (lf 1130517866820010022) (lf 1324114368627269666)) (node (lf 12148170899) (lf 3244315) (lf 8560226073697495678984) (lf 12148170899))) (node (node (lf 13221568645) (lf 1486237360290619458) (lf 1572928) (lf 13221568645)) (node (lf 1269787) (lf 123159665295518) (lf 1130500273425743892) (lf 1269787)) (node (lf 15637880969) (lf 16712130793) (lf 1130517867491098672) (lf 15637880969)) (node (lf 7010591510958326464662) (lf 3506485) (lf 936849887629803542) (lf 7010591510958326464662))) (node (node (lf 1433759) (lf 14027448523) (lf 8043645193033766928412) (lf 1433759)) (node (lf 1279039888305635348) (lf 57731273252903) (lf 1130494776270176282) (lf 1279039888305635348)) (node (lf 3288719399) (lf 17249018081) (lf 1130534361507938372) (lf 3288719399)) (node (lf 12953559221) (lf 3391829) (lf 114354578571296) (lf 12953559221))) (node (node (lf 14026940557) (lf 186922681647124) (lf 136352327729216) (lf 14026940557)) (node (lf 12819095707) (lf 16040902862) (lf 16844898336) (lf 12819095707)) (node (lf 12819226791) (lf 3178765) (lf 936823494652723208) (lf 12819226791)) (node (lf 35738356162593) (lf 3539321) (lf 882809992917844030) (lf 35738356162593)))) (node (node (node (lf 1597603) (lf 4765294601) (lf 119858847760436) (lf 1597603)) (node (lf 954862087519248530) (lf 1810651) (lf 1130488178260787212) (lf 954862087519248530)) (node (lf 12282355879) (lf 974935) (lf 138001058709546) (lf 12282355879)) (node (lf 169328347856932) (lf 3244321) (lf 828753600296828940) (lf 169328347856932))) (node (node (lf 9664798852) (lf 14027415749) (lf 1736788) (lf 9664798852)) (node (lf 6107160603) (lf 1843409) (lf 137998775877654) (lf 6107160603)) (node (lf 127555698213000) (lf 1153058410315186360) (lf 16845832262) (lf 127555698213000)) (node (lf 9076653868811560468630) (lf 3391803) (lf 828753601236353050) (lf 9076653868811560468630))) (node (node (lf 1187857) (lf 16040714443) (lf 9150566931048665137180) (lf 1187857)) (node (lf 990878240020267148) (lf 1108016365720846502) (lf 1130507970409906202) (lf 990878240020267148)) (node (lf 4228243499) (lf 3195139) (lf 138004682096710) (lf 4228243499)) (node (lf 1564735) (lf 3391835) (lf 1071971067906097184) (lf 1564735))) (node (node (lf 1204243) (lf 1761367) (lf 136354475212896) (lf 1204243)) (node (lf 1564831) (lf 131407076245678) (lf 137999849668644) (lf 1564831)) (node (lf 1369129474381430800) (lf 3293453) (lf 828753600028393480) (lf 1369129474381430800)) (node (lf 1153027620231151800) (lf 3359103) (lf 114361557975110) (lf 1153027620231151800)))) (node (node (node (lf 2483101701) (lf 7047094341) (lf 136351522422836) (lf 2483101701)) (node (lf 1252030385236402194) (lf 1810589) (lf 1130496974353940492) (lf 1252030385236402194)) (node (lf 11879637129) (lf 16712130743) (lf 1130514568553513002) (lf 11879637129)) (node (lf 103366442524820) (lf 3227943) (lf 101165002440724) (lf 103366442524820))) (node (node (lf 147335631970308) (lf 120960239304844) (lf 136354072559706) (lf 147335631970308)) (node (lf 86871888846994) (lf 1859747) (lf 138001058545686) (lf 86871888846994)) (node (lf 11879669901) (lf 2056381) (lf 1130511271360757822) (lf 11879669901)) (node (lf 16711622839) (lf 3506497) (lf 96761721258016) (lf 16711622839))) (node (node (lf 2214731785) (lf 5839167571) (lf 8043645207327418089526) (lf 2214731785)) (node (lf 1302559) (lf 16712016103) (lf 1130517866014703642) (lf 1302559)) (node (lf 7449600047) (lf 3318163) (lf 1130534363923857512) (lf 7449600047)) (node (lf 516151) (lf 3514795) (lf 114361557975076) (lf 516151))) (node (node (lf 10134659219) (lf 16711868629) (lf 1130488177992351752) (lf 10134659219)) (node (lf 1335331) (lf 2056439) (lf 138004682096676) (lf 1335331)) (node (lf 1581233) (lf 3260687) (lf 936849886690279432) (lf 1581233)) (node (lf 4765294659) (lf 3506559) (lf 1044942872669372484) (lf 4765294659))))) (node (node (node (node (lf 286739) (lf 1745093) (lf 119857237147676) (lf 286739)) (node (lf 1220629) (lf 16644833494) (lf 138001058430984) (lf 1220629)) (node (lf 1315079680977813508) (lf 1859795) (lf 1130511269750145062) (lf 1315079680977813508)) (node (lf 450611) (lf 3277079) (lf 8560172030501967134728) (lf 450611))) (node (node (lf 2483200005) (lf 5302214723) (lf 119859653066816) (lf 2483200005)) (node (lf 118209782145171) (lf 123159933796558) (lf 137998641659924) (lf 118209782145171)) (node (lf 12416589961) (lf 206716307161192) (lf 1130507971886301232) (lf 12416589961)) (node (lf 105015777091751) (lf 3244337) (lf 828753600967917590) (lf 105015777091751))) (node (node (lf 1302673) (lf 5302214727) (lf 98966515908636) (lf 1302673)) (node (lf 18143888236565) (lf 1892455) (lf 1130534358420930582) (lf 18143888236565)) (node (lf 12617908364) (lf 25636552814) (lf 1130534361105285182) (lf 12617908364)) (node (lf 1116998273120780468) (lf 3408201) (lf 107756837699616) (lf 1116998273120780468))) (node (node (lf 5436219409) (lf 14698569923) (lf 126456051843126) (lf 5436219409)) (node (lf 4228112411) (lf 7449698347) (lf 138000520839200) (lf 4228112411)) (node (lf 11745452199) (lf 3211529) (lf 101164196823048) (lf 11745452199)) (node (lf 864796144030826654) (lf 3408249) (lf 936849888703545382) (lf 864796144030826654)))) (node (node (node (lf 1335429) (lf 12027736550504854511682) (lf 136349911810076) (lf 1335429)) (node (lf 117110136283269) (lf 14698504347) (lf 1130517864806744072) (lf 117110136283269)) (node (lf 1324114369164140578) (lf 8121147495) (lf 1130531060959739942) (lf 1324114369164140578)) (node (lf 12282388643) (lf 3522845) (lf 828744804203675660) (lf 12282388643))) (node (node (lf 13221666949) (lf 14698537163) (lf 119860995244116) (lf 13221666949)) (node (lf 1946378259) (lf 119861130412190) (lf 1130507970007253012) (lf 1946378259)) (node (lf 101166882275464) (lf 17249018089) (lf 1130531061630828592) (lf 101166882275464)) (node (lf 9076653869361651925142) (lf 3522869) (lf 1044936278686892054) (lf 9076653869361651925142))) (node (node (lf 1695903) (lf 1712335) (lf 8265096193911231774748) (lf 1695903)) (node (lf 86322065875085) (lf 61029808136231) (lf 1130496975293464602) (lf 86322065875085)) (node (lf 4228259887) (lf 17249018049) (lf 138002265882694) (lf 4228259887)) (node (lf 1581245) (lf 3490133) (lf 127550328717344) (lf 1581245))) (node (node (lf 11879456905) (lf 186922681532436) (lf 8265123246295321624660) (lf 11879456905)) (node (lf 1302683) (lf 16040902830) (lf 138002265882656) (lf 1302683)) (node (lf 16040452263) (lf 3195149) (lf 1044909887320227848) (lf 16040452263)) (node (lf 175926223028272) (lf 3187075) (lf 936853188446388286) (lf 175926223028272)))) (node (node (node (lf 106663500726404) (lf 7047094343) (lf 123157382692916) (lf 106663500726404)) (node (lf 954862087049461892) (lf 15101305045) (lf 137998104789004) (lf 954862087049461892)) (node (lf 15503646887) (lf 974903) (lf 1130507971483648042) (lf 15503646887)) (node (lf 169328347856916) (lf 3277089) (lf 936849886958714892) (lf 169328347856916))) (node (node (lf 1155085) (lf 14027415693) (lf 136353669906516) (lf 1155085)) (node (lf 6107127827) (lf 17248821457) (lf 1130494776001740822) (lf 6107127827)) (node (lf 127555698294920) (lf 2056411) (lf 138002669437008) (lf 127555698294920)) (node (lf 106115288719541) (lf 3440955) (lf 96760244764704) (lf 106115288719541))) (node (node (lf 1140957193) (lf 1958095) (lf 136349911810076) (lf 1140957193)) (node (lf 990895282651873428) (lf 1908841) (lf 1130511268944838682) (lf 990895282651873428)) (node (lf 7449468971) (lf 3227907) (lf 1130517869235929162) (lf 7449468971)) (node (lf 4362592311) (lf 3318163) (lf 101166210138148) (lf 4362592311))) (node (node (lf 1543675923) (lf 2023639) (lf 1130480481410842632) (lf 1543675923)) (node (lf 53330676293661) (lf 974931) (lf 138000520839204) (lf 53330676293661)) (node (lf 167129056133136) (lf 3162383) (lf 828759097586614280) (lf 167129056133136)) (node (lf 1153027620231151792) (lf 3383707) (lf 127555697705030) (lf 1153027620231151792)))) (node (node (node (lf 4630585349) (lf 5436383241) (lf 105565330604086) (lf 4630585349)) (node (lf 1252047977422446610) (lf 15101288663) (lf 1130500272888872972) (lf 1252047977422446610)) (node (lf 15637815463) (lf 16577781975) (lf 1130517867088445482) (lf 15637815463)) (node (lf 1499191) (lf 3260711) (lf 936849887495585812) (lf 1499191))) (node (node (lf 1187981) (lf 1695823) (lf 126458870415456) (lf 1187981)) (node (lf 119857371906203) (lf 15638225093) (lf 1130507970141470742) (lf 119857371906203)) (node (lf 12617908394) (lf 2105565) (lf 138001460543550) (lf 12617908394)) (node (lf 12953526453) (lf 3522881) (lf 936845484885409824) (lf 12953526453))) (node (node (lf 3288473609) (lf 6107603027) (lf 8265006136212335362102) (lf 3288473609)) (node (lf 2214846491) (lf 2040041) (lf 1130534358689366042) (lf 2214846491)) (node (lf 11879702699) (lf 3449251) (lf 828743704423596040) (lf 11879702699)) (node (lf 516127) (lf 3539297) (lf 828759099599880230) (lf 516127))) (node (node (lf 10403094675) (lf 16711950551) (lf 137997836353544) (lf 10403094675)) (node (lf 2617548835) (lf 2023651) (lf 1130496976098770982) (lf 2617548835)) (node (lf 1450129) (lf 3293455) (lf 1044936277747367944) (lf 1450129)) (node (lf 5033746499) (lf 3539327) (lf 8560226106682844512324) (lf 5033746499))))))
set_option maxRecDepth 524288 in
private def p12109 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x53c28b4369809a03f4081836886a701140f6835282f305e40ad815d0a0905e628881590a8d000e310810c8003000407980f5097e076400080f3096e05e407a84bf02b2013c0268003021a0b1c17a84c7059e13020bcc04d01fa040c09d84b88007000407980f5097e03bc25984b7096a017422e815907360fbc1d1800302f21a5a001c0f3000203bc25980f5097e0e841eb83750006072425c400381de03cc25984b500ba04f4001849288bb056406e804f009a0cdc30e83a107ae0dfc02281c9097204ec00a82330986092434c439f809e0134178436982761392000c00106d20dce07a84ea86d30da400080ef099206840ac807b01ba0cdc276837309e20ad41538275014a0e1c1f0839f06d50dce06e8061048601141bd83e3073a0daa1b4c00109c5043e19b81dd08b9000607a853d01ba19a4000805d02b2001a000c0ef00020174266850506e6126c1b4810e8cd3000402e869f0a0a0dcc24d836901de1334087850486d304f428084f5029e00740ba803306d20e9a1b9c0ef099a000402e80dd019203e41cb83e106e619a2087c1c909fd00060f58001033e0784087869f834214f633185430d3e14f410a853e8d3f03bc26a807b00ba037434f809f07060fbc1b686a1047219a425046a1819208e4250469f866e09d415a82a68d370ad42a14663843214fa27ec09f01f609d415882a6821f07ac000819f03c2075c282400180ba03bc06e8001099a1a3c1c183ef06ca198c27a400380321a6a000c0ef0006132c02e80ef01ba013c02680ff000e00040ad83d709be0e84087400381ba1a3c1c383e1073e0e0c1f7836500ba013c02680070066056c001801d09fa043e087869d858e0bd234dc0c90071052e0aa814b0a4d18fe24b80cf094d18a60ae85228c3b013430e810b0c7e12e21b5c04d0c3a042c31f84e4800f00041eb83a10216001c001862880030dac1c480008c4f189c088469985e2131a317c62f06ed1a5e29381a10975054e07080bf066e030c03a80c502a602741c1838707de0f841c8837d01f601141588337047e0aaa1c6c63307191a5626f81c90a451a4e0b282f08c9b1934022469186f20112347c07b01391a360ec81ee87e7057c09d43b587e60ed20b3c05d01c203e404e8633072904160828167027503061eb835a8053003401480db01810f661ec82b2864f0c3419343d587e60f521f4c3eb07d11a2e26a861b097d1a2630d84d2879b0fcc1e64687830a065a342c2330a811a0e09685448d0318f433fc2c705d906560c281948cfb19842a043ed875e0f041f683288c3703ac30d40cf866e01fc06780c087ef061c0ee81ca87eb0fdc1fa86108cf7133c17384da8cf301ec2a9467782e219ca33ac2c705dd19ce12b82f081db01fc0764671809e0bc2337c4ef01c2130a32cc6590966037c25a466d81ba139406f80e1099e186c25c466b803200ca334c0190075199e1f1839c8ccb027425c436987c60da22a9c0450c6202921a9c37706a60e8c0bc43b387ee0eca165c2cb059e154a331c01d0065198625182370aa1197e031805f08fd197613a82ae8cb705441ae465981c203942644657803600ca32ac50b059e153a1d2c3a500790dbe1f8836e8ca7133416784d88ca30604327c0290c95189e313839c8c9b0ddc1f7836c8c9701a401a464980b605da323c2490496153a322c24f00a50d76022837f06ba05da321c253055d1906086863f81fa04ea31ec103021914ee16781ff041d06ee02e84e6827f187c07a81bb067a04fa0ddc16903ca07a409d81bb001e14ec01a812e8c77004409d4639805a00d231bc2e908850006019800101390ea61d48245091d18d601c8175074b0dbc1f883a48c670f8c1c24631870a189e1f1837a87530544313861886bb0d741d4462780ce017c247461f82da0cf419c80f50c65184e1f783828a770cf419c80470c2500fe19e803f02da14ec09f8105027514ee01f853b06b307cc0d381e0807f187c27e851101fe18c401f83590a62058c09e852302a6189c07a81e9033e042c1ce83e306f6014c11f80448c4f0d6429884f300ba124431a80f10c6e189c0f04637860a0bf409381b08c6b058c0be81e486b313f428880ff067a05cc09f863506b2018c279463582d200fc11f80f500a50d660a680450c320dec0f5835903c20e740cf810a8c6707a40f281a703f118c60c081630c6203d40f246318c4e060619e8146807f0cf4023804903ca060401f81468c2f079402981eb047e03e40228617072102fe19b80be8c5f0d4c1b2803281db03b40f1462d821618ae1c383e1073d18a604e839380660e0c1f7836487030e4c1f883808c4f07cc29d46258712040c085862386ba0e82310c3a1008a0d741bf461b866e186a30fc4f301ba0cdc06f80e109be186c263461d8206042a30dc085018518660ba80450746185e1f783768c2b09c404b461383f207920f1c337018507860f1804d03c10d8e1b183d2879f0c34308836386c60fd217dc1cb05f60a32187c30f05b20c921d6c0b301990d861e7818506c20eb40cb4611861a0d2a1d5c3f307550d8e1b183e50651183e17d81968c1b03dc15943d3862e0d2a1afc3f707a506961af83b103490f661f483eb07b1182e0e681988c13094c1194299853208f2303c24f04b50aa6127825b008e0aaa153c2a9009e0a9a302c29d03a60d12301c3f707e9) (ReplayFast.packedGroup 6 0x1882251c3370002007c155449b80120cdc18182fd049e095c00784a90a1a0d5616a82cf08e500163318005047e090c12286930aa90016002869302f20cdc00082af04ea08641aa8508800b095c0bc80e7008a0de41f883c906ee0fbc1b68253001208640ae854f045a0b9c002851b027a00f4251411f89fe04f424d40b583fe07241b940098002002405a805500ba017c03084eb09ce058c32284f0816b047c05a83370002141c310c2ab056a154208fc6210c52187c08f46298012141c19b8001055e02d431086990a4a0914082827502c2047c0f4819f0356185428d84c102ae19e2310c0010a0e047c09f84fd866e0abc18282fd02c607940f481f304f206c208fc0b5001214fa05ac3370002141c1558009016a086408f861f0d35047e10c80b50a0e002408f8525049601e427e83c307c60dec02280df027e13aa08fc219066e000428382ab001205c434d40b5823e02d230ac0ad01be196427581ab03d1153608283370cfa0aaa2a4c1630c4102d600485070d26149412580010432152403c83c307c60dec05a804480f30cdc00082ab00f207ec0ff81110a970cdc11945498292056c29c850c80f3092c19b8001055e09d4155820f059e01e2283c0090a0e14fc09f800100a200242a685078012093c10c8543027e00040288009049e08642a181e503e614da27ec15102b61402254c24f0aa10026004805d00ae017c27381c9092d12960b08052892f139409e8496893b129409e851e8013072400443a5866e094c119820100020aac15a82150a950a6619b823304020584126805300d60a621aac35504f213021ccc69309d90d56073864682bb095c2aa411184320ad42ab40b184ae1a62055c001066e003c15782ab04ea083c16382f5003f0ad42ad400f849e095c2ad400981ce0cdc004825304660054100800f0162127409d815f022215542948549048a007c33083a50155044612584fc801f0cdc0008253055e09d4119820103f600540ea80b1020a127409d817902be01141bd83e3078613f4007820f042a0b3c28340b184a602c428d40098cfe13b400481050a36041e08280b1049e14ba058c001066e0aac10c867c80131a840ae80e70d4a02c400480e702ba003c02240ab82ba05da007c37707de0e8c0ae81770a5100260ae80e7008a0dec1f1839d07860004007850b0caa04340888009033e068410780ab0985003e0228001066e07fc24c800f00a20aac10c8079856a1432007c37907e20d541bb83ef073204ec007801101fa13d400e800b020e01e40c9821509521854283449983fe01141bd83e30786000419b82cf041e09d41578051027603f400140b1808a057c09e813b01fa02c41bb83ef06da12fc25140b1808a0de41f8835506ee0fbc1b68499003a18a4285849b03fe02c224cc37907e20d541bb83ef06da13ec24c81ff003202c605880388d4b0574073804506f60f8c1e1851d09fe146c000833703fe0b3c107821904ea147c12782ae8d4319fc35085548d4709d42a946a180020cdc10c855b0d3f093c34ec2b5055519fe12b867f0d3305bc178467f8cd21a1434c867e800f068400346998d32153c28d82410202154234cc2470486147408085568d0b053c0ac85008cff095c073804506f60f8c1e1839d0cfe146c320816b0d391906284851b02d6190233fc3370002095c157827505560dcc0ff820f058e086417a816b0cfb0ad428f43738a3a04041b9466984ae1a4a323c07b0342154a314c2cf000502c6058800a8c430934278454d8a7e151e0f281f30a6914f6100806b04790936126853980e6014a292c03f0a8d13f62aa82150a9912fe00c803c815709d405544bd80ba13ba259c67f000505c60b882f0893b05ac09d8015066e0954119438b858e000a1b9c2190aad0d5e0a482f08203094401bc16b05e1000601b805d00ae125c03084f1046e13bc000810509ca0e7c17384f2806f03bc01b84d901ea00dc00080f1820a02de28d81c90a7d02be1f183568137055408040378a7202bc24e8525073e000408280dd016e0dcc04d849d006e000406e837907e20e2c05c807b097a12fa05bc0af093a14941cf8001020a037405b80f106e7011407a81018a2e055c2a340f1893a037419b837706f60fbc1f18391070a03d41b984fd0965026e24e809b01e212ca057c0af01ea1274292839f0002041406e85170a8e055c022837907e213e41aa8100893b127429cc39f01de013c19b86210466135e10a820109ad12760e4849d00020414297c2190a3d127600081050a4a03741cf8155008a0dec1f1838506ee0fbc1c8852f093a000408282390a7914be1cf852f0392188208fc21b0236047c29c462180020414077861d8cf6137a24ec001020a139407784cf01ba127406480f309721a3c0eb80f882ab0554314452f8002041411a852f0a7b085428c452f81de072410a84d68a4b0e7c000810501de092c26f8523007e07242a344bd86b212f201bc0370a5200dc292821b0a5d149601b80010246149201bc04f009a0bc401b84f3000200dc08282e309c9040600081050a2e013c19b801d0202002c0fd82e70d0900de0008105009e0134178861f06ea0cf407780dd0c3a14f401b81428c3b186417586950a8d14f60f685470a7a0914124824b0cf914f606e835c89db191c2aa82470ab112ce07984be88bb0ddc02243758296)) (q (ReplayFast.packedGroup 6 0x2fc062824f0a5e0b9c27981ed01f1052e0a584c680f314ac28982e70a6100de003801f02f200dc30d8079003e001c0bc8037066e000406180750022186c07884ed020e0aac15a82190222156c28684990469041e028813b035100de276800509be13340ef82cf000a134402f800301fe132a003c2570d32095c01b861b00f2007c12b80370c3600040788337018601d434282af04ea001c25b850b013e0e1c1f0837d020e0112003c25705da095c19b8001055e09d400f80370c3603c406182f102d601d434282c7000e18f408183a107160f5c1c48107098606840524107860a0bf40da801f067a0ce41148106800f001c25c4037800a136c002803705ca133a0aec50b000e130a03cc0e901c612d200fc00500020cdc334807909aa14940618013003e0b9c0a9c6090a81007e03c801f02be145a03cc66900020cec19b807902a604140b0806b02ba08b412c82330a7a12920a9c079000a000419b8153037608cc26c8013018506ee0a9866902f201e4000833703f6186c061806b00ea057c0dd84e90c36147425c80e9046906ee26385230a2203a40d08625037508d619b8001018601d430d824905ce13fc25c81a1013a0e1c1f0837d008a017427241fb800a13620a9c66902f201e40028001066e0abc13a81530466005400981fb03c6137c26686530496083c1e283d707420fcc002863d099d054e03c833700020abc13a82ab0cd205e411a806b02be0ad4080815304320444173851e82a7000430d84c70a46144427981a102a508d6276800509be133426d82cf03fe083c26583c501fe0f5c1d0810c80d70cf419d833700d508b6002861c82cf12e40b384e482bb001400084dd09be093433d407980f2003e028800500020cdc127800f04a613742ab80c305ce004409d851e80f30864028815d04a613a403c41a9847e06a4022837b07c60e140dd82e70a16043c26141bb898e043c28841a9847e13fc25c81a1008a18c4332417181d2131c261814b85ce12e2087c1a1013901ae05f80c300fe01ac029410180ba0184278406b80d6036a055c2510d25007e0028001066e135400f851680f30014000833709b2146c00fc63b01850016002805d00be139c00f800500ba01e200fc101000a017c02b80610156007c08784a10a4a08dc29a410f83920406002805f0376001402b805d092d02ae05582510d260014078c05f037502ae002806100ae017c00fc52d0a86072424e4005803e001411f80aa803f007c2a88005003e091c1d28556816f076408740b583da043a055c00101370cdc34e4009847e00da002c005027e0024055801f01e202dc002809b020a0dd4022837707de0db405a85430a4a0b9c2a08237097e128205ac1c90013026c0828515016a026c082851701e202dc00283750012000419e83390202041e0ec81f7021d04060828337033e06a425c82af00f61a8a05ac09b020a007c127851e8157007c04d816f015607242a1825105ea0b4429f821b0a8902ae0b781050a3e094417a82d10a36086c290409b813605e4078835d016d026e00f80f1000a02d405581010296072404d85048203007c07880b5015600dc28d40f181ce037c27540b5816a03c4002814b008a04040e4850482030dec1f1839d04a21a02078c01f0392150a05ac00901e2094408083570a2e039c0228379042a0fc428c83c9046a02d4116837281e302dc00f850d0a8605640738106816f001400f852d00020cdc34f401f803e08fc12182450aaa05c412182450aaa08fc178816b016d007e002813f0432007c1aa853e803f03c410c8009003d041e0ec8618803f0c0c17e801f0aa903c633b821901e2086427e8219020e095c14c8505006e053404d851685330864083814f0392086412b82ed058e01141bd83e3073a1902083c0050a51026e08184b2803f0b5419b82e908e500160008005003e026c24d809b047e05841238107049a0e62083c3370aae0a64155409b847e0cdc121824105560a642a7401f800a0584000850706b200140b081050002026c00f81e9033e06ac08382f1007e13140ab804506f60f8c1c285390951131600085390a3d041e28d810702ae01141bd83e3070a140a254c68f0989007e04d8359000a058400084a9003e14e42a141078aaa02ae128855081370d64002816100020cdc04d81e9033e041c349803f015601ec157854d04ea055c2a94107813600141ac810504ae00fc12782530a8e147a055c09b000a00040b081e903560d6408284c50972093417384c281370d640028161020a000419b861505e2026c022837b07c60f0c1558299020e04440ff82e7015518561ac8005020e093c129800f0a8f0b9c2ab453585ce1502283c0e70c29007e082801e89d30b9c2a74359800a13a41ac82190a69140e34784c089fb039c29f44e9843214fc0028355820a086400fc1c90a3500160008005003e08fc27e401f803e001400084fc803f007c00281630002151a03cc00102c607940f984e8803f0014000816303ca07cc00f80df09d1007e12b8005007e058c00081e503e6140c000800502c607a40cf815b059e189c0224005800a007c2a18009049e1a4c29f85250a0a0cdc18182fd06a9007e0028079047e1a4c00f849b866e08fc0008620803f0cdc11f80010556092c00f4079800a126c07380010d2605e4022837b07c60f0c2518079066e) (ReplayFast.packedGroup 6 0x30c03f864b01b5000e00480050006000424681210a1613ec07f85410d0a186c26181a102160e6c1f783a30a5613bc03181ed02e9000e0078121025a02b400f868b0a0a13ac293854509f20384031803901fe053403a807f095e009c01b8003021a089c0054037859a14fa00fc339067a07dc30d830505fa06d434280b7045208ac01b80e90136007c27384e309c206841b4836b07420f5c1bf835b008a016c31f807700e5007e07486850c36007c0678078803f007c1a9849f09ee008c01f409b8d0a00dc19b80c300ea01fc04d84e309c2129c0d080ff004e042c005c00b01820e8204dc337018601fc07486850c3601e604d8501095a13dc34b80ff0c5a01e201bc61b096a00dc25d409b80c60d4a007c61b00020cf418282fd06721224242847b029e03a40fb865f08fe003c0f68105036a186411480b4801f186c00084850cbe11ec23f80e903da026c23c807701de000430d847b066e02fc06280f9072a0e5c1f183e1070a0df4007409b867a033c0a1407980ee0272002c001000a046c08e848680d703bc0354073804e002a003c001090d00160008007001200140378065806a00a6015833d06760cdc01440058c360004240848d08fe11ec0ac80e30342001424882e70906057c09d8011802200e607781e2800b00040b280ab091e0014120804506f60f8c1ce8039022603f4081813b090500e60b2867480130004004803908fa048426940398012000401c81c90012041400084830242145201cc489024214ca00fc06300b2127a004c00909b6007c26a868509a2132426a8037048e136201bc06301c60d4a004c0090a6600dc12c83370d360aa201bc5430002122429f82170d050026004801f0d0a039c01b852b0ab213bc0f6806305d6186201bc03706720cf400f81f7001203cc01c82e109e500e618282fd036a02dc34280e7007207b403182290c3100e61708530806f007c00080370ca2123201bc01f0012000401b81810072193c23f40398d0a000401c864f090100e601c864f01ce018c124804506f60f8c1e181ed00020cdc03282af04ea14ec24540658002093c1d440398002193c2484037800219442424009803e00dc0b58671067a05ac0a3868501ce0004004825700a601a4242800108fe197c1a94037873e00dc128809a806f01cc3278038803f00dc06e801f09aa136c266815900ca187426f813d0492132c24a8023007e01642644065809e1a4a01cc33b0475007e00f8001000d007e17e8037009e1a4c18182d5060a007c28585590caa03cc03c401f806e013c349817905fa0c0c16a84ed01ba013419e833b060a02bc0da80b1003e04e409e813b01b203f407881010a1212dc271811f09ea07fc03d80c9004601640058065007104060d084c1096a124c1678059000503c6000810101e2142424082c90256143a078c10101e204ac1654101866e1194059844a81e30004245847708fe0b3c064844a81630bf418182d500020cf419d8337092214442638555025606842ae82cd08ca1a54059813d01b2112a057c0f3006d01e60da84c30342119a00fc1c9003d01ce00081c9090500de01b815f027a0cec11d806b80e61912032c0af06e100fe326803c806f000401b8007800e122201bc669006e072430e40378cd2147400fc2e10a45001e0938532800b000423f8065091d00060008007000a007c0b681e9035600fc01b865904a601aa01fc01f000e187c03c8007003e00040b681e903560414035803f027d01e600f8105016208b201fc0050cda0b9c3374005800e007c30f800700f203c400f800102da07a40d5819f03ca07ac0828337000a02fc061810700d6031403a825502ce055c01f40f1800e000402e80610a9203c203cc00700020cdc00f810502da07940f481eb033e06ac0878101097a01e405f80c301e2031403a80ab02ce0b9c01f410f800e007c000816d03d206ac082810f0c3e0cdc0888001018601d405f80c5000e07a40cf81e503d601ac0b38157027f095c01f41118ce608b2087c007003e00040b681e9034e079419e8339000a07e4083c001017e031400380ed02da01ac025823f0c2e0114253801b0c5d0016003801f000205b40f481a7000a134a03cc05d000a132200fc01f006f04fc003401f800e0014000830505fa058c0f281e903e61a240d84007800a000419b800709aa030c0098153000e007c28281050a2e0b9c0588524803f0014003868b003e0384275401f803e001c29380050d16135419b8001018601fc25780f10cae0d941f7838306ee053403a800f808a027c11f865c800f001c19b80050002003c01b84d8801f0cdc000800f006f030c0098608801f001412984d70a95001e0038037020a08b430d8171001e153c0038037020a08b419b8001018601fc00f80f102aa01e4276804480f304141bb83ef06ca01e41738657095501e61bb83ef06ca195c2584037801e07ec30d803701d2130201bc01f000e003c0bc81fb01e2186c0ae800702f2007c00781fb0c3603c419b80010186004403a8107006e092412084a2806f0cdc00080c300ea03c430d804506f60f8c1c2835d0976043c280400f800e007c01b8105045a186c078807902e208b419b800109da052c10c8111001e0aaa0a5c3370002030c03a861b02aa052c022837b07c60e140d482af04ea027a0d4c155008a0ddc1f783910002))) (q (q (ReplayFast.packedGroup 6 0xec235827d08d21134033c05900bf05d40a140458076073c23681cf008a073c0e98059027a0132022c27d084900ee01d80f9008a002400381d1039e00ec20a8417082602cc066800b07be183202cc1d1083501160e981d1088d00ee0e7842d007600f60e9840c807700ec07b81d1024e04e404380b7030100ee2208009800e074c0e8827f04f6011401d844703361154004804d08a100ee022827f03a209ec00381d30076105420e81d90166062201dc03d0012022401d80b3085d00f601e80f9086d00f601e843d01e6061405983cb076603aa026c36101e5011613d8007039e07440e98413080a109c21280138166097c044826d02760f2a004c437081e022420e4007854a0a8c14f80090646001c0e78279051206f40768053039e074c0098157008a01040a0403b809a058a004c05f03b20a7c004803b00be074c145827500ce03dc02c840280cf0a2c13a8059084100260e980070076061402f828b04ea07c41dd83bd075600240cb829f0566019c04480590891019e02c846280770744208803b03a2019c13f841c80cf074420b81d103a6100404f805f839e074420981cf083e0a2c14f8275039e06140ee83d307f20ed41fb83d307fa00241fc83ab01d2065c03982b3085101660eb8187031a032a022c0af020a0112003c20704ee0d0c0e9827d04ca09cc13d8279058a001c13a805f05460a9402c405f83a6074419e816d012101660e9809505ae073c18482b902e2019c0cf80ed0252048c02c81b503aa05640f280dd04b6052406a80a500be01ec2e585d50422174203dc07b0b6e16cc2dc85bd0b4603fc071407b82ee0e9c31982e30b6201ec2d040a58ad2158c2b8856b014a159206ac0e701a9019e0e981d1012a073c0e3805900a604bc0828141046e04840bd85610afa15dc2c080df00cd05ee0bd8215023505ee0f081130bd9014e0bd817f00a505c61a181710c9e08f20adc441085a03dc20640d588ea035422b40c7818e056a0bac20302e9066e0ec83ce82c707640b140a381c2028a030c315068d004e118801280bf017c030409d85be0272033c24500cd000e19e80028237046c2fa40398072068a0ccc607049e011c156409f81ee027a085c31503b21a34085834a831f199c1d38648831b03a41fc83ff07560ed4014868702b601cc075401184f200420a5c34f039a052a0c4c61107f20ed41ea82fa830310cc0448418800f0254003410783a2041a0bec1d908b5035e0e980d68137074404d417581120d84137414f81ea0ab2089c1dd02e9036e19f80da81c70b3c089862b00f500de071814f006d02960be82cf078a188c052417d859e07f4125820e82070764081417983ba117a0bac1d9083d05c6038815c817b03dc1d6409f817a032a042c2b50c0d016e14d820700b5004e0098267010a027a0b6c2090585059e0ec816702b501de03b80a0821b0534086416b810e03f2055c31d01550186030805d0b7d01960f6814f00c9022e03b80e10115026e0dc809a8207077423040bd8216040a048c0810121021607780bc8023021400840978056025a09cc2b9027102760e1816b03320d0404e82c082d70c241604169839a06dc04d40e9862e03a41e9416782ca0eea07cc18501f105961da8163830a072a093c3d9061d016e09382c28047016c011415d805600d208ac1d10331029e05381b081db06c40d7811503c900be017809681b70d0406d40eb83b2072a008c0eb0151000e06c80db002201fc076802f0006080400b415b83b207c2090c1210acd0566024804703c9055e0c78191002d041e083819b0316005a041c043020102060408083061505560e980430289054e024804703cd02d61a880b4829707040fa406780ce196a025c04b055904ee1af828c81f70cd418d82828117022c1c080fa81f30c3407c410f821e0d22078c2bd058102ae0de8334807b03c401e404d876e0c340554015809a013c09d8015046500f619483e707560f3401e414385be0b1209fc3330acd04f6044840482730b6c160412d81121022066c0f70199035607b846c807b183c136403b862e0352011c02300790086010803a8197076c1e9409581de0252060c1d101810166176805105dd00ee06580590075049e183827281cf039c19341218b8a08642e1411f842a17ca05bc261053602da07ec0fd0655046e2bd81118432087c2f8410f83de042e01483fe81a7074c06940c181820662072c2b905a5029607f815b021901ee072807b014901ce072807b018e01ca078c2f705f203c2083c18d011a066a081c1db03e1040614e823a81fb0f9c1d5868681f30fb40cb40f384be09b2078c26d032e003c1e840e9834a0fea003c265000d02660e7809881cf0fd41f240dd82d2014a06ac1dd06c5034e14e804301b5033e0b181e8813305f40fc409580fe02f2006c099001a0252064c043028d030618482c2817f09741e6826a8173098c13940b7840e09ca05ac1cd068902c610382c2815f05a40f240ab87d20ca204fc295000d027617f8334813706240cc409380ae19aa03cc093013202040cc4073813e0e3405c406580b6008c31a4045835a0c040d9403987d60ec201bc3ef08b900a61e083be803f0f041dc400f87820eba005c3c1071d00261ee83da800f0cdc148400581aa0d0c06940038012000c0038005008e0194004400580520cf419d8337017e) (ReplayFast.packedGroup 6 0x5a006c085012611c4042803d010a00940c2819304d20c54085834b07f20ffc1d58029001e019c02181f1004e018c04580e90841000600880008013027c0004003800200540588046800301240008035002500060008089009100060008049001600242bd80bb000615fc053833f0682084c04c85790ace010411c80db00a60362004c0450c9e024c024800b001a01cc04b80bb0006036c0048044801b0474022864f000d000600080310016008400d8019001a029c054802b0171006600c801d005e08e42c9402f806202f2010c0450002013410a821b0432003401b803306ce0dbc1b28613005e09e400585a50b5e16a401582390b3200842c740378062015c02e8239006d00be018809304ea01240cf800b00ee028c05080370b3601d4017404d808a09d4024819f04f216ac2e1805d0726028a022c283040e007c025804502ba02ba024c13901760134162805f00f2046402486388013002c0498008809b02ec0784047808e02d405940478b0a17fc10d85fa800701a400140418122014200bc091002d004e0098002807f02440ad403b8286000a01ac34d000500b6048842c804b024421440158666000a008c331000500360018091002200b41a6827f002a17d400680bb0156020c31c815900f617ba006c00d004a02a200ac00304fe0b7400a402d805a0036006859f002201aa016c0030b8a0044006800b0836031401a8203007600c4327802d0b2e036c002805901f602b42f582d7044a17741e3806502c900ee2be809b000614dc1978604806b023c012c64f00750046001800d01260a0405b800305be000c2fa82810126020c0258638801b002c29b85f5001a00ac2f980a90c9e011c0ae812b0b2e04942e285ad00aa17742f58025002203840a68041041600fa015c04d013900360018091001617e40418213005605742f98271013a003403f829d006a0d04055811302a617ba026c003065a0afc040404780fa025c049804d008e057201bc003006e0b5c199806d014a08542e0409f837a000a004c0910012027a05ec5db0bb208542b940bb85be000a05cc55f0432167205bc01f0089024600181c5012102d611082130b1102c60588223043a085c2c140b18162161c108858a8167180410a858c8163087c10c85fc815f181c05440a7810615ec04dc083013617da04fc00b02b600342cd409b844617d204cc2c9059a1604008816f0131020e041821b042e15f2041c0830afd024e13e8002811f17cc2be82150be9021e04385cd0ba6086c2b64087810e086410b856e810f15ac11185ce810b0a040014083843217e200ac285069a0a1400a833480e30a4c21d406f866e10ea036c3330b85016e0ae82730505000e222805b0005013e131843a8007021c02780fd000601ae0058008808b011421d405b8016016c20d4069863a0cd202dc08702d6016a033c19508b1014e03f809c809f002c20d40438d0e116201ac03500d2036201ec00b08b100de04d85cf0b9208542b740238626043a008c02300220212011c0b10046179c2f182110bc9008e31c8011807a179c02a80b10bca01bc03482430bbe16542dd802306de00dc2f4815100221a4201bc06f0bbe00f42f382430b7601a42ca802306da00dc33b85e08047008c2eb403d80da01c42ca8575012601c4036859500aa0d9c1b784bf0ae9004606f80e10b6a00442d340158632023a001c043002a18141818003058500560e9806702aa00f40af80150176013c1178052809f01ac041401582aa074c03380d300fe030c023804f002a020c15b825b01050276138802e803f0a2c153400f8052003c00f809e8137026c10982210ad5026e2e3821b0ad1026612882f280e70c8c039408985b60222048c34f013101ce0c880a680c301cc030407b80f60834081400b8136002a00bc1d902f1002e00581c3002e0244222408f863e0a1201cc317069200e41fd407b83ba05f203cc137011e04d2005c0790015014603d842a802f05a400b8051039a06fc04e405180a206fc00b80af0542033a057c351039a07d204ec35103f1005e04e8017051101460df80af00a20a5c059860a816302c42ba40b3860a02d2028c28700a202ba058c5e50432179a02bc05700ba1642054c11b0152047c2be404181fe010408640518502052c0b48050815f027414240a9822208442bc405181ea053c02881e880f301e406040a5827e15ba04fc163018e1a1a04ac28f01de190a048c423010e0c44192842d07ca180c0654009801210d2047c1610231005e058801700b501e6102820904e2041a001c33b000501060a6818e806f018c01b400b83a2002c08a818b011e01e4020814707e60512047c15507e600f2046c64f02650226190811701c9021e09c82d90885005e15d82bd002d01ee20580f7087d012e023804a80e702fc1fc4017811e023400b406780860a7406c405f826a04c4016805980de00d2026c07d0151011614980b8807b074c064403b853a08f2003c007028d004e16f80aa801707440ce4009881a022420d40078016074c01d84570012110402280f70076001c0058059087a02cc0b3400b808a016413e8013009a00f421a808904be09b41e8800b0179013600381d3080e09f40038067085d004e003800903a609f402c801308a6017c237401384fa004c227812d0099004e0098430808b011400381cf03a6)) (q (ReplayFast.packedGroup 2 0x10d4005841b005a0024211803b0272060c0ed8203088618dc0118061007205cc21c8109011a001a000c0090002024c00682b10331000600682b10126007c0258071009e000431c805a8003003415880bb0006021c138803f0126007c038806f0002001406b80d1068900160498005012a0402006c00d010a) (ReplayFast.packedGroup 0 0xbb0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12109 : (runProg 5 (evenMask 217) (s12109,get4 s12109 0) p12109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u29 := (R (R (R (R (R Z4823 u12 12) u56 56) u76 76) u93 93) u120 120)
  have u36 := (R (R (R (R (R Z4846 u12 12) u56 56) u76 76) u100 100) u120 120)
  have u53 := (R (R (R (R (R Z4898 u12 12) u56 56) u76 76) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120) u127 127)
  have u50 := (R u62 (R u54 (R u53 Z2777 53) 54) 62)
  have u38 := (R u62 (R u54 (R u53 Z2780 53) 54) 62)
  have u22 := (R u62 (R u54 (R u53 Z2781 53) 54) 62)
  have u86 := (R (R (R (R (R Z4781 u12 12) u22 22) u56 56) u76 76) u120 120)
  have u102 := (R (R (R (R (R Z4856 u12 12) u38 38) u56 56) u76 76) u120 120)
  have u114 := (R (R (R (R (R Z4891 u12 12) u50 50) u56 56) u76 76) u120 120)
  have u82 := (R u114 (R u86 (R u84 Z903 84) 86) 114)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s12109 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u65 Z1692 65),(R (R Z4735 u12 12) u76 76),(R Z7825 u99 99)⟩,⟨(R u65 Z421 65),(R u108 Z2280 108),Z5980,(R u65 Z421 65)⟩,⟨(R u1 Z817 1),(R u121 Z2957 121),Z6408,(R u1 Z817 1)⟩,⟨(R u86 Z1222 86),Z3413,(R Z6847 u28 28),(R u86 Z1222 86)⟩⟩,⟨⟨(R u1 Z40 1),(R u36 Z1834 36),(R (R Z4806 u12 12) u76 76),(R u1 Z40 1)⟩,⟨(R (R Z517 u3 3) u12 12),(R u111 Z2434 111),Z6068,(R (R Z517 u3 3) u12 12)⟩,⟨(R u84 Z1004 84),(R u121 Z3059 121),Z6488,(R u84 Z1004 84)⟩,⟨Z1358,Z3505,(R Z7190 u80 80),Z1358⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R u7 Z1981 7),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z650 u69 69) u93 93),(R (R (R u114 (R Z2608 u82 82) 114) u118 118) u122 122),(R Z6208 u99 99),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u118 118),(R u126 Z3203 126),Z6580,(R (R u86 (R Z1125 u82 82) 86) u118 118)⟩,⟨Z1433,Z3620,(R (R Z7445 u28 28) u80 80),Z1433⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z2112 121),Z5438,(R u7 Z341 7)⟩,⟨(R u7 Z710 7),(R u54 (R u53 Z2722 53) 54),(R (R Z6296 u80 80) u82 82),(R u7 Z710 7)⟩,⟨(R u71 Z1161 71),Z3337,(R Z6769 u28 28),(R u71 Z1161 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z3823,(R Z7588 u28 28),(R (R Z1601 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u114 Z1758 114),(R (R Z4744 u12 12) u76 76),(R u1 Z17 1)⟩,⟨Z459,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5996,Z459⟩,⟨Z917,(R u121 Z2962 121),(R Z6424 u99 99),Z917⟩,⟨(R u121 Z1265 121),Z3428,(R Z6864 u99 99),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z62 65),(R u53 Z1885 53),(R (R Z4831 u12 12) u76 76),(R u65 Z62 65)⟩,⟨(R (R Z541 u67 67) u76 76),(R (R u111 Z2450 111) u127 127),Z6120,(R (R Z541 u67 67) u76 76)⟩,⟨(R u84 Z1014 84),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6508 u99 99),(R u84 Z1014 84)⟩,⟨Z1375,Z3550,(R Z7249 u28 28),Z1375⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1993 7),Z4959,(R u71 Z321 71)⟩,⟨Z654,Z2619,(R Z6236 u80 80),Z654⟩,⟨Z1129,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6604 u99 99),Z1129⟩,⟨(R u29 Z1461 29),Z3663,(R Z7466 u80 80),(R u29 Z1461 29)⟩⟩,⟨⟨(R u71 Z361 71),Z2136,Z5609,(R u71 Z361 71)⟩,⟨(R u7 Z722 7),(R u63 (R u53 Z2836 53) 63),(R (R Z6312 u28 28) u80 80),(R u7 Z722 7)⟩,⟨(R u71 Z1169 71),Z3353,(R Z6785 u80 80),(R u71 Z1169 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z3860,(R Z7596 u28 28),(R (R Z1605 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u36 Z1819 36),(R (R Z4784 u12 12) u76 76),(R u65 Z31 65)⟩,⟨(R Z487 u76 76),Z2346,Z6028,(R Z487 u76 76)⟩,⟨(R (R Z942 u3 3) u20 20),(R u57 Z3022 57),Z6448,(R (R Z942 u3 3) u20 20)⟩,⟨(R u121 Z1277 121),Z3469,(R (R Z6936 u28 28) u80 80),(R u121 Z1277 121)⟩⟩,⟨⟨Z141,(R u102 Z1902 102),(R (R Z4861 u12 12) u76 76),Z141⟩,⟨Z606,Z2454,Z6168,Z606⟩,⟨(R u84 (R Z1018 u82 82) 84),(R u108 Z3116 108),Z6532,(R u84 (R Z1018 u82 82) 84)⟩,⟨Z1391,Z3575,(R Z7295 u80 80),Z1391⟩⟩,⟨⟨(R u71 Z332 71),(R u71 Z2013 71),Z5019,(R u71 Z332 71)⟩,⟨Z686,Z2646,Z6252,Z686⟩,⟨(R u7 Z1139 7),(R u126 Z3306 126),(R Z6636 u99 99),(R u7 Z1139 7)⟩,⟨(R u126 (R u86 Z1544 86) 126),Z3715,(R (R Z7473 u80 80) u99 99),(R u126 (R u86 Z1544 86) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R u108 Z2177 108),(R (R Z5799 u56 56) u120 120),(R u71 Z367 71)⟩,⟨(R u71 Z748 71),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6332 u80 80),(R u71 Z748 71)⟩,⟨(R u71 Z1175 71),Z3375,(R Z6792 u80 80),(R u71 Z1175 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3868,(R (R Z7741 u28 28) u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u36 Z1825 36),(R (R Z4794 u12 12) u76 76),(R u1 Z36 1)⟩,⟨(R Z492 u76 76),(R u126 (R u102 Z2388 102) 126),(R Z6048 u82 82),(R Z492 u76 76)⟩,⟨(R Z969 u67 67),(R u121 Z3046 121),Z6464,(R Z969 u67 67)⟩,⟨(R (R Z1336 u82 82) u122 122),Z3488,(R Z7043 u28 28),(R (R Z1336 u82 82) u122 122)⟩⟩,⟨⟨(R (R Z268 u5 5) u22 22),(R u102 Z1963 102),(R (R (R (R Z4873 u12 12) u56 56) u76 76) u120 120),(R (R Z268 u5 5) u22 22)⟩,⟨(R Z621 u5 5),(R u121 (R u114 Z2535 114) 121),Z6188,(R Z621 u5 5)⟩,⟨Z1023,(R u126 Z3195 126),(R Z6564 u28 28),Z1023⟩,⟨(R u84 Z1422 84),Z3596,(R Z7412 u80 80),(R u84 Z1422 84)⟩⟩,⟨⟨(R u7 Z336 7),Z2030,(R (R Z5400 u56 56) u120 120),(R u7 Z336 7)⟩,⟨(R Z702 u80 80),(R u36 Z2674 36),(R Z6268 u99 99),(R Z702 u80 80)⟩,⟨(R u7 Z1146 7),Z3322,Z6672,(R u7 Z1146 7)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z3760,(R (R Z7523 u28 28) u82 82),(R u63 (R u29 Z1557 29) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R u111 (R u108 Z2222 108) 111),Z5960,(R u1 Z392 1)⟩,⟨(R Z779 u12 12),(R u57 Z2941 57),(R Z6368 u82 82),(R Z779 u12 12)⟩,⟨(R (R Z1207 u20 20) u56 56),Z3384,(R Z6840 u28 28),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z1658 u80 80),Z3882,(R Z7761 u28 28),(R Z1658 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1712,(R (R Z4736 u12 12) u76 76),(R u1 Z6 1)⟩,⟨(R u65 Z422 65),(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5984,(R u65 Z422 65)⟩,⟨(R u1 Z823 1),(R u121 Z2958 121),(R Z6412 u28 28),(R u1 Z823 1)⟩,⟨(R u57 Z1239 57),Z3422,(R Z6856 u99 99),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z41 1),(R u36 Z1837 36),(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120),(R u1 Z41 1)⟩,⟨(R (R Z518 u3 3) u12 12),(R u111 Z2438 111),(R Z6076 u99 99),(R (R Z518 u3 3) u12 12)⟩,⟨(R u84 Z1005 84),(R u121 Z3060 121),Z6492,(R u84 Z1005 84)⟩,⟨(R Z1363 u28 28),Z3545,(R Z7191 u80 80),(R Z1363 u28 28)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R u7 Z1984 7),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z651 u69 69) u93 93),(R (R (R u114 (R Z2611 u82 82) 114) u118 118) u122 122),Z6212,(R (R Z651 u69 69) u93 93)⟩,⟨(R (R u86 Z1126 86) u118 118),(R u126 Z3209 126),Z6584,(R (R u86 Z1126 86) u118 118)⟩,⟨(R u84 Z1435 84),Z3645,(R (R (R Z7446 u28 28) u80 80) u99 99),(R u84 Z1435 84)⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z2115 121),Z5466,(R u7 Z342 7)⟩,⟨(R u7 Z713 7),(R u54 (R u53 Z2723 53) 54),(R Z6300 u80 80),(R u7 Z713 7)⟩,⟨(R u71 Z1163 71),Z3341,(R (R Z6779 u80 80) u82 82),(R u71 Z1163 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z3854,(R Z7589 u28 28),(R (R Z1602 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u36 Z1771 36),(R (R Z4746 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z462 u12 12),Z2295,(R Z6004 u99 99),(R Z462 u12 12)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R u121 Z2964 121) u122 122),Z6428,(R (R Z938 u3 3) u20 20)⟩,⟨(R u121 Z1270 121),Z3443,(R Z6867 u99 99),(R u121 Z1270 121)⟩⟩,⟨⟨(R u65 Z63 65),(R u53 Z1888 53),(R (R Z4833 u12 12) u76 76),(R u65 Z63 65)⟩,⟨(R (R Z544 u67 67) u76 76),(R (R u111 Z2451 111) u127 127),Z6124,(R (R Z544 u67 67) u76 76)⟩,⟨(R u84 Z1015 84),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6512,(R u84 Z1015 84)⟩,⟨Z1384,Z3564,(R (R Z7250 u28 28) u99 99),Z1384⟩⟩,⟨⟨(R u71 Z322 71),(R u7 Z1996 7),Z4961,(R u71 Z322 71)⟩,⟨Z663,Z2620,(R Z6240 u82 82),Z663⟩,⟨(R u7 Z1132 7),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6612,(R u7 Z1132 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z3707,(R Z7467 u80 80),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z2157 u44 44) u46 46) u58 58),Z5630,(R u71 Z363 71)⟩,⟨(R u71 Z742 71),(R u63 (R u53 Z2839 53) 63),(R Z6316 u80 80),(R u71 Z742 71)⟩,⟨(R u71 Z1171 71),Z3357,(R (R Z6786 u80 80) u99 99),(R u71 Z1171 71)⟩,⟨Z1606,Z3861,(R Z7692 u28 28),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u36 Z1821 36),(R (R Z4786 u12 12) u76 76),(R u65 Z32 65)⟩,⟨(R Z488 u76 76),(R u126 Z2380 126),Z6036,(R Z488 u76 76)⟩,⟨(R Z943 u3 3),(R u63 (R u57 Z3029 57) 63),Z6452,(R Z943 u3 3)⟩,⟨Z1288,Z3470,(R (R Z6949 u28 28) u82 82),Z1288⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z1923 u69 69) u117 117),(R (R Z4863 u12 12) u76 76),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u29 Z609 29),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6172,(R u29 Z609 29)⟩,⟨(R u84 (R Z1019 u82 82) 84),(R u108 Z3117 108),(R Z6536 u28 28),(R u84 (R Z1019 u82 82) 84)⟩,⟨Z1392,Z3589,(R Z7296 u80 80),Z1392⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u111 (R u71 Z2018 71) 111),Z5029,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z699 u80 80),(R Z2663 u99 99),(R Z6256 u28 28),(R Z699 u80 80)⟩,⟨(R u7 Z1141 7),Z3318,(R Z6648 u99 99),(R u7 Z1141 7)⟩,⟨(R u126 (R u86 Z1546 86) 126),Z3733,(R Z7481 u80 80),(R u126 (R u86 Z1546 86) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z2187 u122 122),(R (R Z5829 u56 56) u120 120),(R u71 Z370 71)⟩,⟨(R u111 (R u71 Z749 71) 111),(R (R Z2876 u120 120) u127 127),(R Z6348 u80 80),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1182,Z3376,(R (R Z6796 u28 28) u82 82),Z1182⟩,⟨Z1637,Z3875,(R Z7743 u28 28),Z1637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u36 Z1828 36),(R (R (R (R Z4796 u12 12) u56 56) u76 76) u120 120),(R u1 Z37 1)⟩,⟨Z493,(R u126 (R u102 Z2391 102) 126),Z6052,Z493⟩,⟨(R u84 Z1001 84),(R u121 Z3047 121),(R Z6468 u99 99),(R u84 Z1001 84)⟩,⟨(R (R Z1339 u82 82) u122 122),Z3498,(R (R Z7072 u28 28) u80 80),(R (R Z1339 u82 82) u122 122)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R (R u102 Z1974 102) u118 118),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120),(R (R Z269 u5 5) u38 38)⟩,⟨Z629,(R u121 (R u114 Z2541 114) 121),Z6192,Z629⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u126 Z3198 126),(R Z6568 u28 28),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u84 Z1425 84),Z3615,(R (R Z7413 u28 28) u80 80),(R u84 Z1425 84)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z2081 u100 100) u120 120),Z5434,(R u7 Z337 7)⟩,⟨(R Z704 u80 80),(R u114 (R u84 Z2696 84) 114),Z6272,(R Z704 u80 80)⟩,⟨(R u7 Z1148 7),Z3325,Z6688,(R u7 Z1148 7)⟩,⟨(R u63 Z1560 63),Z3762,(R (R (R Z7524 u28 28) u82 82) u99 99),(R u63 Z1560 63)⟩⟩,⟨⟨(R u1 Z398 1),(R u108 Z2269 108),Z5964,(R u1 Z398 1)⟩,⟨(R Z780 u12 12),(R u57 Z2947 57),(R Z6380 u82 82),(R Z780 u12 12)⟩,⟨(R u86 (R u84 Z1209 84) 86),Z3385,(R (R Z6841 u28 28) u99 99),(R u86 (R u84 Z1209 84) 86)⟩,⟨Z1659,Z3883,(R Z7798 u99 99),Z1659⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u114 Z1746 114),(R (R Z4738 u12 12) u76 76),(R u1 Z7 1)⟩,⟨(R u65 Z424 65),(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5988,(R u65 Z424 65)⟩,⟨(R u65 Z849 65),(R u121 Z2960 121),Z6416,(R u65 Z849 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z3425,Z6858,(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨(R u1 Z42 1),(R (R u36 Z1844 36) u44 44),(R (R Z4828 u12 12) u76 76),(R u1 Z42 1)⟩,⟨(R Z519 u3 3),(R u111 Z2440 111),Z6084,(R Z519 u3 3)⟩,⟨(R u84 Z1006 84),(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6496 u28 28),(R u84 Z1006 84)⟩,⟨(R Z1364 u28 28),Z3546,(R (R Z7192 u28 28) u80 80),(R Z1364 u28 28)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1987 7),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z652,(R (R (R u114 (R Z2612 u82 82) 114) u118 118) u122 122),Z6216,Z652⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R u126 (R (R Z3210 u118 118) u122 122) 126),Z6596,(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u84 Z1438 84),Z3649,(R (R Z7448 u28 28) u80 80),(R u84 Z1438 84)⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z2121 121),Z5483,(R u7 Z343 7)⟩,⟨(R u7 Z716 7),(R u54 (R u53 Z2729 53) 54),(R Z6304 u80 80),(R u7 Z716 7)⟩,⟨(R u71 Z1165 71),Z3351,(R Z6780 u80 80),(R u71 Z1165 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z3858,(R (R Z7590 u28 28) u99 99),(R (R Z1603 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u36 Z1773 36),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120),(R u65 Z21 65)⟩,⟨Z476,(R (R (R Z2318 u46 46) u47 47) u61 61),Z6008,Z476⟩,⟨(R (R Z940 u3 3) u20 20),(R u63 (R u57 Z3019 57) 63),Z6432,(R (R Z940 u3 3) u20 20)⟩,⟨(R u121 Z1271 121),Z3445,Z6876,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1893 u5 5) u38 38),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120),(R u65 Z65 65)⟩,⟨Z599,(R (R u111 Z2452 111) u127 127),Z6128,Z599⟩,⟨(R u84 Z1016 84),(R u108 Z3105 108),Z6516,(R u84 Z1016 84)⟩,⟨Z1388,Z3569,(R Z7252 u28 28),Z1388⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z2007 71),Z4983,(R u71 Z330 71)⟩,⟨(R (R Z675 u30 30) u46 46),Z2623,Z6244,(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1135 7),(R u126 Z3302 126),Z6628,(R u7 Z1135 7)⟩,⟨(R u126 Z1539 126),Z3708,(R (R Z7469 u80 80) u99 99),(R u126 Z1539 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5650 u56 56) u120 120),(R u71 Z364 71)⟩,⟨(R u71 Z745 71),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6324 u80 80) u99 99),(R u71 Z745 71)⟩,⟨(R u71 Z1172 71),Z3372,(R Z6788 u80 80),(R u71 Z1172 71)⟩,⟨Z1614,Z3864,(R Z7733 u28 28),Z1614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u36 Z1822 36),(R (R Z4791 u12 12) u76 76),(R u65 Z33 65)⟩,⟨(R Z489 u76 76),(R u126 (R u102 Z2382 102) 126),Z6040,(R Z489 u76 76)⟩,⟨(R u84 Z948 84),(R u63 (R u57 Z3030 57) 63),(R Z6456 u28 28),(R u84 Z948 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3471,(R Z6961 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R u102 Z1951 102),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u29 Z615 29),(R u111 (R u108 Z2485 108) 111),(R Z6176 u80 80),(R u29 Z615 29)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z3119 u122 122),(R (R Z6544 u28 28) u99 99),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1393,Z3591,(R Z7322 u28 28),Z1393⟩⟩,⟨⟨Z334,(R u71 Z2019 71),Z5034,Z334⟩,⟨(R Z700 u80 80),(R Z2665 u99 99),Z6260,(R Z700 u80 80)⟩,⟨(R u7 Z1143 7),Z3319,(R Z6652 u99 99),(R u7 Z1143 7)⟩,⟨Z1553,Z3735,(R Z7482 u80 80),Z1553⟩⟩,⟨⟨Z387,Z2189,(R (R Z5850 u56 56) u120 120),Z387⟩,⟨(R u111 (R u71 Z751 71) 111),(R (R Z2877 u117 117) u127 127),(R Z6352 u82 82),(R u111 (R u71 Z751 71) 111)⟩,⟨(R (R Z1203 u20 20) u22 22),Z3378,(R Z6808 u28 28),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z1655 u80 80),Z3880,(R (R Z7749 u28 28) u99 99),(R Z1655 u80 80)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u36 Z1830 36),(R (R Z4797 u12 12) u76 76),(R u1 Z38 1)⟩,⟨(R (R Z514 u3 3) u12 12),(R u126 (R u102 Z2394 102) 126),Z6056,(R (R Z514 u3 3) u12 12)⟩,⟨(R u84 Z1002 84),(R u121 Z3048 121),Z6472,(R u84 Z1002 84)⟩,⟨(R (R Z1340 u82 82) u122 122),Z3501,(R (R Z7130 u28 28) u99 99),(R (R Z1340 u82 82) u122 122)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),(R (R u102 Z1976 102) u118 118),(R (R Z4881 u12 12) u76 76),(R (R (R Z270 u5 5) u22 22) u38 38)⟩,⟨(R (R Z646 u69 69) u93 93),(R u121 (R u114 Z2542 114) 121),(R Z6196 u28 28),(R (R Z646 u69 69) u93 93)⟩,⟨(R u86 Z1105 86),(R u126 Z3199 126),Z6572,(R u86 Z1105 86)⟩,⟨(R u84 Z1429 84),Z3618,(R (R Z7437 u80 80) u99 99),(R u84 Z1429 84)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z2086 57),Z5435,(R u7 Z339 7)⟩,⟨Z705,(R u84 Z2701 84),Z6276,Z705⟩,⟨(R u7 Z1149 7),Z3326,Z6712,(R u7 Z1149 7)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z3763,(R (R Z7526 u28 28) u82 82),(R u63 (R u29 Z1566 29) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R u108 Z2271 108),Z5968,(R u65 Z415 65)⟩,⟨Z811,(R u121 Z2954 121),(R Z6400 u82 82),Z811⟩,⟨(R u86 (R u84 Z1219 84) 86),Z3386,(R Z6843 u28 28),(R u86 (R u84 Z1219 84) 86)⟩,⟨(R u1 Z1663 1),Z3885,(R Z7801 u99 99),(R u1 Z1663 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u114 (R u102 Z1755 102) 114),(R (R Z4743 u12 12) u76 76),(R u1 Z15 1)⟩,⟨Z440,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5992 u28 28),Z440⟩,⟨(R (R Z885 u20 20) u22 22),(R u121 Z2961 121),Z6420,(R (R Z885 u20 20) u22 22)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z3427,Z6861,(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u1 Z43 1),(R u53 Z1883 53),(R (R Z4830 u12 12) u76 76),(R u1 Z43 1)⟩,⟨Z535,(R (R u111 Z2448 111) u127 127),(R Z6112 u80 80),Z535⟩,⟨(R u84 Z1013 84),(R (R (R Z3093 u28 28) u58 58) u64 64),Z6500,(R u84 Z1013 84)⟩,⟨Z1372,Z3547,(R Z7217 u28 28),Z1372⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1990 7),(R (R Z4949 u56 56) u120 120),(R u71 Z320 71)⟩,⟨Z653,Z2613,Z6232,Z653⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u118 118),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6600,(R (R u86 (R Z1128 u82 82) 86) u118 118)⟩,⟨(R Z1443 u76 76),Z3653,(R (R Z7461 u80 80) u99 99),(R Z1443 u76 76)⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z2126 121),(R (R Z5500 u56 56) u120 120),(R u7 Z344 7)⟩,⟨(R u7 Z719 7),(R u53 Z2735 53),(R Z6308 u80 80),(R u7 Z719 7)⟩,⟨(R u71 Z1167 71),Z3352,(R (R Z6783 u28 28) u80 80),(R u71 Z1167 71)⟩,⟨(R Z1604 u127 127),Z3859,(R Z7592 u28 28),(R Z1604 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1791 u3 3),(R (R Z4749 u12 12) u76 76),(R u65 Z22 65)⟩,⟨Z486,(R u111 Z2336 111),Z6012,Z486⟩,⟨(R (R Z941 u3 3) u20 20),(R u57 Z3020 57),Z6444,(R (R Z941 u3 3) u20 20)⟩,⟨(R u121 Z1276 121),Z3458,(R Z6907 u28 28),(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z70 65),(R u102 Z1899 102),(R (R Z4860 u12 12) u76 76),(R u65 Z70 65)⟩,⟨(R u29 Z605 29),(R (R u111 Z2453 111) u127 127),Z6136,(R u29 Z605 29)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R u108 Z3114 108),Z6528,(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1390,Z3570,(R Z7255 u28 28),Z1390⟩⟩,⟨⟨(R u71 Z331 71),(R u111 (R u71 Z2012 71) 111),Z5014,(R u71 Z331 71)⟩,⟨Z683,Z2632,Z6248,Z683⟩,⟨(R u7 Z1137 7),(R u126 Z3303 126),(R Z6632 u99 99),(R u7 Z1137 7)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z3713,(R (R Z7472 u80 80) u99 99),(R u126 (R u86 Z1541 86) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z2162 u44 44) u46 46) u58 58),Z5761,(R u71 Z366 71)⟩,⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6328 u80 80),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u71 Z1174 71),Z3373,(R Z6791 u80 80),(R u71 Z1174 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3866,(R Z7736 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u36 Z1824 36),(R (R Z4792 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z490 u76 76),(R u126 Z2386 126),(R Z6044 u80 80),(R Z490 u76 76)⟩,⟨(R u84 Z952 84),(R u63 (R u57 Z3031 57) 63),Z6460,(R u84 Z952 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3472,(R Z6996 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z247,(R u102 Z1954 102),(R (R Z4866 u12 12) u76 76),Z247⟩,⟨(R u29 Z618 29),(R u108 Z2497 108),Z6184,(R u29 Z618 29)⟩,⟨(R u84 (R Z1022 u82 82) 84),(R u126 (R u121 Z3156 121) 126),(R Z6552 u28 28),(R u84 (R Z1022 u82 82) 84)⟩,⟨Z1421,Z3593,(R (R Z7400 u80 80) u82 82),Z1421⟩⟩,⟨⟨(R u7 Z335 7),(R u111 (R u71 Z2023 71) 111),(R (R Z5054 u56 56) u120 120),(R u7 Z335 7)⟩,⟨(R Z701 u80 80),Z2666,Z6264,(R Z701 u80 80)⟩,⟨(R u7 Z1145 7),Z3321,Z6656,(R u7 Z1145 7)⟩,⟨(R u29 Z1554 29),Z3756,(R (R Z7491 u28 28) u82 82),(R u29 Z1554 29)⟩⟩,⟨⟨(R u1 Z389 1),(R u111 (R u108 Z2221 108) 111),Z5956,(R u1 Z389 1)⟩,⟨Z774,(R u57 Z2940 57),(R Z6360 u82 82),Z774⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),Z3382,(R Z6829 u28 28),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R Z1656 u80 80),Z3881,(R (R Z7752 u28 28) u99 99),(R Z1656 u80 80)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1831 36),(R (R Z4800 u12 12) u76 76),(R u1 Z39 1)⟩,⟨(R (R Z515 u3 3) u12 12),(R u111 Z2428 111),Z6060,(R (R Z515 u3 3) u12 12)⟩,⟨(R u84 Z1003 84),(R u121 Z3058 121),Z6476,(R u84 Z1003 84)⟩,⟨Z1341,Z3503,(R Z7132 u28 28),Z1341⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z1977,(R (R Z4884 u12 12) u76 76),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z649 u69 69) u93 93),(R u114 Z2589 114),Z6200,(R (R Z649 u69 69) u93 93)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u118 118),(R u126 Z3202 126),(R Z6576 u99 99),(R (R u86 (R Z1124 u82 82) 86) u118 118)⟩,⟨(R u84 Z1431 84),Z3619,(R Z7439 u80 80),(R u84 Z1431 84)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z2089 57),Z5436,(R u7 Z340 7)⟩,⟨(R u7 Z707 7),(R u114 (R u84 Z2707 84) 114),Z6292,(R u7 Z707 7)⟩,⟨(R u71 Z1158 71),Z3333,(R Z6738 u28 28),(R u71 Z1158 71)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z3764,(R Z7578 u28 28),(R u63 (R u29 Z1569 29) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R u108 Z2274 108),(R Z5972 u80 80),(R u65 Z418 65)⟩,⟨(R u1 Z814 1),(R u121 Z2955 121),Z6404,(R u1 Z814 1)⟩,⟨(R u86 (R u84 Z1220 84) 86),Z3388,(R Z6846 u28 28),(R u86 (R u84 Z1220 84) 86)⟩,⟨(R u1 Z1672 1),Z3886,Z7810,(R u1 Z1672 1)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12109 ok12109)
