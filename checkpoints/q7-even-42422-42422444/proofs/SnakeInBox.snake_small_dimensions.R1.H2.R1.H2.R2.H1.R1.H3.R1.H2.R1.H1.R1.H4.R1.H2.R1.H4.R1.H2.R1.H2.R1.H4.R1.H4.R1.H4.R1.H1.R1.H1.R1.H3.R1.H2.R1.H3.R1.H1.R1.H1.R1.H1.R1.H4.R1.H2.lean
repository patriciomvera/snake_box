import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408231) (lf 57349) (lf 57349)) (node (lf 55528894275589) (lf 1144050654123114616) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111478853827) (lf 8043681241621995257920) (lf 117111478853827) (lf 117111478853827)) (node (lf 134155788370116) (lf 84671522357256) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 13490135177) (lf 1143997877564981272) (lf 13490135177) (lf 13490135177)) (node (lf 95119232770189) (lf 9371972893730832941080) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328513094792527882) (lf 9371972920119112007752) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 6272613637970259607564) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 1026920777309929483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 981879283881033772) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698586323) (lf 9371972933313251541088) (lf 14698586323) (lf 14698586323)) (node (lf 140204310257855) (lf 108861718052886) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 720660063086346376) (lf 1144030862041055243) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581245) (lf 8412724202890844700724) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 16443015204) (lf 1810645) (lf 1810645)) (node (lf 3178801) (lf 11409358890) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 8486313005409049673752) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 963875880487796800) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7305658325498614562824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11610988677) (lf 1035922479140667403) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 9371756731943835041836) (lf 7449600047) (lf 7449600047)) (node (lf 120960239353996) (lf 9371927890719907987540) (lf 120960239353996) (lf 120960239353996)) (node (lf 1728691) (lf 7453376395475658784780) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235077) (lf 981890277923356683) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578662) (lf 1144008871808679980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653364884) (lf 1103458883646619656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 107762474844186) (lf 3547567) (lf 3547567))) (node (node (lf 156132396138508) (lf 1035947770123173978) (lf 156132396138508) (lf 156132396138508)) (node (lf 12953575599) (lf 8265006136212335362102) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195735) (lf 134704134553680) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211583) (lf 1071965575314260038) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483200005) (lf 83571943604235) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 9371810764144247308312) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 9371972915721065496640) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598311496) (lf 101164197412872) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 2214731789) (lf 900818890580885556) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 8486484176279750525014) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 7010483405318030360596) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 1144019867797536832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 8043645206227906461748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1103469879031496716) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211543) (lf 882793494874718240) (lf 3211543) (lf 3211543))) (node (node (lf 4362346513) (lf 123152416636939) (lf 4362346513) (lf 4362346513)) (node (lf 106115691421881) (lf 8486457137089800208438) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556818464) (lf 2007144) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260743) (lf 130855037943876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 954846692946640920) (lf 319495) (lf 319495)) (node (lf 101166882275464) (lf 8043744270026546003992) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729796874249) (lf 963880278534307912) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438291535) (lf 122054918258696) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879587985) (lf 1116991672695062580) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 8412724223781565628506) (lf 15101206729) (lf 15101206729)) (node (lf 25233924200) (lf 87970996813846) (lf 25233924200) (lf 25233924200))) (node (node (lf 18143619768329) (lf 1117002668079775816) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 8412670159695316156468) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 1103486372243030036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 909828290939273254) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 1117018061242564708) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 9371927874227233570870) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 7305577260705321746440) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 15972810856) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286727) (lf 3342697) (lf 286727) (lf 286727)) (node (lf 11611185315) (lf 7379472332187444281368) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 900825485704495168) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 819749693805658123) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 1143997876692402200) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 981897982089117834) (lf 1144024264971468872) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 90169349013516) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 100062672109575) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447573) (lf 8486511174787770613804) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134467) (lf 1117015860944126048) (lf 14430134467) (lf 14430134467)) (node (lf 140204243140798) (lf 114359276273686) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 828750302635262088) (lf 1026938369496236039) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559213) (lf 8486529193584326639668) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 1103492970520854566) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326257) (lf 104465416306736) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 8043600154838469885976) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 8412697187890150195264) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 8781397851398063046664) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 94567328989228) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 7896026213243641315372) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 9150593983432754987092) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 9396092940) (lf 2007253) (lf 2007253))) (node (node (lf 954846693886673028) (lf 1026926274868150283) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 7822239241346715402292) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1103475376321282056) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 122056126218266) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 1117012563415990362) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117039) (lf 9150449851752004452406) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 1103490773108179006) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 107764890763326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 126452897726475) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 8486403077401597247512) (lf 11208532105) (lf 11208532105)) (node (lf 8486466157489772093574) (lf 1144019866924957760) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181459531) (lf 7453367386077380771848) (lf 7181459531) (lf 7181459531))) (node (node (lf 3288473609) (lf 963869285364187188) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 9371810775139363586092) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 8486511197877514797142) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 91269397528596) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615582834835) (lf 1008916276754251848) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 9150449850652492824628) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 1103478675124649996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326231) (lf 111061412429856) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293649) (lf 1144037459715145824) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557171361) (lf 8043744286519220420662) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025212113) (lf 5903588682303826657288) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195211) (lf 114362497499206) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 1008889888475185176) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 963853890255241240) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614661) (lf 8486484168583169130568) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 8781650052977196253192) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 1144013269854748683) (lf 1543675923) (lf 1543675923)) (node (lf 3691405347) (lf 9150539918246993887276) (lf 3691405347) (lf 3691405347)) (node (lf 15101206729) (lf 8486529214475047567450) (lf 15101206729) (lf 15101206729)) (node (lf 16712106168) (lf 91269531746326) (lf 16712106168) (lf 16712106168))) (node (node (lf 1261025489527685128) (lf 1026937269984591879) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819341491) (lf 9371900851529957670964) (lf 12819341491) (lf 12819341491)) (node (lf 122610245001371) (lf 16442884116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 8191210143922015158310) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 126453166194790) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 828744803935240200) (lf 15369789603) (lf 15369789603)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 8412490000317058220056) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 8043735284817523802176) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 720650714149552136) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 900814488306286599) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 7822230229749414133804) (lf 3288719403) (lf 3288719403)) (node (lf 13624713357) (lf 8412679184486756958292) (lf 13624713357) (lf 13624713357)) (node (lf 2007267) (lf 93467883945996) (lf 2007267) (lf 2007267))) (node (node (lf 3556941829) (lf 1116992772206690358) (lf 3556941829) (lf 3556941829)) (node (lf 9002839869819446395028) (lf 8486529189186280128556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 1071939182069088278) (lf 3195139) (lf 3195139))) (node (node (lf 119857170497674) (lf 1035945568885194763) (lf 119857170497674) (lf 119857170497674)) (node (lf 35738356211743) (lf 1035926877456089140) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701855) (lf 1103512761730449446) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473717) (lf 891817192172601406) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 7379562404179991855128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 9371927879724791709760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 7453250292487068925960) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 8486322023603420708908) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 9371972926716181774420) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 6125012668180596998164) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087250813060) (lf 1035933476740448320) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642841255) (lf 8412535051706494795828) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 1103492968507588616) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 91270202834976) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1144034160575987723) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833775) (lf 8486403093894271664182) (lf 140200551833775) (lf 140200551833775)) (node (lf 1008928926708973774) (lf 16443277380) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3506497) (lf 12751536190) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 810731504870522904) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 7896161310237346398232) (lf 12416589989) (lf 12416589989)) (node (lf 57729259987013) (lf 8486457146985404858440) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164155175485482) (lf 108860778528776) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5436219409) (lf 1026919677798285319) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 8265042159511796252716) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 8486529212276024311894) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 104463537258516) (lf 16577781975) (lf 16577781975))) (node (node (lf 819738705199775878) (lf 1026930675532202056) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622839) (lf 8265042163909842763828) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1103496267310956556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522841) (lf 10738270240) (lf 3522841) (lf 3522841))) (node (node (lf 123708011454609) (lf 1035953267681312868) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 963870382929657910) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709958095056) (lf 6493884492663606050824) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375445) (lf 999907975907491910) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133852274697) (lf 1026904284635267083) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131685) (lf 9371927857734559154200) (lf 26941055131685) (lf 26941055131685)) (node (lf 936859236700815496) (lf 8412724213885960978504) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773452495) (lf 7305577262904345001996) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5570224147) (lf 900819990092513334) (lf 5570224147) (lf 5570224147)) (node (lf 12148170899) (lf 8412679162496524402732) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1035947768177016922) (lf 1728595) (lf 1728595)) (node (lf 16376365244) (lf 909828289865531414) (lf 16376365244) (lf 16376365244))) (node (node (lf 101715094462613) (lf 1035944469373550603) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819259563) (lf 963869283418030132) (lf 12819259563) (lf 12819259563)) (node (lf 999920078253801626) (lf 1103469879971020826) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227943) (lf 122056931524646) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 1144040758250029158) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 9150611981338590085174) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 82472499068936) (lf 1876069) (lf 1876069)) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 9371720692151699734552) (lf 12148056197) (lf 12148056197)) (node (lf 14295801989) (lf 9150539929242110165056) (lf 14295801989) (lf 14295801989)) (node (lf 65427854647335) (lf 8191093033839028895752) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3020038157) (lf 954857688331354156) (lf 3020038157) (lf 3020038157)) (node (lf 3154468903) (lf 8412526040109193527340) (lf 3154468903) (lf 3154468903)) (node (lf 14832771213) (lf 8265123246295321624660) (lf 14832771213) (lf 14832771213)) (node (lf 2023635) (lf 12349177868) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 954868683179196480) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 1035922479409578028) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531270608053633044) (lf 9372063007504822370404) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 87971265249306) (lf 3318163) (lf 3318163))) (node (node (lf 2214764557) (lf 1144031962157006934) (lf 2214764557) (lf 2214764557)) (node (lf 11732417495893667069982) (lf 7379562420672666271798) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825364418639) (lf 16443113520) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 107764488405060) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 8265006119719660945432) (lf 15503515811) (lf 15503515811)) (node (lf 127007486189767) (lf 9371954901322555981888) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 855785093397463048) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695919) (lf 819754091852234763) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 7822284272944942678060) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448523) (lf 1144030862041235540) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 84672327663636) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650343447) (lf 1116998268757737483) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9371765743541136310324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 1103512759717183496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244303) (lf 12349341728) (lf 3244303) (lf 3244303))) (node (node (lf 4362346527) (lf 1026943867054456843) (lf 4362346527) (lf 4362346527)) (node (lf 175926223028272) (lf 7896161326730020814902) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144036915530088654) (lf 1103503967784779846) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227973) (lf 114362363281476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 864774700399067160) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 8486457120597125791768) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 8043744296414825070664) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 8191264170624869285896) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1035926879402246196) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 9150485875051465343020) (lf 12953460881) (lf 12953460881)) (node (lf 1712335) (lf 1035945569153761366) (lf 1712335) (lf 1712335)) (node (lf 2039929) (lf 114359142055956) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 109960223342664) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416622745) (lf 9150485879449511854132) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275482) (lf 1103472078591655956) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 108862657576996) (lf 3277083) (lf 3277083))) (node (node (lf 123158188531856) (lf 125351439925259) (lf 123158188531856) (lf 123158188531856)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 123709823778976) (lf 8190984947447971807240) (lf 123709823778976) (lf 123709823778976)) (node (lf 3539285) (lf 122059750096976) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205143287027277830) (lf 83569997447179) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288703013) (lf 9371954879332323426328) (lf 3288703013) (lf 3288703013)) (node (lf 114362699776136) (lf 9371954905720602493000) (lf 114362699776136) (lf 114362699776136)) (node (lf 1949872) (lf 6272586616372495335436) (lf 1949872) (lf 1949872))) (node (node (lf 14161191059) (lf 963870384875814966) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 9371909854331165917228) (lf 1466531) (lf 1466531)) (node (lf 5839151171) (lf 9372063002007264231514) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640382) (lf 8191210135125922136086) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 101715631349909) (lf 1117009264881107028) (lf 101715631349909) (lf 101715631349909)) (node (lf 104466222563482) (lf 8486484157588052852788) (lf 104466222563482) (lf 104466222563482)) (node (lf 14832853205) (lf 1103475378200330276) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 12349423658) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 136348770959466) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1116992771199942710) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 7010456377123196321800) (lf 57731139018789) (lf 57731139018789)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 6641602569237720039448) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571876035) (lf 8265042170506912530496) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788370084) (lf 8191047997842755108872) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7379382255801213173892) (lf 810742499986800684) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 1035911484293300248) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 1035937872572366920) (lf 13893198019) (lf 13893198019)) (node (lf 974931) (lf 7010483400919983849484) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1026920779927552054) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 9150566939844758159404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916739) (lf 1035951066711900256) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 8191246163922941165590) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 828750302635278484) (lf 981902375571374166) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548469) (lf 8486511179185817124916) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 134701181108260) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 891813893100847152) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 810731502924365848) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 9150548936441364922432) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526567) (lf 7453232278088559411208) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774698310208405636) (lf 1035922481624170540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 7084369473998944649260) (lf 11879702699) (lf 11879702699)) (node (lf 120959836651660) (lf 8412724220483030745172) (lf 120959836651660) (lf 120959836651660)) (node (lf 1108019663920054450) (lf 108861046964236) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117110136316053) (lf 1008911878707740736) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503578646) (lf 9372062976718496792620) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098995421161226388) (lf 1103463281693196296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 882790196339834906) (lf 3383707) (lf 3383707))) (node (node (lf 156132798791692) (lf 1035947767908483083) (lf 156132798791692) (lf 156132798791692)) (node (lf 17114341567) (lf 8412580088802280210486) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862875) (lf 2007224) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244351) (lf 13960151120) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 117656804573195) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 7822320290746845429784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 1035933474525855808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361843598295112) (lf 7453340364479616499720) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 3288473613) (lf 900818886352863243) (lf 3288473613) (lf 3288473613)) (node (lf 1369129474381430800) (lf 8486367059599694495788) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14966972619) (lf 9150566962934502342742) (lf 14966972619) (lf 14966972619)) (node (lf 17114800375) (lf 7305631310497920057364) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517438318590189256710) (lf 954873081225707592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719541) (lf 8412580087702768582708) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 1103472078054785036) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 7674737335355692335136) (lf 3227927) (lf 3227927))) (node (node (lf 6510092321) (lf 1117015861950873696) (lf 6510092321) (lf 6510092321)) (node (lf 106115691421873) (lf 954863183674900534) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457250336) (lf 134705073422430) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293511) (lf 999906876395864132) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 954846693215076376) (lf 581639) (lf 581639)) (node (lf 101166882259080) (lf 8265105198911463276568) (lf 101166882259080) (lf 101166882259080)) (node (lf 12101532530700077023300) (lf 9371909869724328706120) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438291503) (lf 9127657480) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14027071633) (lf 1116991671687872523) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 8412670155297269645356) (lf 3691421747) (lf 3691421747)) (node (lf 1712329) (lf 8486511200076538052698) (lf 1712329) (lf 1712329)) (node (lf 16712122612) (lf 828753600967917590) (lf 16712122612) (lf 16712122612))) (node (node (lf 18143619751945) (lf 1144024265575612488) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184537) (lf 8486457135990288580660) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733373595) (lf 1103489670777962516) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 12349390886) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 1144039658134208519) (lf 2886000675) (lf 2886000675)) (node (lf 6644392003) (lf 8412724203990356328502) (lf 6644392003) (lf 6644392003)) (node (lf 6913024067) (lf 81372987424776) (lf 6913024067) (lf 6913024067)) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 7822194189957278826520) (lf 12148056227) (lf 12148056227)) (node (lf 14295834821) (lf 9150485886046581620800) (lf 14295834821) (lf 14295834821)) (node (lf 57731273482279) (lf 7305631303900850290696) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 352267) (lf 819749699509993516) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 6715425585324827770924) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027415749) (lf 9372062992111659581512) (lf 14027415749) (lf 14027415749)) (node (lf 679987) (lf 7305658327697637818380) (lf 679987) (lf 679987))) (node (node (lf 3556974613) (lf 100064618692662) (lf 3556974613) (lf 3556974613)) (node (lf 101716973625493) (lf 1008900881645305900) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1144037459111002208) (lf 14430134419) (lf 14430134419)) (node (lf 140203706269886) (lf 122055857782806) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1269787) (lf 1026938369496236043) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1026919678201331764) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 1103496269055787046) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 107763951239216) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 8412535036313332006936) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 8486484164185122619456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 6494019600652427411464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 1116987273641295879) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 8043600165833586163756) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 8486529211176512684116) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 5903633724897170210836) (lf 2007221) (lf 2007221))) (node (node (lf 954862087250813074) (lf 1026926277485690944) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015777091735) (lf 7896026217641687826484) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470535) (lf 134702523547656) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293449) (lf 10335617050) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 1117012562409111563) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 7822320307239519846454) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612375) (lf 16443228222) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375425) (lf 108864402407486) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 9060565003) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 900803495471939608) (lf 12416589991) (lf 12416589991)) (node (lf 8486466157489704943750) (lf 8043735289215570313288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076801099) (lf 107761266884616) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5435957257) (lf 963869282075574283) (lf 5435957257) (lf 5435957257)) (node (lf 1450159) (lf 7822320301741961707564) (lf 1450159) (lf 1450159)) (node (lf 16040845519) (lf 1008923971389489238) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 8191120062033862934548) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 1026930672914726919) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 9371810779537410097204) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951382) (lf 1103486371706159116) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3408153) (lf 909815092638990368) (lf 3408153) (lf 3408153))) (node (node (lf 106113677861009) (lf 1144037459110920203) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 8265105215404137693238) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 6051162634893771505672) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244363) (lf 122059079008326) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 1008889885857349643) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 9371909843336049639448) (lf 11745452195) (lf 11745452195)) (node (lf 114912455614601) (lf 981894677043822664) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 864791193073483830) (lf 5570207763) (lf 5570207763)) (node (lf 12282405043) (lf 9371900847131911159852) (lf 12282405043) (lf 12282405043)) (node (lf 123709085524113) (lf 1026940568922259546) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007261) (lf 96767089967126) (lf 2007261) (lf 2007261))) (node (node (lf 1261025489527668744) (lf 1026937272333533268) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819341483) (lf 8043744285419708792884) (lf 12819341483) (lf 12819341483)) (node (lf 120410684874907) (lf 1103503964429336596) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 107763280150566) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 9371954895824997842998) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7231799291609604079624) (lf 15504007363) (lf 15504007363)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 8486276976612030644248) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 8412670166292385923136) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808365607) (lf 6272631650169745866760) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1400971) (lf 900814492534374444) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 7896017206044386557996) (lf 3288719399) (lf 3288719399)) (node (lf 14832722061) (lf 963886875604074580) (lf 14832722061) (lf 14832722061)) (node (lf 2007251) (lf 8191120057635816423436) (lf 2007251) (lf 2007251))) (node (node (lf 5704425477) (lf 1116992772475125814) (lf 5704425477) (lf 5704425477)) (node (lf 9002857884217955877012) (lf 1026915280154820652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681647172) (lf 9371981942711529554020) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227907) (lf 6272613645666841002010) (lf 3227907) (lf 3227907))) (node (node (lf 2214813717) (lf 117656804737110) (lf 2214813717) (lf 2214813717)) (node (lf 69823350956087) (lf 9371981916323250487348) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909938767) (lf 1103478677137915946) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506485) (lf 909831590682116158) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 7822284261949826400280) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118210990497987) (lf 8412724209487914467392) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108012517094375590) (lf 8191120055436793167880) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 1144008872681259052) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 819749697295401004) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1035944469642133588) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 6272586620770541846548) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 105562176831552) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 8486322028001467220020) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426780905495) (lf 1103496267042521096) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 96767761055776) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 1144034161448697946) (lf 6375596055) (lf 6375596055)) (node (lf 1144019871287656622) (lf 900819988146356278) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1144037465621479638) (lf 134703328591940) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522881) (lf 108864805060676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 810731505138958360) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 8043735262827291246616) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 954873079279550536) (lf 40136939708425) (lf 40136939708425)) (node (lf 876645) (lf 8781541966586139164680) (lf 876645) (lf 876645))) (node (node (lf 9731940489) (lf 1026919680147488820) (lf 9731940489) (lf 9731940489)) (node (lf 1450157) (lf 8412616112101741101100) (lf 1450157) (lf 1450157)) (node (lf 1513254010252492816) (lf 1026938369899003990) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781943) (lf 107762072190996) (lf 16577781943) (lf 16577781943))) (node (node (lf 963853893275631750) (lf 1035937874518523976) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614297241) (lf 8412616116499787612212) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 16442818572) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 999887085186564128) (lf 3162395) (lf 3162395))) (node (node (lf 105563922038928) (lf 1035953265466703883) (lf 105563922038928) (lf 105563922038928)) (node (lf 869299194036617376) (lf 9150548930943806783542) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958095008) (lf 7010393326728413020168) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391829) (lf 1071965570348154950) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9739988966106397196292) (lf 1035911486239457304) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 8412724187497681911832) (lf 26941055131661) (lf 26941055131661)) (node (lf 936859236700815496) (lf 8486511190180933402696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144045712428351662) (lf 81373255860236) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 954863182198259719) (lf 10134659219) (lf 10134659219)) (node (lf 1499315) (lf 8486466138791496826924) (lf 1499315) (lf 1499315)) (node (lf 5839167571) (lf 9371981937213971415130) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 12349259798) (lf 2089087) (lf 2089087))) (node (node (lf 88520954929289) (lf 116557293109332) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819194011) (lf 9371909858729212428340) (lf 12819194011) (lf 12819194011)) (node (lf 990912328639266970) (lf 16442982432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260711) (lf 11140923430) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 1144040757645852683) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 9371972910223507357750) (lf 14161633475) (lf 14161633475)) (node (lf 6778806309) (lf 5903651732698609958920) (lf 6778806309) (lf 6778806309)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 7379508360984463310872) (lf 15369412773) (lf 15369412773)) (node (lf 15369543813) (lf 9371900858127027437632) (lf 15369543813) (lf 15369543813)) (node (lf 108203214782563847118798918) (lf 6272640657369000624136) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887652990688889487364) (lf 1026915279751708679) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 8486313016404165951532) (lf 4228243499) (lf 4228243499)) (node (lf 14832672909) (lf 8412697198885266473044) (lf 14832672909) (lf 14832672909)) (node (lf 2023603) (lf 101164465848332) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235091) (lf 954868679756480523) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 9150620983040286703660) (lf 30239992635415) (lf 30239992635415)) (node (lf 186922681532436) (lf 1117019159479009382) (lf 186922681532436) (lf 186922681532436)) (node (lf 3449251) (lf 720660609754202138) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888104259596) (lf 1008926169741606923) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 11732696719620923834398) (lf 7822284278442500816950) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825364418591) (lf 134703329247300) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424567) (lf 13289062470) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 8412580072309605793816) (lf 12282355879) (lf 12282355879)) (node (lf 127008023060679) (lf 8486529200181396406336) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 909828288926007304) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 927837190414745734) (lf 864790093561856052) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 35737416605713) (lf 7896071249239915102252) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448519) (lf 9372062998708729348180) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 6125039689778361270292) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830836387863) (lf 1116998270033264704) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 7379562419573154644020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 1103463281961631756) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260687) (lf 999900283084193824) (lf 3260687) (lf 3260687))) (node (node (lf 6509830175) (lf 1035951068658057312) (lf 6509830175) (lf 6509830175)) (node (lf 175926223028256) (lf 8043735279319965663286) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 134703462809670) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 8191291225207982391364) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 864774695634010123) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 954846691000483864) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874309) (lf 8265105225299742343240) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324327) (lf 909801898499457032) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805715081) (lf 1035926877187244043) (lf 10805715081) (lf 10805715081)) (node (lf 1581233) (lf 9371846803936382615596) (lf 1581233) (lf 1581233)) (node (lf 123709085573321) (lf 9371981935014948159574) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161192) (lf 122055723565076) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1253401) (lf 109958276907019) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 9371846808334429126708) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224209946) (lf 1103473178103300116) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 11006705700) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453030032) (lf 125353654567012) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5033730115) (lf 8486484158687564480566) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 5903624711100845686792) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 13959495760) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10268778629) (lf 1116976279532273688) (lf 10268778629) (lf 10268778629)) (node (lf 3288702989) (lf 8486529178191163850776) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 8486529204579442917448) (lf 1663051) (lf 1663051)) (node (lf 15973613744) (lf 7010456379322219577356) (lf 15973613744) (lf 15973613744))) (node (node (lf 10403111059) (lf 981884783385329718) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 8265123224305089069100) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 8486529217773582450784) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563509310) (lf 855766399552307222) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101715094446217) (lf 1117009263874179083) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466222497946) (lf 981883681927544884) (lf 104466222497946) (lf 104466222497946)) (node (lf 1810651) (lf 1103478676735262756) (lf 1810651) (lf 1810651)) (node (lf 3244331) (lf 107763548586026) (lf 3244331) (lf 3244331))) (node (node (lf 55528894275619) (lf 139647037456490) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 1144014369366818870) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 7231817306008113594376) (lf 6778560549) (lf 6778560549)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (node (lf 10773348927599370608674) (lf 6715389545532692463640) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14295802051) (lf 8412616123096857378880) (lf 14295802051) (lf 14295802051)) (node (lf 1099004218327990436) (lf 693629116385280008) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1138699) (lf 810742494416699403) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 9371981900930087698456) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698537163) (lf 9371981927318366765128) (lf 14698537163) (lf 14698537163)) (node (lf 974899) (lf 7305631306099873546252) (lf 974899) (lf 974899))) (node (node (lf 3556941843) (lf 1035927978913873974) (lf 3556941843) (lf 3556941843)) (node (lf 169328347742228) (lf 9371927868729675431980) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916691) (lf 9150621011627589025888) (lf 14295916691) (lf 14295916691)) (node (lf 140204243271902) (lf 891795196571336726) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 828746454143238280) (lf 981902375839809622) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548461) (lf 1008905279691817012) (lf 1548461) (lf 1548461)) (node (lf 53332690034775) (lf 1103512761596231716) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 12349472816) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 9150395792063801491480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 9371909865326282195008) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 91268592222216) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139271) (lf 94565113888775) (lf 139271) (lf 139271)) (node (lf 11879702695) (lf 7379517379178834346028) (lf 11879702695) (lf 11879702695)) (node (lf 120960239304844) (lf 8486511196778003169364) (lf 120960239304844) (lf 120960239304844)) (node (lf 2040053) (lf 891789699013197836) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283269) (lf 1008911876090232843) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 7084369478396991160372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002017000365523092) (lf 1103472077786349576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 108861986488346) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1035947770391609434) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 8486367065097252634678) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162959) (lf 16443179112) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277119) (lf 14899675230) (lf 3277119) (lf 3277119)))) (node (node (node (lf 78582687194285503361908741) (lf 123154362793995) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11879637157) (lf 7896107267041817853976) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 9371981922920320254016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960547) (lf 104462731952136) (lf 7449960547) (lf 7449960547))) (node (node (lf 5435957261) (lf 954862086109429812) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381414416) (lf 864785693569187884) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040714443) (lf 9371927891819419615318) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 87970862596116) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279848181766) (lf 963880280480464968) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639157) (lf 8486367063997741006900) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 1103473177566429196) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277079) (lf 108862389141536) (lf 3277079) (lf 3277079))) (node (node (lf 35736342700049) (lf 1117015860944044043) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389105) (lf 9150539923744552026166) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457250336) (lf 134706147213416) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457353) (lf 111063962566726) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122439) (lf 963853892201398296) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 8412679151501408124952) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101532526851584983048) (lf 8265123239698251857992) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13503516619794991923246) (lf 130851011411976) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14027202705) (lf 1116991672963498036) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 8486457131592242069548) (lf 3557187619) (lf 3557187619)) (node (lf 1843409) (lf 9150593986731289870426) (lf 1843409) (lf 1843409)) (node (lf 136905708437688) (lf 7010510428015306260502) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1261025489527685140) (lf 963886877550231636) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711622809) (lf 954862084163272756) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 1103490770289606676) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 999900283486847014) (lf 3522845) (lf 3522845))) (node (node (lf 3422871587) (lf 1144039658134208523) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 6124994647185017716744) (lf 15504023779) (lf 15504023779)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 7895981166252251250712) (lf 15369281699) (lf 15369281699)) (node (lf 15369576645) (lf 9371846814931498893376) (lf 15369576645) (lf 15369576645)) (node (lf 61029942616135) (lf 7674566185375712411656) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 864785690750451723) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 7084360466799689891884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832771275) (lf 8043744303011894837332) (lf 14832771275) (lf 14832771275)) (node (lf 1666396739890462770) (lf 91268860657676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5704458261) (lf 100062672109579) (lf 5704458261) (lf 5704458261)) (node (lf 9002857885867424759972) (lf 9150593961442522431532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569923) (lf 9372063005305799114848) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 10067181590) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033136959498) (lf 1035945568885194759) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 9150611980239078457396) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 16443031590) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391797) (lf 108863462883376) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8486322012608304431128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 981890278997311552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 7010528434717234380808) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 1116987274648551468) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8264961094718503436332) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 1026937270387376212) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 828744804740546580) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 1035933476472012864) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505339063) (lf 8043600170231632674868) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641470487) (lf 1103489669972656136) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326217) (lf 738678306798600224) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1117012563684425818) (lf 4228112411) (lf 4228112411)) (node (lf 17114325175) (lf 8043681236124437119030) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612367) (lf 134702925938750) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408193) (lf 111063425695806) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 136348502523915) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 9150485864056349065240) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 8191237149027105013768) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 981883683873701940) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 7896107278036934131756) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 17114783959) (lf 96766955749396) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782161559) (lf 1026930675263766600) (lf 118209782161559) (lf 118209782161559)) (node (lf 136902151184567) (lf 7896107282434980642868) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108003719927611542) (lf 1103489670241091596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3424537) (lf 936836690403262496) (lf 3424537) (lf 3424537))) (node (node (lf 123705863905425) (lf 1144037459983581280) (lf 123705863905425) (lf 123705863905425)) (node (lf 869299194305118384) (lf 8412679167994082541622) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025113761) (lf 6124949611188743929864) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178833) (lf 13288407110) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 1026904284635267079) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 8265123213309972791320) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912455598217) (lf 9150566955237920948296) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718415) (lf 6272559594774731063308) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 864791188308672523) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 8043744281021662281772) (lf 1482931) (lf 1482931)) (node (lf 14027399313) (lf 9150612001129799385178) (lf 14027399313) (lf 14027399313)) (node (lf 2007229) (lf 882806692101259286) (lf 2007229) (lf 2007229))) (node (node (lf 88520954929301) (lf 1026937269984591883) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819341467) (lf 8265105214304626065460) (lf 12819341467) (lf 12819341467)) (node (lf 999920078253867210) (lf 134700107366420) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162407) (lf 108862791794726) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 1117019159478976523) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 774702705905336344) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 8486457142587358347328) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 6493992579054663139336) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1663115) (lf 900814488306286603) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 8043591158634331406380) (lf 4228259887) (lf 4228259887)) (node (lf 14832771269) (lf 9150548947436481200212) (lf 14832771269) (lf 14832771269)) (node (lf 2007219) (lf 96766418878476) (lf 2007219) (lf 2007219))) (node (node (lf 5704687637) (lf 1144014369970962486) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424645268) (lf 9150611975841031946284) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 186922681647124) (lf 1117018059967381604) (lf 186922681647124) (lf 186922681647124)) (node (lf 3252619) (lf 7010483408616565243930) (lf 3252619) (lf 3252619))) (node (node (lf 2214813709) (lf 1117010364392734806) (lf 2214813709) (lf 2214813709)) (node (lf 69823350956079) (lf 1116991671688314932) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451415) (lf 16443064362) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 12752191550) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 7896071238244798824472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520195) (lf 8486511185782886891584) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 7305703361494888349704) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433735) (lf 819754091852234759) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 9150404810258172526636) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 9371981933915436531796) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7010456383720266088468) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673875) (lf 105560230330379) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 819754095341912116) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672326) (lf 16442785800) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162383) (lf 882806692772347936) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 1026943867054456839) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 9150485880549023481910) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479630) (lf 1103496271203270726) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3547567) (lf 7674755369545411149892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 819738704125280280) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 8265096191712208519192) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 9150539933640156676168) (lf 57729796874311) (lf 57729796874311)) (node (lf 876589) (lf 7674755336560062316552) (lf 876589) (lf 876589))) (node (node (lf 10805715085) (lf 1026919677798285323) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 8486403088396713525292) (lf 12953460909) (lf 12953460909)) (node (lf 1513262256791076880) (lf 9150611998930776129622) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577650871) (lf 108861583835156) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 1035937872303685643) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 8486403092794760036404) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 1103503963892465676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 93469494558756) (lf 3195163) (lf 3195163))) (node (node (lf 123156108083344) (lf 1035953267949748324) (lf 123156108083344) (lf 123156108083344)) (node (lf 869298094524989600) (lf 9371909859828724056118) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1013431976714698912) (lf 7305541231908302716936) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424597) (lf 936859780147445834) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205138888510980100) (lf 1035911484024225803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 8486511163792654336024) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514207752328) (lf 1008916274808094792) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040730801) (lf 7305586270103599759372) (lf 16040730801) (lf 16040730801))) (node (node (lf 10403094675) (lf 954863185621057590) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 963864885371519020) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 1117012562409242714) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 999900282413105174) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462601) (lf 116555346771979) (lf 101715094462601) (lf 101715094462601)) (node (lf 12013887643) (lf 8265123228703135580212) (lf 12013887643) (lf 12013887643)) (node (lf 999919527894007962) (lf 134700912672800) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309863) (lf 96768432144426) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 136348502524010) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1035927976967716918) (lf 15235375299) (lf 15235375299)) (node (lf 7047258181) (lf 6125012661583527231496) (lf 7047258181) (lf 7047258181)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 8043591147639215128600) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 8043744292016778559552) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798886) (lf 6494001586253917896712) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731940485) (lf 1026915279751708683) (lf 9731940485) (lf 9731940485)) (node (lf 4228243495) (lf 810742498040643628) (lf 4228243495) (lf 4228243495)) (node (lf 120960239354052) (lf 981901274113589332) (lf 120960239354052) (lf 120960239354052)) (node (lf 1859795) (lf 104463000387596) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 963875882433953856) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 9371981911925203976236) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 9372063008604333998182) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457285) (lf 8191120065332397817882) (lf 3457285) (lf 3457285))) (node (node (lf 156132798840852) (lf 1008926172627337306) (lf 156132798840852) (lf 156132798840852)) (node (lf 11732696719070564040734) (lf 7896071254737473241142) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105784551419033653416149022) (lf 134703463465030) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473719) (lf 999907981276201030) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 8486367048604578218008) (lf 15503581351) (lf 15503581351)) (node (lf 118211393151171) (lf 1026926275271098432) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738633) (lf 12349145096) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 864790088797028363) (lf 1187857) (lf 1187857)) (node (lf 1369129474381430828) (lf 8043645201829859950636) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966989007) (lf 8265123247394833252438) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 6272613642368306118676) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 1144019867529101376) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7822284277342989189172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 1103464381473275916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293455) (lf 7305793446681575456800) (lf 3293455) (lf 3293455))) (node (node (lf 4362346521) (lf 1035951066443415563) (lf 4362346521) (lf 4362346521)) (node (lf 1441187619047604256) (lf 8265096208204882935862) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 1103512763877933126) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 122058944790596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 864774700667502616) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 9150539907251877609496) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120437257) (lf 8412679177889687191624) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833839) (lf 114358336749576) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 98965107064884) (lf 11879456905) (lf 11879456905)) (node (lf 1450129) (lf 7896161321232462676012) (lf 1450129) (lf 1450129)) (node (lf 14027448521) (lf 1117010363385987158) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161192) (lf 9932963860) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619768341) (lf 109960491778120) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614280857) (lf 7896161325630509187124) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558295504352788506) (lf 1103478675661520916) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 855785095410728998) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 1117018060974129252) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 981884781439172662) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 6124985639985762959368) (lf 6913040483) (lf 6913040483)) (node (lf 3408215) (lf 999913473465630800) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13490004101) (lf 1116976279800709144) (lf 13490004101) (lf 13490004101)) (node (lf 3020201997) (lf 1026904285038542872) (lf 3020201997) (lf 3020201997)) (node (lf 58829979639883) (lf 1026930673317609544) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973613744) (lf 7305604284502109274124) (lf 15973613744) (lf 15973613744))) (node (node (lf 12013723795) (lf 1008906378532012043) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8412697176895033917484) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1026943867457142880) (lf 6107586627) (lf 6107586627)) (node (lf 140204310388959) (lf 7305793441184017317910) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715631349897) (lf 1117009265149542484) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366039781530) (lf 9150566944242804670516) (lf 103366039781530) (lf 103366039781530)) (node (lf 15101305045) (lf 134702523777060) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 891806191687614506) (lf 3260715) (lf 3260715))) (node (node (lf 29140078338053) (lf 139646433312779) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940565910847266882) (lf 7822320312737077985344) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13134550210374361710628) (lf 7305604282303086018568) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539297))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 7084324427007554584600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543875) (lf 8486403099391829803072) (lf 15369543875) (lf 15369543875)) (node (lf 134155788124324) (lf 828750301493461000) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 106507) (lf 810742500255236140) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 1116976278525526040) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698504387) (lf 1117002666804592712) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 87970325725196) (lf 811091) (lf 811091))) (node (node (lf 5704425491) (lf 1035927976698888203) (lf 5704425491) (lf 5704425491)) (node (lf 99517816152213) (lf 8412724198492798189612) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698602707) (lf 9371981940512506298464) (lf 14698602707) (lf 14698602707)) (node (lf 140204243271870) (lf 8781541974282720559126) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 828750302635278472) (lf 1008923973335646294) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559221) (lf 9371954894725486215220) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701915) (lf 1103490771497566246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 999900284157935664) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 8265123235300205346880) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 8191102041038283653128) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 94565113888779) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 7822239236948668891180) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1008922871877861460) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 909804097522712588) (lf 2007269) (lf 2007269))) (node (node (lf 810731505810817156) (lf 1026926277217255488) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503480342) (lf 7379517383576880857140) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098999269653250196) (lf 1103473177297993736) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211529) (lf 936833391868379162) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 119853881704459) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117047) (lf 864791191127326774) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862871) (lf 134706147819630) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309887) (lf 1507432) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 125353386082315) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 8412616101106624823320) (lf 12416508069) (lf 12416508069)) (node (lf 8486466154191170060422) (lf 1116998268758081600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 8191210127429340741640) (lf 7449960523) (lf 7449960523))) (node (node (lf 2214731785) (lf 954862086377865268) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 9150449846254446313516) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 8412724221582542372950) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 720657311219318804) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279781031942) (lf 981894678989979720) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107974297) (lf 864790091615698996) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951430) (lf 1103475376589717516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293463) (lf 891800694129475616) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293657) (lf 1117015862219309152) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389089) (lf 9371900852629469298742) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556703776) (lf 5682227753418909384712) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490121) (lf 909835983359918150) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1237127) (lf 981868290710913048) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 8486466127796380549144) (lf 11745468587) (lf 11745468587)) (node (lf 12101532530700077023240) (lf 8412697192288196706376) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17114718439) (lf 999873891047030792) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 1144013270459334708) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 954857686116761644) (lf 3557187603) (lf 3557187603)) (node (lf 1712273) (lf 9371954915616207143002) (lf 1712273) (lf 1712273)) (node (lf 136905708437688) (lf 7305658333195195957270) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1261021641035644936) (lf 1008922873824018516) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9150449853405433594008) (lf 9150539922645040398388) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245066907) (lf 1103496267847827476) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178789) (lf 104464745218086) (lf 3178789) (lf 3178789))) (node (node (lf 6644097059) (lf 126450951569419) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 1008906379203444790) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 6272568599774962565128) (lf 15369789635) (lf 15369789635)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 8043555118842196099096) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495621) (lf 7896161332227578953792) (lf 13490495621) (lf 13490495621)) (node (lf 61029942616103) (lf 87970057289736) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 864785695783780396) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 7379508371979579588652) (lf 1433647) (lf 1433647)) (node (lf 14027415693) (lf 8265105231896812109908) (lf 14027415693) (lf 14027415693)) (node (lf 2023669) (lf 7305676342096147333132) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 100064887128118) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 9371954890327439704108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569875) (lf 1035953265735155812) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 999881587628425238) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 1035945571099918422) (lf 14698111123) (lf 14698111123)) (node (lf 35738356211759) (lf 9371972909123995729972) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701903) (lf 134701315325990) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424565) (lf 11812012080) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 819738702179123224) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 9150566950839874437184) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 7305676339897124077576) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 1116987273641295883) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 8412535047308448284716) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 9150611997831264501844) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 82473304375316) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087049461892) (lf 1035933474257109003) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 8264961099116549947444) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 1103490769484300296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 828753601639006240) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 1144034161180262490) (lf 6375596059) (lf 6375596059)) (node (lf 17114325167) (lf 8412616117599299239990) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579599) (lf 1103490773510832196) (lf 140202699579599) (lf 140202699579599)) (node (lf 3440961) (lf 122058542137406) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 774702701744422923) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 9371846792941266337816) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 58830516477995) (lf 7453376393276635529224) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5436088337) (lf 981883680853491723) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 8043681230626878980140) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 9371954913417183887446) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783927) (lf 12349243412) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 1026930672914726923) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 8043681235024925491252) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553853078) (lf 1103490769752735756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3490073) (lf 122056528871456) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454617) (lf 1035953265466703879) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194305118368) (lf 8486466144289054965814) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709890896033) (lf 6272523563778688778248) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342673) (lf 130855172161606) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40133852209157) (lf 1026904286984699928) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 8412697165899917639704) (lf 1417261) (lf 1417261)) (node (lf 114362699792580) (lf 9371927884122838220872) (lf 114362699792580) (lf 114362699792580)) (node (lf 17114718383) (lf 7010429357724455305228) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422740499) (lf 864791193341919286) (lf 3422740499) (lf 3422740499)) (node (lf 12148170915) (lf 8265105209906579554348) (lf 12148170915) (lf 12148170915)) (node (lf 15101206673) (lf 9371972930014716657754) (lf 15101206673) (lf 15101206673)) (node (lf 1810621) (lf 891813891356016662) (lf 1810621) (lf 1810621))) (node (node (lf 84122774184073) (lf 1035944471588290644) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684976283) (lf 8412679166894570913844) (lf 12684976283) (lf 12684976283)) (node (lf 999920078253867162) (lf 16442900502) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211559) (lf 8191246172719034187814) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 1026920777712959542) (lf 14161600707) (lf 14161600707)) (node (lf 1035953273856082082) (lf 7453160220494521352200) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 9150359763266782461976) (lf 15369347237) (lf 15369347237)) (node (lf 15369674949) (lf 954868681233039424) (lf 15369674949) (lf 15369674949)) (node (lf 61029808136231) (lf 7010501413119470108680) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 900814492802809900) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 8264952087519248678956) (lf 7449485359) (lf 7449485359)) (node (lf 14027366541) (lf 9371909876321398472788) (lf 14027366541) (lf 14027366541)) (node (lf 2023651) (lf 891813890684928012) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 900825487650652224) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 9371972904725949218860) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 1144039658134257764) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 7305631313796454940698) (lf 3260675) (lf 3260675))) (node (node (lf 1812111373) (lf 1117010364661170262) (lf 1812111373) (lf 1812111373)) (node (lf 69823350956063) (lf 1144013269855191092) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451407) (lf 134701583761450) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 13154844740) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 8043645190834743672856) (lf 12282290339) (lf 12282290339)) (node (lf 118211393167559) (lf 1008911876761583680) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 96766150443016) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 819754097288069172) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 7379562415175108132908) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 1117009263874359380) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 7305604288900155785236) (lf 8523800679) (lf 8523800679))) (node (node (lf 47830433718291) (lf 1116998269764829248) (lf 47830433718291) (lf 47830433718291)) (node (lf 7010591510958326464662) (lf 9150404814656219037748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 134699302060040) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211535) (lf 891813892027105312) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1026943869403299936) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 9371846809433940754486) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621446862) (lf 16443293766) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178821) (lf 909834883848290372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 819738704393715736) (lf 13221666949) (lf 13221666949)) (node (lf 12416589961) (lf 8412670144302153367576) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 9371900862525073948744) (lf 44535120453641) (lf 44535120453641)) (node (lf 827437) (lf 111059801817096) (lf 827437) (lf 827437))) (node (node (lf 11879456909) (lf 1026919680415924276) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 900814490588217388) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 9371972927815693402198) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9372063017957162926262) (lf 8191264177221939052564) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 963870386017198214) (lf 109958276907015) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288703129) (lf 900818888634728500) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154224275530) (lf 134699570495500) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 96768029491236) (lf 3244315) (lf 3244315))) (node (node (lf 123158188531864) (lf 125353386131556) (lf 123158188531864) (lf 123158188531864)) (node (lf 1597507) (lf 8265123229802647207990) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 76974940848136) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490133) (lf 13556842570) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205143286557491204) (lf 1035911486507892760) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 1008889886529028120) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362699792520) (lf 9150593976835685220424) (lf 114362699792520) (lf 114362699792520)) (node (lf 1949904) (lf 82472767504396) (lf 1949904) (lf 1949904))) (node (node (lf 12013707411) (lf 954863182198259723) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 9150548925446248644652) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1144034160576118874) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640414) (lf 7305766419586253045782) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88520954912905) (lf 116557561544788) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466222563498) (lf 8412697181293080428596) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101305051) (lf 1103473179177041956) (lf 15101305051) (lf 15101305051)) (node (lf 3326247) (lf 891813892698193962) (lf 3326247) (lf 3326247))) (node (node (lf 8338730055520019054755) (lf 136347495776267) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 9371981917422762115126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258149) (lf 6272586614173472079880) (lf 7047258149) (lf 7047258149)) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 8412526029114077249560) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 8412679173491640680512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214755541699262988326) (lf 828753600028393480) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11611021453) (lf 1026915282369413164) (lf 11611021453) (lf 11611021453)) (node (lf 7449468967) (lf 9150395803058917769260) (lf 7449468967) (lf 7449468967)) (node (lf 114362766885004) (lf 9150566961834990714964) (lf 114362766885004) (lf 114362766885004)) (node (lf 1859763) (lf 7305793435686459179020) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190661) (lf 981890280943468608) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437260579116744491030) (lf 1116987273641803820) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098999269653364932) (lf 1144050653250650218) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3514795) (lf 7674728324857902694426) (lf 3514795) (lf 3514795))) (node (node (lf 156132798840844) (lf 1026940568519524363) (lf 156132798840844) (lf 156132798840844)) (node (lf 12953575607) (lf 8043645207327418089526) (lf 12953575607) (lf 12953575607)) (node (lf 105785658228184424395685918) (lf 134703731900490) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522871) (lf 108864000032838) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 864774698452910104) (lf 15503646887) (lf 15503646887)) (node (lf 127008023044291) (lf 9150611986836148224064) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621353597059760200) (lf 999900281473581064) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1140957193) (lf 864790093830291508) (lf 1140957193) (lf 1140957193)) (node (lf 1369121227842879504) (lf 8265006130714777223212) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040730831) (lf 8412697199984778100822) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 828750302298767380) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 1144019866924613643) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7896071253637961613364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 1103466580496564236) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162391) (lf 107762877497376) (lf 3162391) (lf 3162391))) (node (node (lf 6509830169) (lf 123154362876000) (lf 6509830169) (lf 6509830169)) (node (lf 175926222913568) (lf 8412670160794827784246) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818512) (lf 134704133898320) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227975) (lf 13154189380) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 900803497418096664) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 9371900836136794882072) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 8486466154184659615816) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324271) (lf 8191291192222633558024) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14026940553) (lf 98965375500340) (lf 14026940553) (lf 14026940553)) (node (lf 12953460881) (lf 8043735273822407524396) (lf 12953460881) (lf 12953460881)) (node (lf 15101206735) (lf 1144031961552863318) (lf 15101206735) (lf 15101206735)) (node (lf 25233924214) (lf 828750302432985110) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 1117002667811340360) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 8043735278220454035508) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287405265141786) (lf 134702523645972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391773) (lf 891813892429758502) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 1117018059967332363) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 9150566945342316298294) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 828743704423596040) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 14899019870) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10268844169) (lf 1143997877296545816) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292621) (lf 9150611964845915668504) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 9150611991234194735176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1704112) (lf 84671790792716) (lf 1704112) (lf 1704112))) (node (node (lf 14161240211) (lf 1026920777309929479) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 8486484153190006341676) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430150867) (lf 9150612004428334268512) (lf 14430150867) (lf 14430150867)) (node (lf 140204310388927) (lf 107762206408726) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6789122479188201341064) (lf 1144030862645379156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465551409306) (lf 9371927873127721943092) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843421) (lf 1103490771363348516) (lf 1843421) (lf 1843421)) (node (lf 3309867) (lf 909820590197129258) (lf 3309867) (lf 3309867))) (node (node (lf 55528894341157) (lf 1144050653854679160) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 7896107289032050409536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 125909316706469) (lf 7674539163777948139528) (lf 125909316706469) (lf 125909316706469)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p31369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20bc3a9515981d205740a0515788aa43aa7fec04d1ff945561578672a2a70344870422f80c208ba39dc4bd0cf9029e39d80a6a2a3039425d80baa29f03948a6c4bd01751db63b6809aa12f13a433f47bb8f761c9239ac0a7212e1cd2860c2cb01751ca61a78338858b1ca440f878505891f2614c90c08f7b1ef441887c8a297024c15180baa293038405d514781c2451a16bc2d70175451e1e581d2a1b3029c86c81428913025424451458996450e25e8676a283133433f513f89ca19fa3bac31d0ee944f6019809aa2770cd4130513985ae19fa3dfc0c9096618443df513781ae19fa89ac0a70e6a20bc3928074a26701740b081428f7f116402e87bea2631cd405350c3a18608ba897c179025144ae89580a6a25b196433c48199066206434650df80ba437a03cc05d00f1437e01b8072a197058406382930ee90b0e1db82c28eeb017486f87ef0eea08b400680052195437e02e872b0e8e437a895c73b0f4b204c3d250cf8022029c86787108eff1fbc3bf5129855219ca3dcc81f0f711db63b680a68e6f1cdc0535127855219da892d11f077d448e87b8732a24303b40a050cd89ee16142ac426581160992141c08f01ae0a0c866511f904a1eba88ed11b144604345b2511b8216045452d511989ea42ca38fc71f0fad445e81d85c0a22b1abc36e511390721f9641987e4904b209c412473d8e7a029a888c7e10ff620f23e9c8330fa5443e0ae8300a21b0abc33c510b81aa074a884d09d05fd441e35c858b0df5441616d83d0a2070b6c1e651018cae30f285ec0d5217920d641b8835214143fe25f80baa1fb0adc13050fb89664382387c0d30e1d43e615b86788ee3207c3b850f7903e1ca2878c06121e143d602f80a721b2051a408c3e709491c563b8871510221992879d09d0db905de0248176a1e300d4039509fa13e1b72877c0cd21c11cc641887308ef320c43bc50e580c24392876c08f01b2028a3b6c735105e1cba38cc0c304ee0afa387c08f008e028a003c76d0eea1c3c38c87250f86001a39cc739014d1efe05387350e721c3c38a87250f7e001e0038074a1d7029c216873921d3207c3df50e78eea1fbc3e147878f0e0afa872c1e3045d438e1ee85310861438605387350e1e1e0415f50df80e6000c0a047838e6220c43c150dd812a12e405d50dba1b2029a86bd0d7014d1d0e40f8742a1b31d0c40f8738a1af1cec81181408f0f1c643c34007800e10b285ec08f21791cfe417873ea17f017c01b80c702c201cc05390bf0e491d664098758a1ab06ac0a050d385620cf2868c82f0ed91d5641887548f7720bc3dd50cf90621cda866c05101451dce07981508e8b1d144098772a197050403990c98e7e20bc39250c785b60f5280dc0952035431638c8774901720cc40550c38eea029c38c873ca183078c11650bf905e1cd285ec04f014542ee7fb86daa173086c8174ffb8d5e3fea85bc6670e0d1e7e354840b0b02147a390c7210f3d42d63619058a16714543eb86df0e3f1c7c41550afa15e16fa858c6af21421c8e3918834a15f1334856c2db0cfd42ae03f8186a15306fc2e050a7829a0cf2852c6b10c761b6a851c1030301428635786faa13f0c0484ec8230f1b20cc3c6509b90461b7a847c6ab211d1c6e412871b0f5e0ee2391c72310421b7a84cc2b70771425e38787cd09a542562798514a1271af42128534a123133433e508f85d60c3a846c6c9209d422e08183008dcf1b24352834d0dcd1b9635286e4a1131b5482750878d160c02842c6af0dbd420e35481030a4142062e084f30fee41fe3ea8514a0fb1fe438f87b1077541ee27a8558a0f31aec37d5077838e0eea83ac7ab0f2f20dc3cb50738d4a0bb41ae830ea0e316fc837c7d310661fd2836c1c30775419e1c190668f1f1e3c1dd871b0f5d41ae41a88370f1541a62668676a0cf0d64830506585c60c02831c08108ed418635482ed02460c3a82fc57b0de1417609e8322a0b71b1c82cc6a506c21b9a40dc81b0d19415e273867ca0ab1d843eac8270fa91f8e3f188370eb91d3e38f874ea0a71f44828c8370fc5413e35286e2a09b1c6c3cd83228fb720dc3ed504b86f20dec17c826ca093209c3c7504785be0b3405d5045805200ac2f7504383ea0abc13650418d8204f429b42ab855609b281fc6970d221b8a81ec5bf2077209441387f68c031a9c30050398d760e4c190503789e6144a81ac37906fa024c0f582ad04d940ce1d18378a063025426083ed091140be3558355070e0c32816ce5d08aa3942815c38506f940a61c486f0a04f02bc0ea417780ca036c0bb8082a04b1f04811c8130e8940861c182ed0619407e05980b7005d07b60f681ef0d45407603584c10885406e2618488a0330c2c093501780d61b8c36286c70895405633b867f0552404e26580baa02315fc250500f8d2e1a742a5500d8b0e170a805c57f0949402605581d88dd31a94374454f8d4a1b0c37345498a9e1a642a450078b9e1bc2802c5c90de1400e355821b0c0d40060ea85cb0de13ffe25d806b08d20f942224ffd80ca037c23680828fff20cc3ff44eb8afe1bc226dc4db09d602ea7fdc6dd1ff31be47fbc8211feb20dc41a4ff38d661b7a7f8c6990d260d4c37340ff81fe06427f7c6b50dbd3fb62818505005d3fae36f868505fd3fa60f882ab04853f9e2c28fe589ee155a7f1c42508c5) (ReplayFast.packedGroup 6 0x208c3f291b9137a46fc8dd51e58a0214928dcc08d23c6208c3f2808923ca484c4b8919f13461a9c2bd91b8a42b196437b521393ce27cc044808d23a2156c4d18579082e1492908c14d241f1b542a8520d8daa0cea905c2db0cf148262c585c0a40f425c27480e1202a1742902c4e90bb1480e1718393064548062be91ff89fe14828fec3870de147ee1c3830ea3f3105c30251f78daa053419d51f58b0615ba8f9c393125d47c61c68378a3df1b540a6854aa07740ec36f51ed882218028f5c5e9005d156e2c3855aa3a3022404684f10a0247428f4c08108f1479e27a907fa0fe1f9a8f2c1030112021c8f188230ebe06828f1c9e7210a27ca8f0c7f50fee1f4c41285150d061b7a8efc1c70b8d476e8ed8300a3bb17a42f3802ea3b71a1436f51d78a0215b2778c6a70de1279e77889bd13ce15fc8eb51d989ca19da16bc2c905ad475e32a86531142274c8eac6a723a70e1437851d18aba268a8e7c66f0175473635986df2397447c1dd51c989ca17428e3c115034147161b686f0a37f022404685770afa268c8cf89709de346fc49791a90ec61ec43ae905103863bc41c683ba9de346f47788089011a1c242c191c4a37f46f47788089011a0e8c3848583237e1d7482891c58ab6470e2bd89a2a3830b541e851bf8dde022404381a1033e06dc0df83cf10ea0d5c46d81150b0225c28d9d1b313a546f68d989d323771a9c8dcc6f1070a46de45091b58caa279a8d9c65313cd46c616a867ca35f07ac13651ad859e0f328d5d1a30ec146a60448087234d3bc636189ed0d9e241c04480871de224bc7f788230ebe469e0e1819e9de31b344c886c313da1b3c356868f0d3602241d18ef11346469686691a30fcd3bc64838991011a0e0481983770de2158c0c787730af205644b884f31de21b7c41187d30a2a043408a887506ae236a8d1c8250dbd468625e84ef0175467e27a855c801701843e190e9218a1ce4005822ea33b023c06a80baa3371bbc24e51998af615ca8cbc48907ce402a8acc0e322b146561ee8459232710b43ddc7bb00e94536071914ca3233e347c5c4531f15463e00e8190a31b159c07f41ed8d4607b401785e7044945ce0d8831d0281150e1f2854322e5462e30a8818a3130fc41f786a29f2715fc24e482f905e08ba778cef11f25461e2d491858cda1c12873c4f50aad08c68738230a3070bac18651818d9a169c38444d78e5a1f3c26b517f80aa03cc185817182e2049a38ac71521c945f62558734a2f7019c05d5179817e00cc039514f854e453a8bbc4ff0f3d45d60798158806300c403b5013856a404a873d0e7085d45ce2638442a2e31604290516f8976110a8b6c2ff0f1a1eb41dc516b8e8a08d28b4c1430023408c0085167805208928b2c3e50895458e2c086f0a2c307b4112515f8d561a941b3515d8e2e1e2a26ac7fb09a945662e681d8a2a3138c33f513d8e060ad41d940fd805203f41878224a2670ad405d51318fc21a323c3c3e5083d1cae3c3872aa1c7038c0ea50cb8f660eea861c57f03b10fa61f583e90d4542fe36685a70e09405e3cb878a906f1fe42df433f867e054a3bdc77b0ee21f22419c34903b50cfe36a8338866f0cdc34d833e906308cc417d0e70859165e0da85968edb021c3b6482780c2430a3dfc2930f7d001e0318006903f069485f42c3852a0b0a40ec4af21c5206e3529016902f06948ac481580d64542409c1a52265203e0d290ca9013021c89e407580ba01d2039c05d00e501de02e8076845b0184116409b810e026a0c6c089031910b6031842c89030234240442b80c610aa218c063086110be031842e84630184118423580c208d2119c0610465051e02f81468287017c0a1414580be05120a0c05f028111fe046847e8dc71a943714805904e206a401c82710051f7e41387de8f37209c3cd474d904e1d323afc8330ebd1c4e40f87128ed7207c3b547fb905e44c2386c82f0e191ed6417880e8f671ed43d947958f6a1e523b2c7b50ec91d463da87508ff31fec3fc47e98ff61fa23f0c7fb0fc11f5e3fd87d68f8f1fec3e347638ff61d8a022c81500891fc640a88048f8b20543e24717906e1c5a3d4c7a910111fb63d487f08f9f1ea43e7476990261fb2388c8310e211c7641887688d1b20743464717902e1a32022c71d0089004638b80108e271c4c00847118e220042386c70d00211f2603087c8a1ab03b402f90d4a2570c2c02a8179024d41ce1c19072a0c30e0c83050438126410a155c0930555180e353860286231aac18843138d560c4a121c069048509b6049826c8a431aa4290444580d611120abc06702ad056603381588107019404140a3811e028a0aac06702a9054e03381528c0f1a9c30346058d4e1812293c6a90a4d148e35485228a3f1aa428f45258d521492187c6ab061d0c563558314861b1aac18640ff812203fa0c8c0910321111e0358446889301ac224444380d6110a810c6c5209d407635590209fd30fb480e477380d23fa20b6c06702da1dca890c0f302a3019c0a850f1819243c23e6c38b05091b8e36386e285830a5406682c0835b06b4030831d22410b061db82c089ab1f3426a4597a25643d40a385970e8e1e9c1ce512b8b2a164c895839c889701ac22547a38e861e8a3f7c5b50b6e141c2b947a78fde1e9a7b0c6ef07993bc67b0831d1de1456e271849c8ea7)) (q (ReplayFast.packedGroup 6 0x3ad47d252dd8a0e153275ac0b70dca3ad496dc6c30b6d37a60ae8de89d5b4b6c0b081631d594b6e75f815f1dbd4b6605581d4a5af01ac7ce52d58df64b4e41b883ca5a30e4c83c92cf87724b363d9883ea5971e3418052c983f20adc12e52c79292217c0e38916a58b01ac03486670c694b0e1c186f0a52b0e041e85293a5264a52960c7f90b894afe0348067075a4af61798340a0e341c428952bb80d2019c175833ca5730d942a752b78bca18ca898c6bd2262424a95ac06900ce0e9c19b52b3821e4252005c293001508be1498826800f001c11752b18d3a1a840fb52af85e64ab61c28378a557077c14f822e808f011c0698082a553006c0108027005a3fb429152a78f721f2a952d01f08894a8e2648444a5431b3c383529f835603b40a3529d81aa028a938c50924930fd43514235853208d2152c2a504fe07c413647158c2e193438a47d5883a01543024621a3961b82199c3bb0a2a1f543d7416d8b4e42fc8c09201249249c42e8816d066613fc35485470a3e3ffc31086a2a5370e041bc49f3870227ca94cd2990216045452b5299943e04345b0529780ce01940e78180a52b218408a8850a527043408588c48fc71f8c0cf529187021bc2947c6670d961c12946c6b10db54a2e27f925d8daa1a8a341c6830d0a4972944c6cf074e1c22943c5e50c014a1636a8546a5070bc408e8312882b161c2ab440388061054017528187260eea93fc0330ed949f6047809304420a2a93dc213062949e63ed8536a4ef043484a52758caa22c2939d273116142de36590b6a4e719544fc49cd939a26742c589b2939b16142ca89cc9d0315fc740527189fe169c366854aa4df073c1ea526d8d1a1f5c289526b8436180a73cc5771cf149a60879267860249963ca882d0dbd498e8f085c0a4c3085c143525f85c6042c180525585c6042c75ec3010f2a20b47f748db8d52236a740c095011e13942504e79812a02442d185709cdb024c73c8e6d032a065c75e4e6d9cf2023c0498e6d03263a02463c4f50a29218e04a80910af24952429c8c710a6045443148c7821a042c463505d8d82417292ec51524b70c0492cc7950fb1495e0478093051149562808572a4a7023c049828aa4a304cc1914e7b871639ea789c3651d693a0e1c48e829d670d8c75a4e79811e024c0488e791e260664759524f85a60a228cac4ad232941362f286a29d07023c0498e82910f221c32a88de9d8327a432a88a29d070b3c1444e7b84260a2a737ce7b1cde3b040cb8e829e2b413441d4e7b9cf63c52925d24b0645493635a83230dbe492e390882ca3fb1aac8fe52498b4e174a923c5870ab14916402883a93230e244c84eb58d8e1b9273dceb5033239ea737c193032a39ba921c1971d0d49060e18f3884fb1e3413e8304a47f07cc0fa86a2a47b1a8c0fa837ca4773f9c2c292398fca1fd42e0523781160a4439e523580c2077c386523381da4362918c57b026148be04684af0ff548b614e81b50e7148ae08f8314a4531adc37c5227899211227f5c7ad0f5e1e344128feaa44b012c0414835906a2082911c63b1fc23dcc30b8fcca44314242a083f10d453b9e0338ee6a43f481c05d809106f9444e8e58fee9e0f444c2ac4ee780d61522193cf051e0e183c773431f863e1a14193521d88ba3bfa90dc0550259486605681d2a40f024c15680baa3f71c4439350d980be43628f9c059005d07860f0827504c947462f586d30d4546fe25a860d0859436e2638448920f13044834145834a436c0a251b98b7e1fd43fb87d3104a146c28a84510d061b6a8d9d0490f5d27ce1cf82f306ed27b67fa86f6934713cc4d149e78b16441c4dec5c10ff220f24d1d1070a2a1f5441d4991859e0f524b8c3610dd12556109830c91b715f437848a18afa147a43ac6c90dc9212635791188263141c2b7412b8262005c09547e990921d8c0438089033e06dc3f488a110ea26f48df920490eb1d8c04480870342040c3f489e713e6023446d855b12e2484c4d14849a36625c441e8849137a236c3b287fd10e924be206860090eb46e44f689e713e61ba437189910b16441c49790a910e924be8dc89ed13ce27cc1b1835323e5236e8dc89ed0112021c8d481a1033e24bc0818115021a255446d88750d360d748fd4849a37227b4044808710921fac3b281a10206045408688db20e621d2424c8a1109202148df9207240946f63af87f4a36716048d988a10822147c8dbc69d0c0146d6280879e93a70ab41d94955a37227b48d481bf125e21d41b186e4920f0fb422248a1920e040c4aa89e713e602240468087114226f48de89d312e215e44d1855b0fd61d940d048a192aa46d445091d0a36b15f44e98970914322844aa86ef236a1a6428f91b6a36b46e482789ec914322844b88417236522868da88a124322552483c955120e46de4b891b724330e144e991d1a37227b48e1c6a50de140fe82786970c053fc634f860493a7022404689d3233e470a4e9d1c30fce1f548dc89ed09ea144c1fc83fb13a640fc30049078b02484c4d189e713e6148427884ff23a226443f387e90d7216543ef883d0a6e1bec34c91b913da1b948dc89ed1fe221d409e8351120d3fc68dc89ed13ce27cc7f8836323e747cc48352178b0e1702909c5790a0214828dcd1b92365478e176837c8abf16542af51bb89e61f4c28951b9a3c6) (ReplayFast.packedGroup 6 0x12be00e80130bae15f4897400b8e2a002c0a28775095e20724e8c4b300b606cc29888430007032414987fb21b21c940018072895f01a4033806500b6007400984af08b24c5476e8f8f1ee63c34245849701920a4c0d98fd71d5248bc019825d0e4a0c2c039815b024d12be035806900ce016c00e80131daa3e347808f6d262603240d982930916125c7e28ea3011a12bc917803321c21c9413b80731eb2056c80c481d9e6a002e3ba814500d601a4033806500b638dc7288df11c4a12cc0d98e6308a21844725848b092e395c6eb881d0186002a3bac0650eea378c3ba9302903f01ac4e892eb1da91dd60a287750e2a01ac4ee8f830b063b9c035806900ce094497686750c62207c22c8f731e1a3f842988617131d207e035806900ce4c4c2458f591e8a3c047b68fcf1f8a12dc14f881e93bb01ac03286751ca201a403586310b063b9c03380651be238947328531131d270e03592bf1f36115c7d14967878218d23bac44d00d61bc44b389ed262a36da38ac63507824c6231ac06b00ca40b473143c188ae11647ed41458c6a05144e183c108ae11642bf87151fb61134229857f0b92116403586f126363e0c034806704a23d6c7a88f731e1a00dc063816100e61c9486886751fc2185c955471593860f0422b8635028a4bf438a8fa325da176238ac635028a270c1e092fd08a601a4033931b0ba61c5479f8f971dfe3dac7c580c702c2069440782930eea0c5c7d489dd0e060db41b58fc11e423dec25a86170112078c41347158c6a05144e183c125fa4c6c2e9845900d601a40338f831ea23dcc7868f8f018e05840d2880f05261dd418b8fb113ba1c0c1b5848b1fc23e047eb84b50e294c6e2e692ed1f494bf622684530de217264b38db0878318d40a283c100d63e6c6db92fc878305144e1931b00d601a403385c90b9a3e6c7808f6d1e8a36dc0638161034a3f34378931f1f1a0a4c4078775062e3eac1e0913d0cf14c7e03582511eb200dc03580691eda01cc39290d10cea3f3c30792aaa63b0a64872531b80d63f2a98cc06b26014c5e0d887749387051431a89c3257e019469a92fd8afe4bf241ac83522294bf62ec86f125db05e400e80130612049a95fc0651c791f1e03487c693db019469a49c389ca05124b3c02100261aa4353841e915b1b3c95f4145915a05144b389c308ae11644f69307137527b603486191ee5270e4b381451d6a270c03289ed137618ec73149ed816e4c2497092c50b6d186675a89c3084a186430b89870db637cc41089ed1391259e4568065262e259c72584511cc5259e0a28eb51386259c03293171cc222b403583f925fa40b497652fd80ca122c72b806900ca389473192fd0c2226ea98bc1451d6a270c456845308b2259c976d2ed0dc14c5622c84531f7d4c4e7d9845f1f9922b60a28eb5138601ac7e688ad0c7626ea988c823261f1e3483253019f9211847e652ed90461f4c28d46358c6a4c044e852eb88ae3b624e8c0651bc5079e0f381e50e2d26fe38b8820936f26dc32989be828b16ec0a2806b00ca274472851b9803a004c8fe812693a305149768eb500d2019472e8e611c4a4bac22886111c96122c72b92fd13d646e44e8841712dd4bae0a292eaa61b179430149d18c7618f44e8530b8d3a1a5c2a647c780ca097239ec01d002604a2117c7c7105504d60e1893681df0a4c02d87370e7a08bc38890c50c32185407780f1045a1c5c09a88210db621ea40fc08d103d4bd696986f6828b4bb40a292f5260e22b2984c6d125b54c1e2298fbf1fb63f7c24592fd1fad4bd622c88ad816e01ac7e592c50b6e1b4496e4145a6063cd4976806b028a4bd44568f771e8922b6063845f1d6a01ac0338f011f663f240b084971d4600cc03987270e6220240e188ad10f618ec43948ad803a004c456930586b204ba456c26f00d6004c00f8417024608947ac88ad0c760d7c496414588a611647df845926063cd40a28f511eef05e496c41459d6a3cd422c80b725da3f6c24b8ea9017e122c7eb84ad011a12546e080691ee63f7c0338f0d00b605847bb84250c2e05147f08fb10e061bc42db92dd0daa27727bbcf7713d54c0e31a930188b23b7297fc78d06094bf61ee84ad016e182496285b70b6a14a42a987bd086118d60358ed48c6318d434b8630a5f716048ff4f3580d63e0a776ceed02c23cd27c1cf9b08b23e9a7bbd03d0dc13c5e7bb82731f053a1697d8f17032e3a1297dc1991cfb064c73e52f98d161a1429a52f782c23aba979c6af0ded4bb6979846125da4bd20a2c31d053a051297ac06b1f994bce97692f180ca01ac72852ef83be08ba976c45708aa4bae0328e62a58b1b2c9625233a22e1b823dec7bd08fd464e0d5923293bb02d44ee4df38d9a4b6a4eec3c1076522b645688e103fe27726e4c1ab21c1371e6e38dc9032e37ca6e3c1990326371a09cc15d0b8100160078005232504d609c8135219d4ba6087851aa5cf01ac03384571e0205847a2516d86ca1ba27d7c2e322d9399603580651cca185c7284eb59d6a3ebc82752dd816e01ac03385b725ba16d2972c38d06814b8e034806700ca389477481611e614b6e035806709fe15327d7c0b70d8e4b6a75aceb506c201a47b880671e164b8475a80b501564b8c0ed8f4f02c20d4442a831d1f5e4b7c1d952e386ca3ad2970c0651cc14b7e361904e9d6b))) (q (q (ReplayFast.packedGroup 6 0x4546b58d611ac6356c6b28d23036a00fc14e84b3017e1db269dc1151a7527ee035806900ce019402d86a71fc234f44c989fb022a3516329896a93f735ac6b38d611ab6348c25480c5036a0a7493f499392e627ec4c981150b1635aa69ecd4b1a4234ec6a78d511aaa34f46a281b502be032c25980e90a620a7486c4fe18d4e234a13fc48f04fd3f5e6518653194d3f3e5c0865317093b6613380ba8b7b3b1476c85bd1db53f2684385149f8b0a548a94fc180162564329894c9f670abc33d4fa9971a194c5ca4fa38ca62d0a13fc27f0cfd3e36412911491a7234c32988dc81fb03cc07e4f8b8a0e47ba7c1c06124593a2e34f8e8a930f1acc4c34775807a1dd27bdc6a925153dde15391488abf13dc2af42c3819a0b0a0b6c6cd02d93dae1c99078901302fc4044f59870240ca74fc2ed1d3d3cfe1c5927c9e6b095c33d4f258ade1a841be4f2189960abc05d4f198d360dda77fc71f1fe53bf617983389d4b1b1482c4ea38d32413a750c3a725413a7e1c183769d1f1b343834e8b86f20dfc1c290429cfb1a7c3194e7581920012700c6a10679001e176838306f1001600280069a3b132c38185b4846b078c11a49bf8b5604c24ddc055025d261e27985388b2f165c9218f1892cf15f429049238d7a1acc35c8d1c87830f0481648698782398a422cb53022a313a1e0c3c12601210e08a89a28fdb077c14e822c8eff14042b747498d460fa4399c5ed005d1c9e35790bb0ded1c8e1f2916e85570ecc1c0837c83e307c415541e983d2090a38ac053014501ce4df86dc8017019c039800b0e2a1164786471580ce01946f846358e661dac10346198d261a3c2a845c989ea144a2cfc7d30fea171a1e5c7230ded06be132877f246d03be464842511b1002e03989670c6a01cc22c84531f7e01cc077800b0c6a057c032810300ce06bc0c083cb0e2a113422985c908b2125c8028f5100ca040c03381810b2e463c90983832525165e0cc81931cfd0f2e2c185311dce21920d7c0ef00e618d4005815f0b9a3b9c0d788650a621c520d7c00b020603bc94b85cd1dce06dc2dd80730c6a057c22c80e90796016c38a81b3096614c40d78619108624743a487ed0dc216742cf882d0f660eec1df8393072a03242cb471580e611647ef46198a623802077c00b0c6a057c03983cb01de18642c185311dce3804432461980e603bc31a800b02be0f2c081806700ca3ad443d81810c32259c75a844d08a6172437880690e4e12541e3834b1ed63ea418e89108c3302ac1e481d881df01cc73a898700ca002c08180670c6a057c4348181036e113438a9315092a122c42286d908b2115c1e5806b00d200840098f731fae12b41ee93071376109430c92230d62107c33a86db1de23e3c41683c901de1ecc49181b10775261e2c185311dce261a73ac71500e618d4005845908ae1b8441587f9262a125c75481990b8d38061b289948c6b01940058e011c1e01cc31a8e6308a2392c24b81991bad380603989671cea019469a80691c4a0f2c039800b1c0239f41e383c91c8a4b64378831d06960d5c2c088f5022a22da73ec0ab001601cc73a81d91c0303a4032801d0b76173473081b3096614c40d787490fda16742a981911c02065c2aa8dd7091e395a73ac06500160574707815b0156075400583cb00ca05747078d350afe39d41e486f09ceb0194005815b02ba383c732c0ab03a527b60338ef28b270c7447c43cb80ca3cd471e41af836614c40a1407380d63e6c03992f100d60f2c7c681af00e6002c978881700d64c04245815f019201ac034805b1eda164c7e2829321e20f1c39291591f9606cc917481780d6019c78041af80e64bc4005806b102e01ac6db83cb035e0f1c1e4806b0156401c0ea815b2322164e064806b00d2019c7808f6d1f560a4c98b41af879601ac034806700b646440648db71e023db40af80e921e20a4c392873f0ea645cc7d59009200e17341b68fcb1e4a06bc04487fb0286164c0c649dd84a2180a40bcfb308ba3f221e5c3cb00d602ac98084e503b11c9e05590c28e23117c6d7407380e601ac7a2407380e61c521f1c57b094101ce03981a525e2002c033806b1e0a117c77e8497033239d2039c00b00d6007403983e30e221bc42bd81911d091c4603581991a9d0f8e03584991b6e1bc2039c9dd25e2002c035807308be0664752407393ba002c035806900e60664745407393ba4bc4005806b03320f8c74f848b00e50f8e035836f1cf901ce0b180c7006a01ac033805b00e61c94393873f21a2066473a8ea11d1e03a4409881705321c44872831b245e13e41f1913093bb02ac009838501451c4604581e30e21270e773899488cb1a74292422f8db608bc232481f863a203a3bac277013512be2ce87ed0e910d763e9851681df0a4c064845900b6000c39c815b00de43a40778431001a08a487a41458fb21e54182400b828a12bc005806b00ca38f47cd849508a63e5a0a2c00b0afe12bc0058495028a01ac0328de31daa114c7694145801612bc37586ef20be463c24c8581092a13340a285831dce019c032801d00263ddc39e812f06ba0d5c3ba881f0a6237c42298efe903f261c4b28995123a478440ec1c30b8d1dd60358f451d46065479244af801605142c1806b003a004c4e1881f095e3ddc4b392f11f923d1422e92e70b7a3ecc434851d2609) (ReplayFast.packedGroup 6 0x2dc42839284a09b141c94286d5209a241a9bac5e50da64dd27ecca8f1fd22a4c2c585c11f963f643fb84551f1907b6353840d094a1804303869d0d2e01440f653b78cae2c7a9d9c1ff1db33b647f7510985c6442436f53838caa2b029c0c03f274a4e0c2bd90e5276e4e0408a857b2772195c5908ab326e606dc0e193b316154ee668b8bef26e606dc0e193b319f94e069dc8657163e4e0456253b99a2a4e0461e53b7a76e195c8468b1ea76f423468a4d67822a0c146b3879307f21d8c25293b5812e068a9d8d25b25654e0e01f93a52756194c9d881150af6195458b8aaf27064dcc0db81c3160e4ece27285d4a763194c32a908d16294ebe3ec875102d54eb632a8b14a75700fc9d4d0e527494e9e32a8b06a74b4e6c9d1ca9d0cae2e2a9d0c13d273f1f643a88164a1830b74860539d89c619da9cdc6530caa2a629ccc6c30e094e5e548865516c94e5626686590ced4e4e8328aae8ac70e042b15391899a4e3e32c867ca71b0adc33d538b83fe4e2617182fea4930fcc9245387a61a18c49c2c2450cf54e0e5608b1527030e048e1537f89d219da101c76b04054df6329865515c54dee15b9140a6f30e04179839f06f13bf63698efca6ef33f432b8b0aa51b18dc9465375847e18ca247c2d3091d4dce1c993168bdf0fd42f744b989724cba9b8c1150d064d9a9b7d1e10b8d4c860e19124a45f143c0c7856e8ac70e8c91787090ac64c7e34d8f58a5db025c14652e7875a493e3678708a10f421c28c51d59a2a439608a9054a197070c840c58b21014156341931e9e4b0bcc8e84f19a6422e5a4dbc1150a29234e262867290d302e41d94493a19620fa247c217050900fe01f8385091e124c92748479e321c22247c385007e123c1be869523a5123e247819100564bb4244448f8af6475424745bd85ae234c1088284891f00fc2bd83851e4a211c8e48869002627ec927848f136e40242de4869812a00fc242857b070a3c940c7848710d13b6617191089cff0ad433e48d385ae00bc050828890d30b5c1428289014208240174847870a0b54144848f0cfd204616a867e807f211c01f84b905a64b9a01fc869108e00fc73f92ed11a6122404f88109cff022404384931cfd234e423933704ce025497680ba90d3211c469802b0912131443448d38322211e1c2857b1de2211a425d0552129211e872818f0af612142438269070a00fc04a8847005e3b6405088d2908f211c329884aa6db160424584b90a3e140c2808488a6d71b343515369838606f45395367a6061b7a84ed09d0dc14d4e2c09352a6cb16049b1c6a923a54d860e18f4ea6bf122426c84a4a6bb0644057802b091148e60e19238a6b706f49a6535987ce147a9abc6af23454d561a48336a6a7105c28f53518016257a48bc00b122d4d3e0e1934d8726444a4acc00b12b1488e0818d6081cb063c13483850a02160476c802f013e1064252852501ca488a9a0d341196d4d2e1c6832086070b8c181533780424cda9a4c38d0df54d1e284802ea68b0adc1df5125a24a1b7a88cc10f22314d0e3298cb0a683194c657533f8ca633ba99ec65319d94cee169828ca6731aec1c986f8a66f02dc244533587ea1222039c5e10d6201ca999c57f23914cc61fa83e70c014cbe2628676a65b0b8c8ae9064a6570e543b653298726419483586f8a64f1034943532587f21802991c0fb03214c861c98b34a63f1b7c7e4c8230f1a1f4c7e4531ba4b21452829cfe720a6425298cd1090dc146ae8d58d60a62f1e3c8325315871a41b28f3c1c3034510568f38414a627194c5c75307a60e3122988c6c70a8d4c1e65c859f19bd4c162c3858b191900fe976803ea6074bfc411441589ea1052975c11525d5113e2898535089e16fa980c02f05f64bf628586a2a5e31b0c8c252ed898a1364434c2d30cf50f061e08868807f0b4c01f52d9a5b23422975c1c3236741948d983be807f00fc973c4890042099c04a90f101754b662c38cf4a57f194c5d1529781a21cd2945c3bf223e1b7287ac4f321e949fe3298c12a4fb194c619522da45a470a921c10d223148de2729196a45f1c2434786f0a45b123433f50b389e642ca911c055051900fe01f90e4a37b178432d86508c8b3fd438b86450ded46460f58604a31f045484a512f87f640da2cfc1150386167c84a50f5822a42ca878c4e70cfd43962bd856f0d26474a859c6b32165430e9888fee9d7b0b8c08a8ebca177106c111c2230c093b4e271840d08e500fe01f857b2391264e169915085a318ec67d427f87f63b4a01fc57b070a1bc4134818f070a00fc13f8485090e025416890bb13250b46134818f070a00fc13f857b090a121c04a84a521763b64168802ea1771a9c4db50338c221c9a816c34b066d406600588c0a00b085c30349939db2264c0174fe1842e180a6b5c1bf1475359e0a2851a9287002c4a145bd80ce01940c092930b79359608a8d6120aa146a6b0c1c30339356e6098d558ca6305a69ec1151a79352e3298c609a8b19d43174d3d8386171c8de819c9a7704540e18ec49a471b0c38449fb81ea04ba2b5c2d30cfd00fe13f856b0af61214243809504de0e140c7837304d21bc43478709007e3b6401788d391a6264e07282150519234e25282d180b20b44146403f8d4e1a3c009806700d604bc2a889fb0916234c4c98d4500d601a4032805b1a76)) (q (ReplayFast.packedGroup 6 0x40c0ce535d8af24d8a8f8c1c3250104c62bc850100b20154292403f8262220c01f5099a142062c8f8403f807e42628c8d19104d94cde25c935c8e371c6c36e52f18caa2ba2916c3b306ed475632c938ca20340f488a441585e60dfa1fac3931f5d00fe0988883082a04c499b8095007e1a943618d2325e20ebc24480bb07e60fd43518369245925ce8808ac4807f25cc01f93a323aa4eac9db4cc389e6330a916c2dd24594d7624483e7005a4cdc04a870b0e0a0ebc34d826d0176139c9ae867d06fa035c37784a4a77b043c28a51918bd246429ddc6f7272a16fa9dcc2d3212d4e4e02c841ea707196c35b86f6a7030b8c40c909a9dfb08fc77e4b038caa2c0a9a1c10f20a9105609888830829496e016826c882b25cc098803f082a4e8a91bc1c326e53ef658f86571a29105608a925b08f63ef42728415246d3ef692d93431f7a105632b8b01082a2c2a9a1cfbd246d496e68b8657164148de675841519f9414e136837692e704c4441925b007e25cc09890530afe275e27285d5097212244eb9236a0a70454329847b275a195457e8b0720a61b8c57853198caa2c5a92dd0e512e53ef62bf85d09d0b1a3c348862c91a72be446949d780364a724b9c131007e4e6c441d33109721222322c4e90cf5158e92d851a83db162c37b4131812a00fc24384850af648bc098928f25ce158c98386590cde220c4eb93190d4e07b437889bf1d0a25cc60b8cb31786314c64980bb0d7e0b8c2738645268632da322c63b0c8a4a12742d127251e4b9c7de8907012a250c05d84e70caa3a129a1cd23225219fc1c681f9056e3eba742c9430d4e1bc49478ae515ba2b2c2f086bf084a4a145748d23225219fc1b68f7713760a0c2ea8e851d86070c5705285884a18ec94253199106426601f8f8c9f7b195455349d7a132220e098857b260e19bc32c922f090a121c01f809513ae1a9c0f686f1137e220c9a18fbc8c8b191498c53438d4e1bc44df92e725be04548728bf91a7a33727ded2e7251e2d5c5b888dd166a2e4427984251f7a153c89480bb09ce4e027decb95214a4d0c41185db0fa64c9428948839f7a220a9c0c2510cfd4a1694286de9f7b15ec35386f1137e4b9c96f8655022a3ef483287930f2a1f5c41690951fde2bda7dec11520aa2ad2441c57b260e19bc24280950caa220c05d84e71f794d0e35f8fef0c764a1641487f10c3526fe36689bf06da1c224ebc131007e4e942b192850af64b9c242809513ae4d0c69191c306da15bc2788115251e195c58c8ab30bba4df635f932ca687045432b9055163d275e08a857b260e19bc97390e5187a275c5f78d1520ca348c3c6838d0f5a02ec1dd84e7036e070c2ea8cfca50b15ec9428d2323860db42b784f126854d163299382a6874b9c94781150ca619549c98b11155e1e2c994c5e126370b8c35f8716a50b194c94253078e161c1434c868f238a15ba942d0e52759413632b8a9c9f7b0b7433f4aef9eee19f2098c57b23923ef4098848515dd04c62bd8fbd0d4e4a44098803f209a47ae60b91278caa2ae2826c57b1f7a04c404a803f245e07b47ec9127209a195465b504d807e15ec04a922f03da449c3578655194e070c9a686df178620ac17987f9209a17042c58c92a253181c301841b23d5449e5748ae10d5e070c36f934d10562a9c3fc82f30b82162c8268adca13300fc9cb4fd9997219545754fbd807e04c47c6cf8d26fa195c6564f8d95c6359e3298ae69acb4d0c65c4af9a24e19fa577d021209e1a5c300848b0fc319dc894867e889f1fe43f087d70d72113a55fd38904f20ee2227c4f30b16113a0f6c57b03d904c62bd91c9026127764ee86e4955b2e5432a8a9e95471b4c19e46458bb607e43014131807e15ec9c086a7252204c43229285157d191601f857b27021a9c9488f8d1fb204c47de8645154615ec35392910dc604548468aad0caa34f46104aad8caa2e9a551c655188d191608a803f0af61a9c9488ac5158e1b8c55d908d09e61ae42c5909515461f44171864482633f6408a803f0af63e349c08af902622ab45778d650caa42345f34d658d760e4c83293290f1a19643d690990cf12bbe32a8d08955b2c343718115211a2bbc5568d3d89e64c6c8324131822a00fc2bd8095245e07b40e19373026234f408a81c326e6195484086e3211a2f4269ec1c30caa42045fc8cdd05e64132098c1c3022a4c1c0e181150af642049a281310316359469e83f9099a181c0fc8d66a68b42345545307956a0bcc826908115ed2be6353929127722be432a8d1f0dc6070c08a8cdf268a4c1a57ccb2327761b8c57c53bb838604542cf9345a12a13343ec867f0f664d127ecc03f0af64e043539291277600fc7c693bd277e3f640e18655172a423478c89e70dc62dc29dfca9f152e070c8468a8b0726279c3718a92a50b195461b4fbd989219545644f8da1ca025401f857b245e4e040f686a725224eec9de8f8d1f7a3f6632a8b849f7b00fc04a857b245e07b47c681c3269a19545ab8b3505e64a1482685e5261a3fa4300848b0cfe094c1e04f8d952e2a3c0e1934d15160bcc8268fe915263f642c5848b0b823f2c7de87f708a23e32826c6a720994ef65508655172d07b620684e3094a1804387869f1da601ac0f653bb951a19545a353b99a1619545875285970a2d5c5c88907214a20ac3fc85c10b16) (q (ReplayFast.packedGroup 6 0x512e41d9338a8931ae4a1986f689270e4c2499338a88f02bc2dc43af875e19bc38354458cae2a7aa21c4f509ee3252a20c1b7222d50fe82383d4a87b18f459d543b8da21a8c399c5eb0e65456e205915aa873220c01752e58fb63fd427b85950a6e1bec09992e48ab316542ac5437880a1492a1ac6b9027a3daca19d1110a6d426627a8559904620843f28ff521321562882c82110563fd43fc90a10b820e340db9104a8630d24881542f89c642b29abd10726ae20ea93cd279104145760ff82e322b950b61058219005d50ae369823f0bd610d4319542987660ad41588630a84f0b8c35d8804a84b0d7c86347b78daa1edaa11c50923a1508632a8c3ca83f2b8c32a8caca83b2c5432a8d14a837199c9478679229e19daa0cc6570ca62c7a0d7c291035d4e0635a93809603195c3298b00a82f0b74276867a9acf195c6b353a7a4b21462346c6c105c61a323b4d3a719f9167605387690b393c1e35c84f70b2a3c1c37d515d8d8245749c4541585c6043c1805413953219545c55319a632345aa08c583137b26f437d540f9ed641ac9c4540d8b0e162c530523da47a0ab21a9c3530dc9502e1fd85c88ea31d443fe54098f1a1d2aa03c4c524921222a02c5850b81500e157826ca803152c2a684c70b694ffe05785b69ff33fe436f51a58d6646929ddc7f510724eea9fec5090d454fee32a8ca6a7f3062c00347e78b0e1abc8d187e71076491c850818b071a001a5abca8f0caa2d5a9fbc1c70b814eee35c858b27750d8e1b186e893a70df44e98378a763043c9d853f587f2181a9f9c2bb0572029a9d1c3a327454fc628391c8a7df13342c185bea7db19b426e8676a7d31b449f447b7869e429a386c70d0f6e0ffa9f5c5830e114fa621d8632a7cf071c1df53e58d9a4d6281ed03d0dbd4f8e0878a4ca48f13d492353e1843a181a9efc4070c094f7635a86b117812c0e5818cf4a5e34bc465b53db898616da9ecc00b10bd4f5e0328067030d4f569e28376a7a74f4c5bf858516e54f4e2c5858716d54f4621a8630a79f0de41bd809327894f36048809306f54f2e05785b0a78b0be417d802ea75b1ad43598b9ca7470dec1bc80930d364e8a98fd31f26b14d7e9af84a2a7570a8c13653a38746412c1bd82af0e0d4dde1bb90430d454d661d18708a657091c37253078da608fc2f2862ea11713c4345908aa59f4b3c37c52858b2a4bca8e4c6330c5e132422151c5a6720e4c967508ba116149284ec2f3075a0de2841c2f3075a0dda685c7ad077d340e387847295eb09e49c447498d961d224dfc02f05f21d224b9c10b060912e62c590a881cb4274182403f807e039425c49078b0e16f60e185c08923334c32b8af481cb00fc2bc91c901c90776411878d03ba195c559925f142907765f7925f14f907060df819c81cb039401f85790a0215bc8e1836d1a461214810936d0fc1039601f85790a0215bc1b486a9012a121491d879f12b2039494792e7260e47148e986590cde1ab436680bb038207745c58b9516ae2e445b885dd2509077628085790ade062c7de93770dbe208c415882d0ebe1e343fc87b303ba25cc088875f017a070c8d3906d0b820efc2e38295036a12a413d88a50ed9077618082e31ac22e9a0e0c6970373105c30040e5937e0da401f923b0a0215e42b7879f12b21214243922f012a16f40dc81c1092203949d185790a0215bc0c581dd1f7a25cc35781c30dbe208c416875f0f66469c1df827b114a4caa072c38505ae039414441dd9892347c68b8c890c7a1b84411875f275635820e0d35d007d06e691d85010af21e7c4ac8c371a1634245c28cfd18ea18f428f86af0dba20843cb8ff510461ffc4e08485090e1404354809507f21064248802f03ba0be44838d0311062f9c171908326723dac81c81b9038212dc14f8826920f17742fe865703f2241c58545bd8a0215e43cf8959082e16f49438525094a013c05180ad01ae19cc33d53118cae2b12483c38501ca0a2a1b4c03f06d215f49b685d086d30da401f84b98b0212e424483f326b10da61b4803f0d5214042bc856f120e1b0c8e24907807e15e41b485010d521e7c8e993c50ca6195458b9021160e2b4c4838b1126222bc42c584251f954cde1c99106a517042c0de9372937f4db401f48838da617b435143698ca600fc9b28369137e220c9d652718caa2a82156c37d06f20ab41364369807e0da491dc6a90b024a427bdc2f31ef50da6329836893af06441bf4369937e0da223dc1c325150da601f86a90b02474c01f85810d5211ec4eb93cb11061bc432a934515fa2c1c0e1923b266e2bc426286cd09121c241b49270a79700fc4eb888326321abc32a934515fa2c1c0e185872793445c36f49d78b02275a4dfc03f0d5215e494889bea78f17a410686028b7b0e1407285bc937f26fc01f93c5882e4d7628085790a3d47168e28708a6071b7c0fc9302937f194c9ae89bf27594f0e32c85e125094efe36886a2937f4d7401f89bf277d4f0611c85ed03ed26fe280879f268a14042bc856f03161aa4329865511362b4c4df8b172656472458349bfa51e4c1c3788b110cb226fc2f086b1250a2bc2995c1c30d5e1b7c411882b105a1d7c3fc87b31ac2469c2e085c720da04442548591018a4caa9dfd35d27354ede1dd92cd20f14eae0819212a10715e4280908326e54d769ae803ea6c7) (ReplayFast.packedGroup 6 0x19c78186fd0e020c9c7cec06b027a0c74428835f1f213c0e03580671e064b5c09e835f10a13dbea6589490792232405b806b00ce16dc473858b29be3c0c7b78851027a4b5c1a488b69edf01a40358f6f00ce3c0c8588f9d063a0d2c45b54df92920f2446488e70b1602dc2db94cb00d23dc4035806920662364a6ec6310cb20f2a819c617206549e6858831d24f23fcaa65c3c91292532c47088c91d6a1b0c2c588e6a9b726544bc8067003a004c43d812d027a043c7574f1186be3c42a6cc9eb00d2019c77486111e19535e1af817ea9ab0fe4a69c4cd08e1534635686fb0dee0c7430b89110da627aa4e4c9491392162c2c38982a99f21fc2c58864a99725c4a6554cd928a162c4b154cb87922654788834906be244443d813d10f63aae4a480ab00ce0074009812703aa06fc0858eaaa99315e494854c793fe162c4ca510591f2162c48a43c98d320f2488294418b02147a882d1770d1e002c20b8581129a195c814889287931b1c356894900ce019400e80131dce160c1e488e1220a510442851058d5a019c032801d00264f240db812f03010f264a483c9298e019c032801d002653248828187025a218408a8ecea20b3b9c2c186cd0d5a0d7c43f86df07024412a64cee7036e160c35693c8a98f25241e48ee70b061ab40338065003a004c0ad9441825a1b7ca2092f6879302dc3668ee70b6a1b1c055806700ca531c1e4887b03aa4bda1e4cee70d1e1a6c0338065030206141e383c906f2158437854c7803a004c09754c5822a146aa61c6cd00d6019c28385ab0aa125260058949298301ac0328f6589c611da7afc06b00d23d7c2988f64a97f01a403394bd8d3e1a5c19e4f1180d2019416d82609e1f0e7c9aa43199e221bfc37e8efb1e1e0c642958818a91301ac03480671dde0cdc30b9488a977004c00e8126a97315e437851fba3f601d2a5bc2d50cf146ee8dd8822a96b01ac03480670da652ce8e8869f0681521e03580690c6151861c582eb068e0c3a87fc15d21fd51461c39450a2b716048ad477581861dd28e7c383290d05b62be816ca3971b241a950d780be435a87fc1a52901342e13d827d1a154296024808292ab0e2c4aa4fe38afe174a157c4e5055d39fea0d90b695df18049e3840292170e2c37842af855e211e2bf85d88b9f1acc84d45cd81c643fa157c5cf055e243c48585cd0e0a1c248c282b50176038c2e845cd8b9a16a42e7890f1216211c5778706908f0abc2d185cd0b52242c337919d28c1173e42386c317f2173c5d386cd17a21ab40db8e7f178613cc89286df056e208c3e98fe30e16173433e4fe3921e242c28a810d145e07341994e7f8b9e2e9c35686c317f206dc36f8829105a1f143d983bf056e1a643618bf90d9a2f443658bf5055e147c1fc8e7f0ba213342748fe3176539fe2e791590dfa19f2423c6c317f2173c5d386cb17ea06dc1c686ff108d348e8e586dc908f472c852937f1765173e34782af2521172e0859266866719b48e742af8b96173c19982af230a1bfc33b43338b9e172c2bb857d1786211c5ee890f12161c243858d230d5a2fe49218a2f039a19b405d42af8b9e172c1578ba7108e243c48580bb039a28bc2be8bc3021a0e342bb8bdd09ea06dc1994847908e0a9c73f48478cde1c2a157c5cb0dde243c48581d1295e02ec38582af108d52c6242856c85530aa48a454af875202ea935c5e524d552b6040814d030952ae7678e3d02be3bcaa54c08f012a128aa53c091012a15caa52c14f0a9a51dc2a554a38da608fc0a7833c9fbf3f7c7e584591cc1528619d8247068151ce7c39472a93f052419e549d859619ac33d549b88364f82a4cc7570e864a7aa4bc6d3047e4722a4ac5e7081218027f1c63b1fc5524e20e93e0a90719544ac54678d3e1a5c19d53fd8c4e1a8a97ec6d5029a15328e8c6d30c650fde28483f69ef30bcc8534ead8daa4ff2491c92328cd37a617591d09bbf3ab47038de91bbd3dd636892fc9eaf0244049837c9d333de47c282731d313d567fc867a9d230254a414e899d123dd474a82751ead3a26744827104ee3a42744ce8904e63d5292ecf8724b9524625e85b6a7e31a649f8548f8c62517c7f4525d8a0e4972a46c7ef0ae1522e7fc8678a9130e347fd548785da0c3aa42c0fb02a1520e1f3802ea0771abc81d52f7a8fe3b1497b8de2a90303a40a1547fa8fe37c40b18ee0a8ff05740af8e0ea8fb054c19e478f8f1e0bfaa3dc69d0ae54f6e9ed8572a8f30ad43395477898e1112a3acf511cc63e3c786880f1ee5480e35d9202a32714c48c9544385d6497219fc33f066d330ea218cc3193d405e9c490172405492e357924b210951ce36a92fca60b0bbc178802e9f0f0bd47c34ff9815a02bc3394f8785ee00ba79dc6af1ff10f2e35783ca800701840014ef59eca38fc7c38ef5101e3cea647d305191d51c6941831305de00ba4e4c9c9135e16144cc50a78daa429a64cc14d066d323e647859519315036a068a6d0b2a298aa37ca7128db1614535546b8f3620ea07bc0f701f21a8aa34c2f70671519e3588cdaa8cb0e8405d5463898e11da241c483202151862508483a32e120c80d545f8da218baa2ec1510a99516e0058892a8b307e412c545787ca111a90fc4df09de487aa2ac261244a096a972c6b925c9514e2748476a8a30d54863544fa85a0c32a26c3930771))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0348067003a004c7e58f711e1614bc93c81270322056c79490d50e8e431485887ed26cd0e6635c8eb500d2238446684f71ee249e445b8949003a06449bc87a2864f252405b85b700d601a4033801d0026203c75a83270d720e644708fcb1ee23c2c2979279116e049c37f87a3a0124d8445d43998a0225241cc8eb50f3e4d421ccc6b90a0215e42b7818b020601ac0348067003a004c7e58f711e1614bc93c91ab024e056c93390b105ce0a740d891730f460e62193ceb5129203bc4ca86af0a0223242bc856f0316040c0348067123224740e18d6126e60c9c3ae88f905c23fd49a4834092331aa4948480f92921404005879f29990c9e18087930ec63582077c0ef064e246475a88e1126e203c4938eb50d5a1b2c4f586cf12220b8c75a894900d2019c09a90091dc21704798852f23161fd2493c32712323ad40778926901f24dc0778327123202dc29485b71d6a27fc4a4880f00d601a40338fcb1ee23c2ca688319863220f249bc0ef064e203c48c8eb511c201a403289950daa1b3448889ff25a24b24a07491981de0c9c4078949016a01ac03485831232270c36186c90d8a1b1c1d99105131e26641c98fab1ece18447d8491992320c9c4a48529298e1b2c49b853129b124de0778327124f2524035813520123d1248fc06b00ce3e6c2988ef2923325242c580ef064e203c03580690d861b144f8891906ca3e9c7cd86111ec5246636489490b161b0c48a85290156019c0ed94cf038e04f4770480f929224dc75a86c30d8e24f42c5891c864f03bc40788bb064e160c4a486ad0d2e247c773891d0b1624f436788eb1db207e436f88230fa60b8c76c92670206249c9098918924f40dc1fc85fb0c0a249a48fc583129201ac033891f0b0a152448e4933a06e53542e348678b063b9a407c9490d5a1b7c41687b310561fe40e183bf07c34dec2e343c980d6019c2a488f8865b07e412e4327879203bc35680b70dbe20847fa83270a520f8436986cf0b6e219c18b86ad0dbe20b43d9806900ce019449983bb077206dc15b8ef5065a3da4723880f1df124ce0348067071a0d3c19b492d905a1ecc41587f903921714482c0d1077d13ee07484fb0a6d0f864a486ad0dbe20ac3fc85bd07c11876115861c87c30f2407786ad00ce019445d88eb05c640248519266864f1ab44a486df10423fd407783e10da21b341938867925a24f49c18932864f2524356832687c31ab436f882b0ff216f448e43c987921ab44a48eab0dbd0f264a480ef0d5a2164193c6df10560c663fc85bc81df25241e494cb064e0f840778905063226644d7887f09ee3fcc8d2882103161f6c820937912290c6648280ef016e0f241f085b7064e2524a65831910ce3b8e7f98eab90561fe485448678d36219c85891a5071a062c94d4905816e0f241f085b7064e0d7c7d2431980d601a47b88fcb2066263c36988f911f642c2077c31901dd23ee03480671ee20c7478540ef816e0f241f085b7064e03bca6588fb120a1b4c75586ff873e1bfa755c06b00d2019c032801d002604b47b88f0b1cc23f2c76d815f206621ca482c6d90dae01ac03494dc91f743944bf46ff80d2019c81643e1864e532c4a483e10dfa1ab436f882b0a571fe483485be87c3007498f81910af61bfa193c0ef29960f2419383e11e2214aa46cc11520c91bfe34792908a571b3c35686990dbe208c3c687d30dfe20bc295813d0016217c832879f252520be47c8865102f0b8c2e546ff8d3600740c88f5887c325241e486ff139203bca6586ad102e0f84882481780d2019c78746ffa99625247f988230fa60f242c589c901de1a3c37f9095299225fa37fc103022a484c4bf432781de2524a6583c90d320c9c4e486ff0b16002ca6689ed102e0d7ca6748179fe620ac3a788230fa64acc4bf8579102e040c2058524902f06fc0b246ff8792532c07783270dfe23e4369898f1332252440b834b1d56533a40bc06b00d2019c7778ee30c22522237fc9c90d5a0f8636f88230f1a41941cdc1150206484c4b2432781de532c1e483270d9e23e417186cb131e1bcc1da86ad0dbe49344108797064a08ac1cd88d9102d0e6e0da800b102e12cc1ef842b0f821e941cd43278d9e1b2c077894929961ab42c28589064e24144d082e31fe649344108797064a0f84279831912dd0f8614e87db001614e40f3871707c220ba193c9490b0a532c07786ad064e1b7c41087970fb614e437f82e3064a236630a93808dff1ab436786df10461f4c47d852b8d9e1a3c1c086f10af2463c47a432780d6019c2958f0086331a3ca6440ef92920f2434788c901de1614466831909e653244624319879223240778f6f29961ab403480670dbe208c41083271dd21f6c35685390d9e22dc36588d900ce185c30a861106310c9e35686cb11b21b3c45b86df1042160c0358531027a2144193831b06be3e7437f87170c263e82193c13d10a20d7c7af40ef9ede532c1e4806b00d20c9c7b683c929963dbc19386cf116e232435686df10421e5c077868b0a5e0c92077c6ad299625241e488c91ede1b2c36788b701de230436f882b0ff220843ed88230fa6019c032904110a23c0c46290950b82040c0db94d69e071a643cf43278d9e22dc36588d911921ab403383270c2e185430886db1046208418c852f06361c5a193c6cf116e1b2c46c806b00d2) (ReplayFast.packedGroup 6 0x3e743478693202a02ec26485468f0f1a9c3548786a067132433b502d8d521aac4294fe78cde19e27e5c34f29593e961c9842a9f431a543768f569f3b1a3c349806700d615327cdc2cb04760982154c2a90ced3e4e276867e9f2319ac2e64f718cd619e27b7d40d28de29e27b4c6d3068115961aa910286eb0dd48c6937687e70fcc2b284889ebf48fc1364f5d84d240aa7acc10323fd3d3ea39802e8553132c1544f2984b6097404083669e2b15ec2b64f0f80ba3c3a788c2e506013c3e02f80631bd93c2e27f92fc9e071aa4a5c4ef98b0e4bca77ac6b928661bea777c4f30d72441c2c59432890315dc0c843ff87b6120495383fe9dd713fc8f74ee980ae147a771c785057d3b6e1a291829d8713947c94ebb9f2218447ae4233853a08ca418c611053a20c205fc0bf00e912ee25d84489d730d2411f825a9d6316042934eab8f361f7c1918d718d1614e26a0d2cd250134fe6a08d71033234fa6a0c19703263502738ceb11ce139ae7558e6a9d6f39cc75c81951d893ac676181951d6d3aae75881951d7539d64f088b103fe239231ac03d04ee18d43ba4e619c7a05847794e478052049a6f4c553032127d61e186f0800b184400249c988d21c8a0b8c0f302e122ee2ff88ba9387037433f499981f6054a260c4c107da112a4bfc1c3037e28d24b2c965187206fc5204965838606f453c493d896e12ac2df493780be0184192493387120b3c14249278e861c4c27c9480923f0e2448ec35f220524660798154922b043c96543cd8702519474f914b079923ee0a681868e570324395807491d7042c9b348e79dfe40da466c6670c5922ee02c8224916f19a431748ad86b61ba242fc69f0c050fae1ac83ea90b34c140178119061d21361c18312906717ac21f863287d7086c9e390030c060c441f58057023200ba417d2450df5203e9d7851a8fdb1aac6f4477f870e1dfa3e7c65924151f060fc87a28f7f19648d847a385b64c3433f86790c0e12fc3398ff90566096c12e835f009a11b40414789870217341e843438686423a3bfc3432305192e1c491c08b2701647484543a3764212269c6bb202d10be1498e7488571aec78a9078878f453425d85468737017489a439981a20afc26987cf0f110d3625683dd08550cb62348542864f15e43bf41e7856e516209ad3eb0b8102de09a80b710ca019c03294bb295504d605b8865026a2654464801101de01a403381e7064e0cb41a094b505c2263c35885ca865b02dc09a8995119223e435a882e864f2654464806900ca0f141d388f90d6a0cb488441e7826a00444568366826b4b7c00840b780224b7c09a81e705c61b0400580b726a2172c42f40b7929204d400880ef00d6019405b813d10f63fcc41587f9064e11dc9f79358864f252409a813d062e02ac0ed83672482216205bc011026a0c5c0338ef306ce01a477480651be201ac78081e705c603bc4a48f0d016e1c24785838d078a1634775924d109a1efa05bc06b00ca11dc2668135062e019c779836703ce252405b801d0026160c2d88327025a536c757834d022a21821a6d2f71fe606dc960882a864f484c2bc91b883cf04d418b801101de019c80c8851027a3bcc96f88e106ce3fcc41087db26b2160c82084f109e61e7c4624143871a4faa09ac011129202ac0a185831d6a079c0ed8135115a0d9c47581c71e71079e0a185831d6a00444a481e710aa3b8c48841e786924ad20a1c011028603bc9ac80ab00ce019400e801303b606b609392f682bf01ac0338ee10a623d120a1c011026b22b442a40e9871a52d202dc6b91e2a441a008c0b70b6e252409a801100ce01940c294ab299e3e92008c135016e16dc4a4806b00d2019c19380110d5e42144108ff500b6162c88392e11f963dc47858edb11f60a74297903301d206c40af814103ce45aa02dc011064e04d405b85b71192016c4e4921312ca0e6c82a405b801601ac034806700ca3f2c7b88f0b1cc23b6c1e590b1206612d421780e90362057c3e09023028500461938135016e16dc0338065002223244ca8eb51392484c4b2836510ca043c75792f7015601a443281db021e0f1c1a68ed10b263b22008c94900d601a4033806500b6162c35c8eb525c23f2c7b88f0b1db6213401a852f02be03a443d8181036e0e644bc9213135217043fa87f30fca3fd40f38fe7219a441c1ee801103590e6629786b90b1617043fa87f30fa63fd40f39037220e0f640089172864f04d4033806511ce0c9c0c081b707320d944ff43998016258c4cc894900d601947f9882310561f4c3fc85c11392484c499897e864f26644a480ab00ce019443f92f7036e076c1b089ff1fe6208c41587d30ff24acc4bf92131392170209ac0ef003a004c09a88e7064e049c4cc8103129201a4033836513fe1acc9338ff305c20b8c41689150f660d2c1a0931512790c9e09a8999016e16dc48f8fa4826b0074009812f016e16dc077832713923ad409a88c9132a0e6447c864b0206428437fd30f1071192e1cc88fb11f10e66034806721620e3495e4135864e272475a80b70b6e0e6437f89a9016e16dc9708eb50156019c7d2813510f63c2c09e8161122220cc7a74135816e16dc7d284f712921ae475a8103026a244417190650f163fd482887170dee3f9c32589f4826b3ad405b85b7129205e41a581351e9d1bfe1cc86b90206)) (q (ReplayFast.packedGroup 6 0xf0c06080c50166024c0488415066251e433c43c3818a4234148c2d324e50996049809105e640aa0d7d45303b1030606293750181031606081af018a0994129930c84cb0b6c132930d048a10b2132d30d216e09443208913127638e450040c5818206bc0498091018a1e3c1bf869b0d3e2772062c0c1015202c40d780c51c5609940128243011e008c00a809107660a4495c812703a60f0c49888771b8e06f46ed43c3811e02441e186111b8e37821e1c08f0122371c6ee4291852249ca062c0c1035e0994049809123c60f0c1d180c506f90a4616981ae84cb024c04882651fc21a7c815426584a6095c16d86030d3e02c4049809106fe0ecc2a79272835f0304058809301221ddc23f81e3035e09941d182ab0d364164939426583c638ac1c680b1076614cc04780931226239445889ef0d7e0b8c13281f904aa4e243c587970642184478b8e9684cb023c0498e8883c7023c0498430835f03043bb847f0f8638ac058802504860e341ee825d03f2099448988e5116227bc35f82e32712078c3c582bb0f2e49440d74265a5be1ef20d7c08f03c606bc6ea86111b99078e71a86111c3906be7878095010a024c04881af0c22386c7118df51bca09cc14884ad1b9106be7878095012602447278e2f1bfa38846f6829903c609cc0d580ed115209940d7877d08fa1d640c647c38162009423f82430eee0e34060808f012638ac3de83a311de22fc49882e30d7e0f7412e888f03f20bfc3c58797064218447178dd504e638d23dec47f0eee02c4049809107660aac062c0c50d3641644f7447f8eee030435380b10f8610b41ee847f0f7a0ecc9439291092a19fa3dec3a31276223c2a782470f7910b6058809301224adc21686cb05551f0e06085e50eee02c41da83b30d9623323dec08f0126373c3de8dcb04e237423dec27304ea38523bbc7770f1f27e492292748eef4b7c06080b301621904362c6730cf1031605880b30ce600941218e530c220312320c5e50d8a18cc995930c8a7f097498682428a67153c12a903e88ff092498643dd811e024c93040c187ba0302218c38505110f761ee9240885b1a6c73e43dda2da22b43748361049e00540548083089a008c0e9812707ba214c82786990a4648fc2368f3487bb00540118127011e02447368e6b1ce2184498e86410f521dda198c09301220eb420a40c18182423492041598cae22c2060c0c102b2394211ac0b1016619ca062c0b1016619cc0588025048602547118093018a38a430689e882b3056430889d50c22194c4f44159816200941218e24818b386c3268e28818302c404980911c260304062869b0da60aaa062c42d0862056409980c1071a384c72880b10126024411a869d0d3e1544155908d0c12025404780850126024450089f9132e14cc2988e591bb2380c71984ad07ba19340d58e690c463a0471389c70532031496a4235885a10c40ac81330182384c7288015004a18cc11a86a106621544a148e831c563a9473a8225132e14c470c4235812618cc0608e130162024411a442d8182384c05880950126024423f842d0ae911fe70980c108fe02cc04a80910af61fba23fc0b1012a024c04885770ae610b634c869d0d4218cc11ac23f0555056670986091ca202cc04a8027002a08d40ac8def0862154c431847f0b6e10b46f59453083d10b61ee84ad08a21ef4216447f812a024428391988863384c059847e82b3030470980b302b214fc218847f9d0216d2218c095012246620acc0b3012a008c04881590b6e16e419a857728f6474211ac0c11c2602540498091046a37dc7188de71c66155421842359be2384c06080b10046024c04882350f1e02541958e3a886302c404a8023012602442189429055605440ac8eb30d4215d44d64431812a0244369832b066a474434e85750dca26b211ace510182182423f85530182384c3048e510162008c049809108621f0c86282350f1f0aac0ac86a10d36151a218c3dd095a182401184310a5205641958e81139a38fa11ac317066a08d46fa85551c4d11fe1ee84ad004611fc3e590e90ee210c42948159062e0cd411a8e248183408406040c580c603148ab40c18126024420a929b1c26280472889130d7602540478085012602448f1893b0726374c7218df91c5a12b495388e506ce0b8c0ad8e1703f21e3c7d7940f202e030414891929c2f4a9c049808f1c2e39d41698286a54f0244003529b9c26280494d86d324f14a6e4898e3923c624ea71cc3931c7146b61c491aca4f308fc319869f067149160498091070a0dea8f1c09301220e041bd4e2b812602441c191e29c274b7c9204dcf9b9e384c13b8e2aa48327e432989e09ca7394c3078e20a47f02cc05892df204219ca8f7c4e30dde10342528607050645420a5c11b02960612232c581082e11948fc51c1805e063c9e74223883a088a8ddc5e9042247e28dcc38b04260a128c7c2e7020a0c02891cd37231e36fa404d123101146ae06d9224a34b024405d518f88ae36ea8c6c4370a9907960ef81e505fd43ce35a90f32711462e15a85cca3074e3c37b516b822a313289ac09f051944262ee931aa20f1a9c35286ab022a2e32882c3931f3943560e794248b4b1bac2d284df0ba143361a78da4a1470ccc85f4f9d8d6a348a2d7c5af23090f1e7ce868f0d260f1c05d506981c619fa820c67715f2) (ReplayFast.packedGroup 6 0xc82709c39f1c070bcc8fb4dfd83960b626fcc5f3103137de02f805d02d137d6477862e85b30b641ea4def899e163c8804ded881a181a6f1ced11d9a3abc6f18ec5103e3b226f5d1890885379e00c802902513796014802d2252107a4e1c9c301052d8e5b1810d022a28825b1ca5902162d8a244c4a50af6122424f47bb82e60cda1a6c7bb0699378605481d89bbb08dc8534ddb81f24d1a6ecc1cb215532661a7823b074a32626e9d15528f20dda3f6c2eb0fda50e2671c3891e0533068ee82210c0932f608581652812419257dd08d17d5102637784091fe20c4a577c96503ae3ce2306c60d0a69120624086f095db16048e14a6189fe140ca4b49af85963f9a201caef278e477420193e093434e248359338933b0e2c982831286230bac1a3811f06211d26175834723ed10fe27f91ff1e16147c090811b087e3e1c3a44985935e260c3588ce3216e260c3588ce313421ad45eb930719c21ad44c18bd7135e0ec44ce86b3197a25244d086ad0cae2bec2d782d720ae1cea4c1c6b3135e268485f898316d61ad45e486b1198233c49838cbf0cae2bb24c1c9af134242fc35986b119821ad45e49307197e1ab438383a7183a1c144c289830b520ec405d838d1ba629846ec941718b1376631e8dd5837a18826e9c9af134242fc35986b517921ab43838705130a260c2d483b10176073403f834f1ba6040c0c44dd38d6a1acc4d789a1217e2f241a786ad0e0a26144c185a90e0e0ec405d807f074e30743588cc1047e0e3434283010f1a1eb487e83b8935f26844d7443b8876374611f8630935f1abc4d78dcf99de194c67b4dcd8dc205946e5c74f105526be35786b517c21ac49838cf293431acc35886b50d5e1ab44d089af198a2f8467989b319ee372c35385e5261a4a1c02c823f041a20cc7a74dcb8d5e4cfa6e4c43b256d33c61c582131db5268633389a095ff129425083e7091126960e685d693431ac46718cf10d621acc66089a1134a428c277865522722bfa6e3c02b0036049a6c8c10d02162d7a6a0c4e12015155e08a85569417409c2db4a019cc23ce220ec4ff26a51026204841d0a3a51c24fac57b12171aac48549e988163ac24eec41113b746dc29149d58d2e47b22acc4f70ab127367b9831d1e1926b6842839312bb20b479d87b30cb24e341dc4931871a3cea2e7c2e3122a173a10fc21f024a0c4a477c69f0d2e0ce2466c217261922b625481b50ff5227e07a81908c5703343154343870e0d0a426c2ed109920c61f28442898700e422e84c28ac315840c8462b852e1ce2312c4890af615ba19ac6250c561a8a07dc2f701f60cd441848978c464ff2418d2ad03e20dfa298c72521bd08c600d8082801f0c7430884590a6220c40078230911f118406584a907352206065839a90fb13242254877834e0a543fd43e987d247ca42ec03709850036006822c8987032c03a43f389860fca42bc70328f11cee05d83330e764612429c30d211e0154094482f85a646e23e5c1e904c51f0e7f78bf28f7b12a43b6478f9f0e48323c3c78702160434548478794160454501477d92ee045446f477787b246fa145c0c505151b96372860f0c2236f2372cd910c1a361a327c0530f0d165e891845508c234ba2b9d2150cf1155e27a907f0aad0f7606f90a4865b195c55b40c1865a179433386cb018218b2196c5e50cce4a3c365832d0c5902fe2b983dd017e165c1e186430c763b0498681f90436221c32793711131193e32a937112ed190e44b865512b9190627f93be8b2f11a42b9c5730b2e194c32b88a88b2f02fc2b9863d1326194c4ae45738ae6078e16981e28ae7227c32a89da8a9f08fc13045338d3a1a6446643dd85a60f721bdc095012602441bd837f0dde1a842b9447f89ea043428a447d811e024c73d446989c611f2222c5971d6d10c60118015024d0f0e2c084172951031600a8025018905666a08f6a817f0f0c05f8e8110fa271c0df80a903aa008c00a8e2b11ca049c0858ec4818b0b4c11240bf818a05641e180bf0166009c218844309fe4d4c92044318b0211a4a5441598b02025404784a0818b031421880bf0166009c23f8445078611f44f0856b02b111fe05f84e30166009c222d28f088910c621883c3017e009c4fc8015004a008c952899324e911f604a808f081a127a218c0c51d0202fc2188667065b1b2c2f2862f0d4e02a485b9287261a19dc33c8247065a125412989f503b2061a218c3c3248103161e18e81018a15ec216c0b3012a0244a4640c593f2271c50080b3135a16d44be84f50b0e10b4218897d012a008c00a8093012238ac062837b06fa23940978913071a0b8408a86bb105e193c76b4431811e008c00a809301223c7474981971d9638ac097442d89ea025404786ef094252a426683f920e10f0e05f80b3004e206a155c1c721010a461c08f5682a30b4c33c40c18166009c33390bf0cee13a422140bf9c560302019c0330c8602fc3d4872c818303040a8829101820544155838524e50aae92b80c124e605460a892b905560d940588093012221d41d9837f0d361b920a8c2ab0152074c0a842ab8162024c04886e720b2478c34d86c30555054600a8023024e10b41e1908d02a10f0e036947f078510b600a8023024e023c0488eb687874b7c058808f01222204846897110ae0ecc42e83931cdd03161798f568183))) (q (q (ReplayFast.packedGroup 6 0x1272826d4192839412e28281269cd314147345047a6a61a748fc503b89ee1614898502b822a231a70ace150775405e1a88ebe9fe349644634aff8dde2bfa7d7c4ff0a3e3c2c7d78eea8b87160c2e14fe7810223ea3c1c14d069e483238cc7750f061c627d7c3e528ed3c7627f91ff1e162e441f2851e9e330efc89287ad0d0a4b2a2e1d1410b853c5e38485830b793c4e91c907a9e071fd43d681c71e0641da3b3c767040d3c0e0a185c0826b1b84310882b071a1fe409a4ed7919a304a768c4cd0ad53b2e37785d10bb2160c7654ecd842e0b4c303867f092e389a765c1b702b13b261dd911f22292d9e009801d00ca2d9a761c65318113b06600863d18513646a3b930a8dff1bec08a86fe94a701ac23b8916881f02842078d40816302c47c38a5296cf04bc0c24209841208540174a538daa434c3c74a1d9b22294c08a8a1c80eb113403a4a5d87761eb43d7878d104a476a512ca25021a042c5b34a2594ba04545124d3ba1ca32e223cc1d702563b0423c86531d86287c69d8a3a88f304ac18c847922363b12761c12b253206fc7624ec183ae30dc53b810d1d6f06f47624a7794e6194c53b4eb3948e194c5254ea58ca6314a686ca570ca6296a682cd051a124e0c6864e979702070c5a14c37a4fa30da749c3f9200939fe3a787f902d611842e34e7d8b424cca624cc410ca6312273dc3b91cdb196487c4e698142049a727c6530631390e07792da9c6311e461b81bd14ed380600592c69bb343946584dcd831647d262cd33d19e92f5635a86af17a92e5e3298c74972b1acc3578cc49723046c090802e970b4f348254b7b86be37620f6c6b903d91906354864096cb1a745b24b47968e42da42ec46110b9260e2dd8982843f0e2c10f48bb8b0250da0f7c1ef117520ce368883292471b644914b718af2475a2d7c6cd0b5d2d9628693f0968f4b14a0d40fd802e03f259ac6ab2885248e3578922942b0e049d1488385ea220a292c3e507de14923e5cc5918de162c63244af895e5202391cfe90e4612823b8c7cb04c10f760bd83dc801b1d0c3b8800d22e5158607a8560941715a480d477788a21dda46fc6991c01237626e866908724e1a23cc1bf038628fa1f0ca7d0cae28521d4c63719050c6659a8a0b172a38c45c283a9168e0c645b886b31fe620ac3fc83e122490c665058b951c622e1418c8b3511ba237c5b285830b821fdc41286df0d6211e25b2ce31170a0c6436683a9168e282c5ca8b35251e1c245c8838d0d621b7c415882d0ff21ecc2e3937b07790c667188b85172e2d942c38b7b0af638c45c28a0b172a0c645cb8b650b162dc42c38b7b0a0e338e01f856c971715e401f91d696cb2e5c59a8e31170a1704505903b17292cd61d48b471c62070c5c24a9d9d461e7a511c79b0641282e3718b71209e0ea45a38e31170a1b0c3648b97166a1c062c58e708ae704f46e643a99c860ea45bd8e31170a482c32c8573172e3be441e87f90b0e42ba1d4c3a917161a9c2bd92908ae7482c46f88dd06660b7c87843a99c622e147278b950ae62dc41d48b970b16282c82643a99c9e2e542b98b711c622e141d4928f17224a3441187d30e0216145bd8657153a338c5b29095021a0e8c48f8a228e0338c45c28e4f172a0ea49478b91251a20ac3fc85c1036e41341d1864a8753237446f8657153a0b5473481b70c960ea438187011cf61cea734c5831c622e147278b950ae614ac5b84573a09a15cc36685af11ba237c7369047071239a40db83d1295e1c0c73dc4e7236139b69f285729cd352dc7278b950ae61b347188b850cce2e44946882b0ff217042c193588ae715cc1af88dd11be4134712d4b71c4a20422b9ca231c622e140df82db1c9e2e545cb86af0ae6161c5bd904d1c622e140df8ce310222d94266810d26dd393e82c86c30d8e2dc47188b85172e162c8268e31170a39b437386bb1669282e5cb8e31170a1abc736452ba22e3fca23cce7f17210c662c18b970d5e0c621b1c47922ca11da18cc3191c6214a41b18b85144614ac5ca904f0d922cd40ab813d037e282c770452b9c622e147348b9686c70c645cb8e31170a14ac5ca836323962d1c7388b348a5738c45c2852b1fe50c665b88e4f14463c4c18c8b949ce3070c0ac4e6b8242104c29143199cd62d1c7278a2316e20c6478c8e03869e380a18cce31170a2e5c18c90a09cdf10348f44e03871a380a735ce4f14462dc47188b85172e3acc7354e6da96e204432c84cd25e9393e5b88e4f172e38c45c2905b1cd739a45ca45738b821fcc7fa85729cd34214295c3cb105619642954e4f9c622e145cb8b47038e393c7358b949c9f071c7278e689cd72e5c8468b351e324eda734c1c7210a0f2c41586590ff219ec26685c49cc310348024e59847e4d52729c57f23a5393e15b91249c8725c45ca40539fc6073419987050d1e3f8c272857f23a600fc76184a100a64a72718ce31266538fe08690b29c6313942bf88dd11be38c271dc3f9250d38e62ee86390c3538d604f84829c67094433c4e3185521762158c2b10ee60dda717c115033938b6329931090b30d1c42c811f211d38a608a8c1a9c4f0e141464e25897e0e2488190c701c644ca154c2a90cfd388e1a78345025538862a680f328b90c9609e83249c3b04f465e42b18562090a70dc65315ad38660c988c69c2f161c8544e15a0ea) (ReplayFast.packedGroup 6 0x426c0c0801f00161e343e9802107924f644a686010c0e0c24801869d03f240644508305021e250a010c18107f21ac400f806b00ca00849ec886f08ee057c20884cd1292218481b903d10ce2192010c6b1003e245c055806b004211c40af894903b6071c0d692e288e3002c4a6841712850c2600f800b015601ac03492c703b606be79881ad9e8a18447a8402187f2245c00586df0b9206b40af89470afe139499985d90b06168c0db802112c506b600f80ab00ce01940ed947f0a3506060c081ad035e0c2400f80ab00ce019439e81d325ed06b600f80ab00ce019400e801303a606b21e4c06b00ca11d2184c0030d563ac42c083090de106be31b85dd251a208c3ff83f90bfa195c32981f9001601ac03281af08ee25620d7c4e31126125c1c5933a8303007c03580651eca4f6200fc003069e007a010c821105a3fd43d983bf056e460a00fc021016a019400f8fc10302085c169853e83030084a41945a8043004c00183590792007c01081af08e20894128836503f201ac032909700224b1428c86a908ea060428e91d28a3325ac4bc88c512de18dc879447180d6019476943c980060d6448b806b00ca1f1c23b82b7099a13a433a894901de00443838705071a160c1dc88370f610046077806b00ce004496e8548877b3cc418e8ee0830302ac035806700ca06020d7c511015601ac0338065003a004c1de812f030306bc0c043bd86b2000a12cd3c902ff050c88940218042057e035806528a5008601090091292000c48b81c306ca24440af852a8043402448b894900ce019447c83c90b06060475a81031222008447a91e10b7900860918e428007008403583bd214609640bf80210006102c43043bd84b2000c0bf8861122e01ac0338949077a13fc7218df31dce4c2c59a887f0b0639c442a43bd8dd209640bf887b129221947f9882b0ff21acc48b81c3077a16f20bfc84b02fe008428c806b00ca102c238451989d20082001c25900421ba448b806b00ce0194500800311c221ec420885121d6061c08181b70a3213d427989a9132a16842a44519877601ac03287ad0fa614641fc84e908e12146374800304b221ec425d00927ad2106355806900ce0e3419b8911072627fc8e78383000e040c0c5889f29862654420894910963582420c01d090105fe4f6806500ce061c3558021070601ac032900708ed000e03280210006252403594528007280412c800302fe06dc9eb806700d20cdc1c694bf11be214459a92bb10ca1b3c9ab887e82ff16ec055817f03b63ce20bfc06700d2000c19b838d0b76280448b817f10824aec35683bd279121068e688c8800716ec5b3800302fe440473283bd84b2245c035806900ce01948048edf1e6e3cbc70389d1224905fe03580670a9243ac2c1810324c5000e5b3817f0b76245c12c80ab00d601a403380651082076c42a8edf1e6e3cbc70386b51fde0c749e4882d096606cc3d9800307792d9e0e1891682ff280412c806700ca3fcc27988230fa614540818b67036e05fc8e7885096cf3fcc41187d3206e0fe441587f9004201ac03294d30b8d280603380651402040c0c28b669ccb44049e44b6785fa14449494a53818e03248924a0185fa144400e801313da04b476749ed80ce2d9a12cc06700ca28040ad8e6480433aec055802103a5079e350830e8043019c0348021066e0e340db89170dd24d440058a531f2900860108943036e1ba49a8800b122e23c4804800b1fde079c889934d104640641c689630fa646048e7894502064252010c1b70016008447889ed21d5008601083f900d2019c46f88a12011008648b86e926a2002c035806900ce008419b838d1d7606dc77982591e163e568e6894484b33bcc374802100ce09649a84ef39cca3aea12cc94304b22d9a75dc06700ca3aea12cd4bf00ce01a446f800b25762cd436789450a86258a010c00b00ce0194010894d04b23aee0c38a0127b1096605581d3001623c40db806700ca06144f686e926a21ad448b801d002604bc892806900ca0adc10d825893db040c48b806900ca048c80c90fd2365079e35a86df10461e34034806505c60bfc0f391248043002c2f8802112863aec4a288f1122e019c0328ef3071a27b409e93d920c206140c39019020606dc98b4ef380ce3bcc7ca8069063a3d8a75dc00b11e21ba49a88917016a01ac0348df30766258c1c993091dce254c2c18ebb1069008601080130a22107c7cb51318aee1752529c0691ef117462be85d0922f245c03284e314a5447e1c184eaa22f15f490240ff8a0203fa880c6b30d6a23e26fec35f1bf943ae0328067030943a663e865515a507160e29125019205aa4edc41713b52dd60f8836b05192db69e98b6d16e9437e676858719fd434e986841ea15f0244853889ea15733fc66a8caf134634627a7c38506ed153636a854d26161a847564bd58d662f5225ac57d0a4d0f661ec84b49d5b3ab47a744b580c612d4875433b85d60d1c19d50a78d464296287850d005d03e607c89baa14713a423742c18e12174c8c585d0801b0c741608295001a1e1283fc38b24f53c86807945e970f024c7904b6d970e16545b6507b8b0e161463150758d52458a838c38106ed3fde7f78ff7267136466c8900ea0d7141c2a544ab89564a5a82dc57f09ca416633f84a101ae1c5282bc69b0d3e18ba38ac4a10e2a)) (q (ReplayFast.packedGroup 6 0x49ba70dc2ed06aa255256ccad9190d38662728eca95b3195456c4e07871a06dc3254e01839e211a6f9d2471c32485a2b2c3870ac900760e7801c8b431684835484789ca211a6f2cd1d175d378e3e585870b2a316a6edc653191134763298bb280b704f402d4cc1822a427a65ec1bd19790dd61d183810d9e4a24750837513e51c161af899484b309641c2847104b20e148744259a0ea09622d4c5a90e090f261e48c7e8fc71f8c2ae45ab8d9a16ac3844c65837e3872600c0ad03b12ec60659194973302bc0e94b91836a4382160c6c305824e625c3c4cd07c52d9e11c92b094c3097c12d804d01ba020a500c69d14c1096612c83a30702247412c8a0107460e0416d83d1166b41a40ea4adb9bce0c4a500c2590702435412c83a323c60e0416d83d103a20ccc383870b0d1e400238fcb53108a415229fceff256501962d18064865b06f470e42598a7e4b7c12c8c0b065a439459d432d84b2302c60286ab07061bc42bd8c01065a21546788a3117323fbc38f847e93ff2d44632916b118d096696f82588007000c5c349f1800646922a6c0030a9927b600190ae93d7000c85349d180064292160c003058126fe0018eac9353000c78e4209800608224d2c003172102c600180b0933b000c8c5485980062162029c00300a50aa600182a8932b000c712498f8006430221fc003087d25e6001899c92df000c660496b800637924b1c0031bb51cce001873292bf000ca1d4409800610223f6c0030fd9256600190dc87d3000c1f445938006164a4a9c00322651e3e001878e8e77000c39d4951800647024a6c00323b925260019300928f000c7c8494580064f522e6c0030b990fae00183ea879b000c1e6433380060cca201c00308051e2600187889287000c748491780064972488c00328c923e6001921e91eb000c7c348f1800650fa470c0032859232600193c4918b000c9e748c1800626fa449c003225121fe001914a90f7000c8a448738006481a437c0031eed0b5e00182d68fff000c8d047c78006453239ec00320251476001914e89b7000c80a40bb800602ea217c00309b500be001802e868f000c7f6425984b20d1c2178c7e868f0964217851c84b31aac1c186f10af61ffc3e386cd0e7a0f243ff87c70d9a0e0c35586f10af61cf423886cd07061aac378857b0e7a38ac43787d30ca631d463581c308fe231c7598103239e0d1c5d986b504b121be00186cd075e16bc3fa88231fde4a3443985830b7a02ec16b8c7309ce199c33e473d98fe31c463381c310de160c2de8f130fee062c412909d0e7921ce94792e7176121be94792e718f62ebc35882588f8f1f1c21787c71a961f1c1e487ff07061aac378857b0f8e20dc3fb865318ea070ca028c6a909741bca0247c78ffe1f1c35583830de215ec42547ffa5be1ffc6028861167604544378bff212a1f643ca906517321b3c97391870b461c14196486f8006218427286cd0b5e169c1d78fe3233a00fc808486580062192433ca8f21ea2b323ffc861085e000c4a88c7f0ffe291c43087c710cb169c85f833309de2692430c6ab223d1ffe71f81bd18ba169c8c092e7071a1ffa0a2c14525652156176835912a9214617983ad0f05212e63f8c0518ba31c463381c3108350143fb88378d66468a3ffd113175d1f1e63f8c5d108a42ca39ecfef175d1c160018e8109ca0b5c33e8e35066517f68468bae8a7f3a94627451da1ca2d4a28cc47121d1120638a8481014512ce2bf84e52666176424180d5253a1c54240c01b203511c632b8e1a885f194c18c90e5190d06be1aa8387059e084c0d74011838e133400843c98ca6321a184c0030d9e4a848a78704835f41fc131817707a906067e18fb70aaa3c8a0afcbb727662b6a096c359203903be081884c816f000c2d18e79058201a2055c11900cd01a62d1870480cf000ca274065a6b21a3c1c0931f031e120200ec35f07a5004e2d185d2802341f42e3400b880a5102001c00312e2000c16d800b000601a4032835f04c1002e00580ef02be02ac0ea80b71c864a4c009801d025a3b9c00894c300ca01a40018067241634746f1400b80d20194130800b26a103be001806900ca0d54130400b8006002c1af834906aa4f644789255118103a62c18fe4816b15e48f2406b877612a40688295036a1cd2010c2e30d760e4c99c88391076124c3c6879b221e0c8a00fc1c70a55003e0e385c48007008400f800b122e02ac035806700ca000c96292df12a621cc4f5847702be13344a481db038e51fc2e387f723c220944b78ff31be6263a001c021003e000c005806b00ca02d4007896313e221fc23a847702be521c33a848b01dd003e010800b001e057c9a8895300d201ac31886590016245c7fb8f3b01d223c2007c021003e002c055806b00d2019c03281db29824d449ec8e0112a618c49718f511dc2383c7a2865907963cec259800e81df007c05581db129200840058917038e01ac03292e31c1e3d147a48f33095a10ba05ac00b2042254c0af80ee8043007c001800b00424b7c82786c7016a258c0af835b016d02d605a802125be413c36483b30d8e007c001800b122e01ac034806701de057c9ec88f1128a0e4c09e8ee51dee184477d40218042002c4af815f030106b617193b08303007c05581db1292245c035806910f6071c0d740efa09e0d6c07740218d62) (q (ReplayFast.packedGroup 6 0x485c1c68cbf05e63bf47b4921326ba10640b8463fa10a20ac3a786af047e08cc31f863d172d18fe11f8a730216172c0de8a5d02ca0b841c68ee48467421441087db1fea1abc9ab81ed0b160e34119446b80fa11e4235851799ae18f463144799a0218f463c446b80f601f47f9882b0d6608240e38f37190210860858e7e87b3315c31e8cb084132a0431e8a4e80fb082403d807d210a20b43d983d9071a3cec1dc8659056e138c33d43d9a10a20ac3a786af089a08fc0eb83d90842298c21dc10b0b9606f40b282e11dc91086842882d0f6620ac3a788230f1a1abc304831712fe0eec1cb84211e6e194c53444218c7e2994403810b231e1cfc0a3816487b3421441087db1fea1abc01886d3047e3bfc1ec843b0d5229dc21082f31ed21a8c4cc8e8a88431abc3ed823f1ba2415c2108f69026614e434585ca8877388c52a810b1d6d0f6611f81ed0b1608ce32c8dd120ae10847b481330a7501f603d807d071a259452e83bb0f5e20947f9810b14d501f6a15807b047e02fc119806d00fa23d47b4813312ca10ec1ec8ff310561d3c0b48653151108ce119807b12ca10ec1ec86a9047e1b4c3598ff3224a208c41082b70f1a1f6c12e8eff03f20bfc34582e11ed21a8c09989990a7210847458dd0887734045408cd71dce1acc085930287b3194c66f423380623592104c07b0412421441687b30f520e3443d8f3b0772196415b8dd108d619ea104caef00f701ec11982090c7a3b0a104c34f047e1b4c77b8031017e304c3548a0114a60b4c12d8f25041108de606863d188108ce1a780810a9e0b4c0c4ce2d14a503f62808ef280f73004394838d069e08fc040854f04be0adc16e81f907721eb43c6830502060622018c23f0da602fc288807b00620d2416d89951d72153c0258067044a0bac1c3833d01fa214a033c02905ea51f2018c0bf168e00c411b83d900ce0d14a1e823287b308dc018807b0876421441187d307b218f451892b317fd0f661ec8a3a887710ec6204237806208dc03383450632194c119cb8f17022d4c5b79085089e20aa033c031047e019c75d863d046508de018807b047e1b4c11b9085105a1ecc23c838d1cf63cea23cc2370ce211e487a8cc688f31444770908510564d0c2278a46846f1cb49a18a80806302fc0188667216e0ec4a0b82368877290428b8c24806300c403d8479068a393c11f86d3017e19c41c683ab0e5a3cec32c941708763742396d3431dde29aa338cf1d11f511e6033807b0a2211e203dc23f0da602fc1a78ef70e5219c41d282db0a9e01fc03d80bb0e6622da338c0bf168e1cb470f8729069e08fc338863d1d7626ec6018bff11de303275dcb5116b623bc5a64729869e08fc36980bf0e5249e482b84c90cd602ec735c98f00fe153a338c72d1c3e0d3c11f8671180208ca70fc34f047e1b4c77b80bf1da530061a78efd13770d3c6d1823f0da63bdc05f838d10f601ec399949723a20bcc8c448fba6863bbc32b8a0c90f708fc2a7825f056e07e476f47a9847e1b4ca348153066d1cb6288942b047e1b4c05f834f01023bdc2a7825f05ba23844dd818983b2062221dc439017500c6018843b0a7f0d14033443b83ae144409592991d8a3bec74b4031a85608fc36980bf02b60d3c0408ef71d7600c21ecc53f183d00c6304844d017e00c45398a6510e228ec7f986b309e6208c41087d30fb640dc5a38a810876162c75a8395072e14d449683d880631824226863f0f521cb440390d1047e02fc1a780811f36153c12f82b705ba07e411b8671006208ce5c78b8111de2dba018c081069e50ac226823f0da6182418b8edf071a08cc3948e1f006223d2338cc33183e23bc62042378ce202ea0a5c4ff017e0d3c0408f0b029639ac47d8437086600bc600887b046e0982769c6ab05d60c443998ed29e2713dc3698f130b2a1a7c799472b840207fc14a872a9e8b043c1aec6df26ce499c41185f90d160d7228bc4f3021e1acc7f988230fa6145c9b34eef9fe6208c3e98eee8a8717d42a14f37821617dc9b348ef89e6162c36988ee9ddf17d481b48ef9e661a7c477833d071a04cc7774f338d5e1b4c8e8862f0842196429a911125e53cc62c5801e8a2f17e428b4f2f89523f12217c34f010223ec0e6842f04763de2217c0bf085e02ec21b906292a707344a94f23823a00ba05bc577016d3c76179834113324ab2789c59509ee0ce419e838d02663bd277fc6d309e21a7435091d10682108409985389df7144417e929920a93bde17b949e9beb1b4c9ab8eb50cb20e346fa4ef38d5204c48b04ee79fe620ac3a786b3285608fc05f81c7224a0adc12e806d00fa05a447a8ee582663da2770ca652686324276fcfeb0771294ea108ac088772a049ab8f3b14ca196421d477f8386449436f8e3d105620b452980790ff21ecc39285c70b7a41b414a88ac80cf407410c8cf107061aac17980bf0da608fc19e80fd00ce1ccc8c491d08ce310e43388dd086870bac1a1877f01e60cf2769d1d12312525a765c2370416097a188c21906213aee470825e9d6b162c1e5477f91c21dfa759c1c31d5b162c2954ea1995643945c44e91a6724754a264e6586aa473c176902f0416086470d86ab12c6257c08e81191c850f364b193be85b338ac1c08355079a074416c4e4385da0e0481783551c6b086481a91cf1c4b03d40944e1d86be) (ReplayFast.packedGroup 6 0x5ac1f488fb0266117c77642b990f600c461d81c70fd24214415842111f5052e354814b1dd63c2c910947680f3017401882f31a261abc67d887b187602fc65590e517120d1480e91cf070633c410c820b02061f9c5888ce913a20ae403c90cb19a10ae661d86af139e1fa453d81c7210a478489293c91056171c15d82b90b22163c73f873480f31b5435588590e9246241c681c32822484202ec0310c6e11cc4dd80310c6e01742398079150a0e648bb89231e6d01e603c8a8488e718dc018887b0e4a017453a8399116e32944ca8c3514ea1abc36f882b0e9e45dc0de810b02d6138c8ad840b00da130423948b78c6e00c43578f4513291c9602e83990c7a18dc0188725116e1fa447d91771d66299a45bc7e911f629648728a2119e222da392c05d0c6e21ec0188a3d12621abc79b4079996a4d0c4dd405d873218dc018843700ba336c77782a1196901760188399086e18dc02e8cc900f23294150c4e3081647a203cd0f5132901761cc8a010d5e00c421b8081069e056c31e8637131a162c0ad87e91fe63ad471e90b1105624b4150805d00f20e5c3fc8725127a1fea4c6c7e9131a1dfa295c1c30a5510de179834f01023e6c05f91f70eee418c21b873f1ff2505a500c87b006218dc3298c4293772e4c6788657163926565c18cf10cae2c22498c657168a33c45614399806218dc31e887b180e31cc642893107322922498d08510561fe401886370c7a31cc43d8c071262317c4aec58b0b7924c6179834f006218dc31e8c7323ee0e3485885830b0e3e2c63448fb838e4214415874f1bee20b43d987f90d5e16f42e39125077616442c780d1072a1cd21ccd085105a1ecc41587f9038e1abc2de86570b8e44941dd858f072a0e62477c2d70cfd23ae1c0839f286121ee43d801d803a0e9416d80bf0cfe482c25f84ee803b21ec05f834905b619e433f83d3003a12fc07184e901760acca2a48b78cae284a43dd20b10f60b6c33f80bf06920b6c4ce838107a921ee3dd834905b62cd41e948079532439457147bba4160b6c3dd867f074a0d2c05f84bf01762dec06f913a8f770b6c1a583d3100e3e6c15987ba900f02fc33f85cd07a51ea6640863b1a2518b633484410c591dde26e84ed017505060a081ec89f70fe481b4141a12a13cc81b84fb0a6a14dc0a090250eed1cfe1d580ba8e5b0bac195815301e60c3a395c1251e451ca62c086710a42147c20289a48ce316042818347134a106429344ef89de02ea2dcd13f01ae120a29fcee90a41145e05f84e505534ccc154884686872ff431e8c12806308fc018807b068511ae357858720790d7605f8066868718c422080bf046f263c33c423381760516277867e80fb19ec7fe825c80f702fc334866b00cf02ec4c790f0809750f45a1403180fa012c03d8067028a14fc3968ff310421f6c31f8031047e0d0c357872d0da619643358f3b071a3bfc1798f1d1ed226645c2837f0dda3d7a0a2c07d009600c4033834300fa01ec0338e1f0c7e11ac394407b8096019c0a2807b00fa08dc018823f0da60d7484288210a2e16e432c905704664b9426f8b9922623b022dcd08510421f6c7fa807b0d5e1b4c79d9285071a3b0477f85770ada15bc7f489992965145e11f85830796196431884c704650d760258067028a01ec03e823705fa00c411f834f1e263b042bb8b6506ba18c41198fe9098e15b21aec6690e520d3c11f80bf0aee2d946718e6b0e790516033807d009600c411f814506ba145c32c8343868608ca28bc3cb0877160c999435d8412145c08581bd14ba0e343598ff31b9610ea1a1c4df0ced08ce11f86d320ae18bc31886911bd50516600806780ce01f40258031277214fc9d24067868601f40258031277208fc11980670b72051435790e518262ae451981ff11d5051660d8a41184a31045648e2903fe05121a1c07d009600c411f823300ce13a41ae838d06862574842435d8ce21abc11f823300fa012c0188067210a20ac3a785b90e7e1cac21d835d14c91cfe03e804b0062019c11f82330ce216e4842882b0e9e1abc87a872b88763432338c23f046601f4025803100ce0d0e22685b90ce20d0a2dcc4e90ba246d42dc46719fe620ac3a786b30a9e0d7452f81bd0216449452e816b0e564d9a1aec11506b9153e5408e3f19610d0e5359343192d08ce33484390c61019e274949d017e0d3c394808120c6153c21c82dd10de45ec0c3404b847e1b4c05f834905b6265475c854f009608cc1a1806723565144112434386920b6c2a78eb9009608fc36980bf1dee1ca403f8733074a22dc05d423380960d2411f86d3285602041a18067044901f611f86d3017e199c94790b7076218bc31885eb098e110ca0b80ba806308fc018807d0f5219c429f872d04661cfa338c6710c7d1ea603e8031047e0d3c70f863f0e5a37d439fcb510c7a2e02396cb4d0c7a2dba31fcb5b0c7a2e3a03ec03100fa14fc7e7407d806201f429f83190ca62dba235c659126101f603e803108d618fc7278671868a2bba31fc53f171d11aea1586d3047e02fc1a78ef70102097c4709313063101ee60f863d17fd00c6018807b02e3307c3298c2080f701ec0188c3700fb08fc119407b989200c603d803100fa11ac31f8171198e18f462d41718d5e05c431e8f37148905c6842882d0f6620ac3fc82fd047e324453281c720ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d263a4863b14b2288487a8a668e93286c52290f514850db605f81d88307407400f860328ce01fc34f869d030614ac095810106da0dcc2478ecf0c1b1e1c32a911c8b3f526c1a482db241619fc25f84e701063e6c339454d9c7a3b3c0b18f388a57105c8db9352850f11cc00f80bf278e526c2a6814f03b300bc4a68185880e18020c1c0bf01f3181c203889280ff007c05f87f7080e106c9e3834f005e05243dd80f9030a060c03f81d881f30a1c07c82530cfe007c3fb841b080e02fc9e3802f02920d3c14380f904920cdc03f84d90e7d03e600f87f7083602fc20387bb278e00bc0a4834f030e03e4429867e81f3007c14387490efe0d3c3fb841b080e02fc9e3802f0292061c239945711ea0fac4fd80f902061eec0fc8923099a122c8ac919910b21834631852b18ae2d6c2cf8c7890b3248c7ef936716d90a1e00f87f70836101c05f93c7005e05241a788f507d61d2423986030f461a5ca338ef710b201fc126828703b2060a143c77f020619fc1c6849716ea0a1c744887b0c76219c565487b96122c7457289a315e52166131818710a70b740ec460da10a208c3e983f9099a122c8cc85b30a36323c7ef903d0c1921264c880bf106f52dc408899d23591fde00f80bf0c0e180434b93e1069e253477b823b048a1f9e2c7867e8eff02fc3b4d495082e276c30085e913491d2600f8473029a153635380bf0e761804203841b278e1c942a6473b8bce3642392cfff254619da306c9ff1899163e27384d9017514ae622863b181911ce2398421003d13b605781d888e7007c943930d00b202fc20388f500b2179435380bf041a26fa210d2870bca101ca4b439b931e44fa1ccc2b7227d0b46274906323d240cc8b240e7987618ec60240b1a3b21394469905a803f145c00f40318c7a0b4200fc01f01ce00c40588cfb0c7609641cc847309c616048ad840b1326130468184a4838b196495040b1803e039c1cd80b109da071412c86b1084113b6367803109d902c600f80e70736071412c86cf017e16bc4c780b0838b1b3c018863b038a13b666884c39fe620ac41687f90f6601721cdc87b01ce007c0188c3b0c760e6c12c4473838a007a1ccc01f073218ec12c8437817e4fb4213c98f22a110860e19125056e45421cdcc3d13264d121ccc0e700623a84678833f9622195468741c5935e02fc0a1c5af00cd039e00f863d04b218dc018899300f102c605f867f135e13b439d40798cae194c58c405d8b7a050c836401f80ba02c468080790c7631c443d8c33137226d400f80e714e606f48bb8cc71fe620b43d982f307760e340e28b81068a33c48e78e9f023a07c419f41c5837a3fcc41687b307760e5c1ca882b0e9e20843ed88230f1a1ac408585cb231e05ac0e293671e221a2c01b91fb0736109c2cc85348297263c12e40e780ba02c403c863b18e20a8400f40b180f21ac431d805d10f602c462089e513c6039c540806b8dbe20b43d9882b0ff2071c85485c700d64492073c05d0162278c4f2887b188201e431d8c810d62056c1a780e681630e64058807900ba052c358863b0dbe208c3af8421235223ea210ceb314c9052e00f80b1073201e431d805d22ee052a1ccc0b1003e01e431d805d10f6301451d81bf22ee3ab460f414b929e23ec52340b1806221ec00f82f302960d3c058807900ba1ac431d8eb302b6262c4c48c5d01cf02043bf40b1803e01e402e887b0c760a84602401f80ba007c0588cc7194643d45c08cf10ed1007e058805d01ce007c2a78cd6803f039c02e80b1086e007c52b8f311921007e02e80790162039c21b863b084211cc2c58399003e287a1ccc345073111ce4c588fb14c910de43d8a3b1826307c1f4c58b24ee41bc85440e780ba02c40738cb100ba01e431d8c810102335c43d8c4105e60d3c87a8b8f239e0e0c6788ecb106e040c3b08d6103160ab2073c05d016201e41f480e71d6632420a0c007239e062c91140e7869e056c03c86b100ba21ec18b90e501ce162c1cc8e970b7a279c3fa87f70fe60e5c3e987df1fea0502073c05d16de33c407343e9869e21ec6098c1f073243945a1439989e6162c35891cf020620dc84a883b0fa207b43ed860c8573195468b40e795e2195466940b180f218ec02e8031017e0bcc0738d0118e2328c21b8a7305722e043558345203a473c1c18cf10432082c0818853137e21240588ce085734d0c65140e785720bcc03c86b10c76017405f80e719022a0465893430dbe2e3c41186ab068a40741c18cf10fa60864105885308fe26fc0588cee81cf0e6415c80790d6218ec02e842107d20bcc294831708e6071c36f93c9104620ac2c887d30e9e1fe42e3852b068a473c1c1810310a605940b5851b01ce051c86484c28a57235447d447385e602fc5238a1f0d560d1480e838319e21f9c10c820b10a629bc05889be88433bec1f4c96d11f6295a1ccc2b905e601e431d805d10f602fc6028c41182643945a186ab068a40741c18cf10432082c3f389bf1852214c058c2f30daa02fc015818f029e02c41be833d0eee410c9c242b980f218ec02e8031086e0ae45a98cf121d10ae662782fd0e3d01e602e80311a2633ec43d807919a2162c2958c3a80f301e4354805d00620bcc6898cfb10f630ec3f480bf0daa052c53d81c7057242145c4882b068a40748e7874f0416040c08e81d702ca) (ReplayFast.packedGroup 6 0x1ad436f88211fea036412c8c8118e2301499b8c5c8a3b012c2c0801d057206e41e6838504b21aa405f86d109fe147c290853f080a2304464846e81b3194c2fb80d8837306e428e42d985da0e0416d856506aa0b642cf88f90a8719a433d451d85721462267cfef105a1ecc41587f90d6a41b40e1838f0722449423cc5c709a2133c87042b985720e1483a804a88df03d44e9444f86ce011c13143d989fe160400589a523fd0ae615c81b98bca06e402542b987b221841ec83cd017e2d1c237863d003a15342278a5326d24d3415c446fa0ce012a1ecc517079a11bc31e801d0a9a0f64227cac1160e4d3c58b43d9803a18f42a683d9089e2d0c74b934d0c7d113e13c8ed887b3007431e854d0d6a0f64620932108f10f6635a86df105a1ecca268a52879b48ec0254357825639ca0d7cb691db22f1a03dcb9b177a25745dc404b80964f1c986928706ae01ec0d74357817e4c3494380590bca1a9c368818512910d0e32a8318835f19e412281ae866b314c32a8aca835f19dc4e4863081f72a9c32a8bc281b33b6418c404b88de00740258bd5066a0d5c06c8c81175e0f3460285d70dbd03661ab8335009600740d780d9177e0f642a1834281b3012c19a835701b2335c2a790e510aa18fa06cc04b066a0d5c0d7851d04de00745ea82d30dbe20844158ff501b2113c07d913f1865036660f898913160364669451d803a2f341698ff31056113c104d13f17c506be1e682bf035e08221abc63d066a00741ab8d1d0a3a0f645fe854385a603ea28ec63d1bb6012c2a1863d1a950d5e31e833500960d5c752863d079a318c6448e1b09e6177c9c08b5a86af18f400e83cd176d0cd62d383350a3a4c645298ff71fde196441687b30b990cd61ab8e43066a0d5e2d3804b003a2f542a693a50dbe208c3c688d9283d082600e8cd707b218fc10485cf17e50cd605f856505b6057e1ab86690cf1012e237804a81b33fdc7b5865f01b1012e2a8804b0d56057c1c286d1003a02fc10982d3051a011c12e823905da21340278963066a3882314c0e313e1175e41687b31fee19642e6d0f9289915460af8855009503667f7882d0f663fdc25b934d289a06a4877404b809603641ec863f0412173400e855117e5173600e863d176e154635a82e324d10366025815f0b9a03642a886af14ae205c5b0455181b20b4c1e6862d168603ee8968ff681b3007416986af070a1b4436c80bf166228ac5df810f22324d9c5ec81f90a0e0a141468267008e098c12e836701f652dc408864b0cd218a406c917b0f8e1542025c04b07b2439431f42bf817e1c12025c5cd02be175c842882d0f6620843cb8ff510461e340ad826f0a52012c7b58ff7096e4d34a2681a9019a0a5c15f87850e86199446a88d121c1199683294812405012e0af85cd079a175c609804b0c5b4214411878d11b1175e00e85d5966243945df43cd870a0f322e6c15f070a09bc304801d0c7a0f348428821105a3fd43d98d1d0b9a3fdc7b584b7269a51340668297057e1e043da86530cc9173684288230f1a0d0c46c804a879b02fca5b881110920b5433580fb0b9a0f420afc15f0b4e4c620afc3cd02be02fc2d38e65003a15342ea8ac126b628422eac01d0a9a195461e935b14f9167e056823d28a90f360af80bf0799147600e854c879b0d6435582ed203a473c105821902321ccc1e6415f8a3a18fc98c801d0c7a057a28ec51d0c1217542d3859e8bab0e343e78f3a8b4f18f4238451d8baa147423885a68bab14742ea459fa74a0074357854d05c6499c529859f269a0e4c0ae924c8bab18f42d3d3a5003a153417186af2532499a28ec15b0c1200742d3851d08e22d4c2cf8bae8b4f056c304801d0c7a14742a693a50b3f421441087971fea208c3c6852905c63b641808a5326723dac9019039036652043a292aa8a9b2abc32a8bee8a3b0d7c05f82db0cfe19e44a383d286af0e1c1ab8911039623c2220c669088218c2277c7770cfd0c2633f87c707a5007600e83090cda0ec41ae4473959618ec572446f817e2d1a07bc0f702510c2605f8677061219e2124c50b04910ec61d8866f254111162d385d4885f3fd40f643cfa78e087401742d1a06211ba120c3cf0ba614742ec407f8bce17a4395401f909a3894003401d803e01fc120909705ba13a49bf80bf15f21114168801d0fc2132c0e985d685a310bc168444585ba237405d44158e7e105217bcc830caa2b52120c01f1d9a007c03f80b10da64a1c2f2823f080e472498682410cfe0a0c94380590daa179431686a7017e245c8cb905a8483179412086d50c5a02fc277407f80fe0bdc00f43c5929a180219bc87d0ced0906369866b048218ba17bc40d264e24bc6f684e30bce4014143d49b050e127c9978488850f028c1418f5484931b54a524183837a070c53a410198a243945aa40fb871a0f148968f3a80ff11cc00f807f050e14aca4d859f03ae03ec1a28e230e92040497b8999065e092412e82170cfe139c0c1424985ba0b4c0c1c0a30889040612a8083049e095c3038ff900f903ee2398287003e4f1ca4d836d00fe14ac2cf81d7020203cc07d821b0e9215349128253291503ee00f93c729360db430380fb14c1040600f93c729360db417b807f08e614ac2cf81d7050e060c10d821702561d246ef804704a6092419b88df02020dcc7678e990f0d)) (q (ReplayFast.packedGroup 6 0x4f4188c1571e19010e00f8043173a19a45cd8a27275a0af636d882304071f4c93b404386224eb400f86db10461f4c33486d91f4e0d9c021900307f23b340ab8f0d0e9204f481b8a328087007c33493ad0db6208c3e9863b00860fe43298c1f206e304a021c6d9003e3efc7d38367275a1b6c41487f10c3a062417e826f04260b4c4178f5b1f1e1dcc02182bd1ee61e1411482028e3f06f432a8a048cbb2d0c61d85e10e3d18762f0865d0c391dc61a3826925611d2632a8aba8e8b13c429041dd8632077439dced921861cce0fc872d82061192334c01f0cd21b641b38fa68e3f208c3c6882121164c6a334c66900ff086c8fc83c300fe11922b9c1bd0ae519a633487058e0a075c00f8653067a3d42382c1d7003e38c47a846698706236a332c6a90c7f15f48e9463b8ca630ea31bc38b11b518b622383ef0a3d15ce077857281570bb4055433f80460cfa2d4c5e50e7515462d185a8804b00942a845eb89ca402a060c0c1168d177e12c8c80830b179c0c245d78a0622ea2e7c0f1124d10fe354843e8b9b478c3c445a78d561fb2255c297095515963608eaa800b11640024551803225aa2a1c0cd10ed0dee1bd8950878f038c1e3447d9e7e25ba237ce310ca60cf69b48d6b186d0ce60df8ba083bb007c0ee86e086230494175c6d906ce007c7d342d9870a48b211cc10302d5057e00f8ca71786296c0e38572824b057c42a815f0426213470d82ed19e20e2c09282d304720a3405081f788de04a2092c15f042621341768e2b07164a0c09283a90e6607dc005872a847311f45a3415fa4d6057c18882eb0da60d1411f8339067a38ac2a8415f84720d6416c83871c560b6c0af910285b308e41ac8e2b05da02ac16c82ef0cd60b2c33c42d98bd6006c015802d0a850aa62728e81055108e62b2838706aa38ac16d9451203a082c17690351c8603fc59a82d9047222822b2c56523b23a0489f8669131d0c9e1938bdc8acb007c0eb81891ea2070c0de8a7686230d1480e8e2b07060d14847820b05d61b4c11f8ef706221aac39989ed055915461c1901d0e5a0bac3698345047e0cf4355814f284623822a7cdd51421153609e8d7120b9150e1c182ed203a40d471586ab0d9627ac0c845179c6a4072209cc93027a296a11cc41308021cac1a3896683ef08e40fb448f8cb63fda244c155123214144b344378dbe449441182b70ebe4ed414640ab86b20e0c05591ce83ef09a40fb43a987520d1a206c103016910261c482cf1c39100e1c289d287672a04515839314750ea61348b6680f31044303401f80f20b4c33f84e3003d0db650589d286bb0b4c4668217200a123c1ae8773102211b412e435d9e521dcc142433f870a00ac00b894504ce02ea143c3670ee101e603c8437003d087e1998e8e83a3138c6f6840d125e454414185e70911036635880d880f3074400f821f050e01e431b931880f301e4689421f803e074414384e3067e007410f428789c602fc2018ded081a00ac143433fa85e007a19ac2db04c609840f482b30cf1087e19a818883a3087c93580bf168e145c0e84335935a0bc20e8c1d1043e007c00e8335067e0d641c182ed05e2138c7f7949d104620b43af87b3135a25941dd838d06ee0de48d7818b26c6213219fc1d103110cd605f82ed070640748e782ef206a03d4335823d27a22382178c2f1155e194c55942f18caa195c5f742ef87660bb41c1901d235e0dda0e8c21f003e0e1ca28835505b60bbc72181d11f260752177c2db017e02046fe8261047a1ddc2a180ba85a30bbc56d421f803e4c9c10f42bf8cf23d8433f899d07a90ae62c1815883a30b6c05f84e9222e527433d81d10571087e00f803103734ea47c64101954e195c5df404b8da23722018c4e30816456c8da82d0803f012c0188101003e02c48ec866f0cda0d7200fc0310372007c0258101017e0bdc358821b0c061a7c85c83eb043e195444a889115a228240358ab6843f256c4ab8c75181201ac52541b9803e012c01881010a31007e0258031003e040600e80e7871620bc10982d30ee60a3412e825b06b2011a06cc6b30d6a2f3a00fc01f00620cd410d80bf292a4f1c3959493068e1024290401f8a2e087c19a863b0062012c05f949b04364f1c1b682f107d642e41e6818322260e3400f40318062012c06c8b550c6e0afc5a940d983723b340dc803101b2012c00e84731bca04042c0923b01cd040602583a918f9039e12c81010c6e1ea463880e70cb63ad462e8f59246d06e60dc82bf8a5603620dcc5190063012c018863d0c762e24766863b037100c619f847300963b34137863b0fd218f400e89cf17da00c435a82e30b96133c15f433f81b20cd4a4993c7017e0d1c9a980d8866b18ec31e804b067d04063298c7a81b30cd406c804b0202314431b8ecd189d040619a80d90096040431b8ecd0e3d14fe08a856288e70b4c89f42bf94f60afc07340d9866a012c76680d8866b11cc5ab847321ca0cd2239c63b009606e431d804b21ca11cc32a8cb2843f18ec025801d043d14765d9865515490f3662186551585087e5fa8655156106e618c86551535036631d863d1d41012e06c81b900960bb410f838b0d5202fc42a82d3105e084c14682692506011c1a3873304ba1a8c313867881b306e446680d8857319a405d40d9803a012c15c81b91bca0f341c288db0a3a) (ReplayFast.packedGroup 6 0x1ad436e88230f1a077203bc3eb0436217a01ac1e5006a1ad400f86db105220843f887db00ee01fc13187490caa2ae455b88e700e60fe494383cc84c73b3403b422f86b241fa0f2c0770406010a03bc035008621549a24035806a010c00f8077045e1ad436d88210fb620a43f888230fa6079459f8b3b167a40dc03983f9250e2d120f2c5f10d6a1b6c41088290fe2208c3c69065271207e40208655261a23640828bfd181e246c60a85e1084a079498d422f80ee1cec32a8417200a2a320f2c61f09f248d40f2876680ef01dc0ad8fa3003e1ad436d88230f1a062483288210b023fd43298c37183e3014082822f12560b4c5a38c4103da162c11cc659212240f2117c9290d6a1b6c411878d2712419402088290fe21f144108c3b0cba1784212931b07f2187c27c8463045e48d42688530806b010c01a820389c639ba03bc0771f4500d6021801f0312080c01a40778ca64394609403584de11340ad808105a63b747318f8f006a01dc06482c484230be4134889f06f9080e08186b5003e049636e88230f1a04920eec103024b194c8328b4281df0d1c350877104d2089c9a58f4e81b3194c50f406d84221812035d01b007d010e00f804301b22e9c51786e1105a1ecc0358ecd156606f41df82b705d6086c89f8ba7145e06f40eb82791e5901ae02182f1003e010c06c8ba7145e1b8441687b310561fe4484890d04de0e140de8dd5077e01b4355812517ea1ac403584eb17cd01ae14a81bd0b7a01ac0da847880db03640218ba7145e007c0de82d30dc220ac3a786d906ce0c6408580e502d607e4036826281b3077406c84e51d02416c89f91d915f20b7426280ba81b3036443081dc81b31b641c281dd0086007c37088230f1a03bc9dc80d883bb010c00f81d703ba3d4438f8339144d077600f86e100860774766826f003e20ac41687f90f66194c23788ff120228ac5f185c11baa171c0da8f2f077d077676692be81df07e410b8653166225cc51540b1a08a4daa021c0ef10c2010c05881dd01de007c35a86db105a1ecc71881d707760e3474f800703e252141de41df83ae3d420eec0ef0086007c35a80b10db6208c3e98a3f158a077460b810d0a360fe432b90031879077602180ef00fe0622077c043003e1ad405886db10461e3418c906503ba446a021c0b100860e1407782eb0d56077c2758213070a0b4c1469257003e1ad436d882d0f6638c49a683bb071a080c65c8a89021a10da101c09f043d077e35a80b101de0bac31b8e3104260e1410140ef803e1ad405886db10461f4c3c68a3f24be0c640778c1708fe27d461640ef870a0b4c0588a3f003e1ad436d88230f1a497c18c8213051a025c3af86371c6203bc0d140b185d6077c10d86070c060494766801f0086179c31d872504723a0405884e50afe44fc8c085af10de111211cc6970d3a075c7108edd0b523d44a4281931e55077e11c81df0ca64ea4092837103be08e432993a90d56007c35a80430d9a062432a8a110a9e490c1c68afd1d1e0e0c176850726ed0dc60c486551622123c58b431b836e3f8a11cc239024a0af64c980e68473194c7f788230fa61e340ef85110db20d9c095929920ca231c6af8b77040b15ec8e941df8cd23e3433482eb03be194c109838b0d6a295c0de8203909a040c21b41df8cd249fa0afd29920c90366169844f0519010e334804301b22f0c5178e3f17a10366175812501b2010c334801f0db6208c3e9815f03be324c534810d0a360fe480141df85d6057c10d80430cd2077c9fa88e683bf086c00f8a5b0ae6305a0afc04302be1244021815f07c2007c175812501b21b6c334882302be080c7c6415f85d6084c09280d9008619a400f86db10461f4c0af81df040a318466983fb01de146a102c66900860bac092815f03be007c06c86db10461f4c1028a4b225e29f2102c66900860bac092815f03be007c06c82bc83bf007c06c86db10421f6c3cb88290fe232b452d8c9318a632cc20984251c72153429d86590dea0e342c1870b1971057e334804305d6049400f80d90db6077c0af801f01b21b6c415874f1046084c1c582d3105e4ee43b9825d1ee601b40ab8f0d06360c747d8820506e229a46658313038e08e2102c4f3027a206454185dd14f9057e1098c93109a040c9dc815e83bf208c3e98c17147e49dc61040438cd2010c10282eb024a1c740ef801f01b21b6c41187d320060fe4a2b8fcd0a3a1dbc32a903715511dbe5dc842517811c7600f82eb024a036436d8823040a19a43e984fb0ca628ac93b8bcc89f7194c5df407389e61ad40394205840a3fbc41187d305d6077c27d900307f2195481b851b021a283227dc1df040a3fbc41187d30ca61954508927715e108b62128986840b0bac09286690086007c0ef82052006515c7e6865515962b742128ae4840b19a47c681df85d604940738043803e010c175812503be18ec17841df85fa09bc10982d3105e1dcc7ad8f731f1e077c149822d0ede1c743298204808713ec02186530caa29947308a0c80870bac021863b843637b2021c2eb008613ec35a844d0ca6262c4c4806b10c2331a27dc0430cd20bac31d8fef10461f4c3c284fb1fde208c3e98653212a040c32a884d042628423c2c4e3135a297c9f6899303a23e3227dc4fb20051dfe32a8a0280e7178403984250c3e0c6c4c3463b803e))) (q (q (ReplayFast.packedGroup 6 0x1d7c02980350086001c67e81c307760e341ac8140800f1ad400f86dd105a1ecc41587f910461d7c32b88a51616070c1df8f9d052a0e341c880070316469c6b093c90b8e00ec06187bc817b1ad400f86dd10461e34029803506320b8c879909f020603bc05e88d9195a484c25940bd85c6007c35a909f02061b74411878d0cae236457380bd12cd03be01a805300fe0c64171801f0d6a427c08190f301de2c4c67e827908f503be35a801f0dba20843cb82e3126e195c4538b0b21ca2b9c4f484cf15ad01fe0c4805385d6014c3538e530d6a00d400f80ef0dba20b43d988230ebe0c6487981f905c6427c021805303ba0454653906d08f60e3415b8385051a025c050807f234d03be02180350632014c0ee82e30d6a007c0894053806a0c6417186b50086007c09286dd213e20844168ff50f6603bc3be8105022a13940298e911971041618c82e30d6a007c09286dd10421e5c49b882d0f66208c3af90f3213e01040fc8105022a25d46568ca703f6070c836847b25020e341c882b719720e1414680970142469c0c588c507ae1c4c3ab818d108205fc64940ef8d6a007c36e88210f2e0c64171909f020643cc0fc858123fe07344b38eb108321a841c28f5701dd073635a801f0dba20ac3fc8319039a334c67e81c30b7a50142c18b8b19d5073600f90f30b020b8c35a909f02061b7441185f30e8a2062092c31905c61ad400f93650227330460b40bd89e237e2009c577002501fe0c592ad071e231202ec113013500d605e807f006a010c10f812d00ba0dc400f81250caa073454b82c51541049635a86dd10561fe4411878d0d9a195446c8125152d0b160e1910480bb10741b886b5003e1b7441687b300ba195457091f115d5017600f86dd105a1ecc41587f90d9a195402e8ae0843f3b3405e41cd8d6a0b120bfc38524a60e1436685af075e0b5c89a80ba817b01fc01a8043017a1ad400f86dd10561fe41b886530caa2c1c0e1934d162e1b34092c1c302fe16f205ec043006a02f42bf885523a60d7442384e51cfa4ccc34a82d30b4a073433e913d08060cfc0c840bd8086215400f803500fe1ad436e882d0f66208c3c69365043e194c05e88d9024902f61c2828b04de1ad436e882d0f6620a43f886cd0b5e0ebc16b858f017619f405e809f0cb2199c14681f921e63a5c46888d517022e241dd83bf2792178430e861b072243ea10fc38505161ad400f86dd105a1ecc3298fd716c243cc0e1906d08f607e4940838d056e32c489a821e824b3a5c9408b8e80ff0494021812d00fd0496092818883cb088418981e5071f1a7c9ef41e584423cfc18989790d3e42ea092c04310aa01fe01a801f024a01fc20e86b50db6208c3c681e486e315fc42384e51cfa4ccc0e6848109050496766807f824a007c01a858109fe01fc290435d870a2194145c093011e0a2c14442c585c63302091c4f5263502d61c2835c80e7048c4ed4035806a218405a4035808600d405a82c500e604b610d812c80e7215435a801f0dba20ac3fc88210fb63fd441487f10ca619547c68af1160e227444d81c30b7a4cdc31091250b8e160c2c4858d162e0e3c068928f0e6a01cc58842eb90aa010a162c04320ce02d617580b504073a04766822e816b02d4175803500860f1410182c50d6a007c36e88230fa619549cb8a9306e238ec81b42c58d6a007c36e88210f2e208c3af82e3126e19548728acb058a2b821e2cecd05d50dc635a801f0dba20843ed88290fe219549cb8a9b00e62a3a05ac043016a0bac20b88470bd63ac40ee90bc816b0dc41758035003e010c2c086a70caa02d48e98a92816b160435386b50dba20ac3fc80b5078a474c54b43c58b7a16148e98a94816b105c1e180b5023604841e243bd8b7a37346b04371803e43cc0fc82eb0d6a1b74411878d0e5a41921b4c5e109ee4c6a175c2eb0d6a00d400f86dd105a1ecc4108ff500860da41de865311ae4e6c02984e506e10ef635a801f0dba20b43d988211fea194c0dc84e51d023a440298dd886e33a445c7436985d61ad401a801f0dba20ac3fc88230fa60dc43298b8116de3a5c5b090370b7a171c42083f90b0613345bb83690af612721b8c2eb0d6a00d400f86dd10561fe44108ff50ca643946518c91266e16f465885830b0a130c1b48c9b0d323c5219cc3851eae08444d2413f872204fc19142eb855200d401882eb0ca6195428c889d160e226c26742eb84de00c401a865305d6331c4c4898b099e3172175c6530d6a007c36e882b0ff20bac5c08e970b7a21042c18b8b16ed0bae2c082d30d6a1b74410879710461e3417190f320ca07e4081838524ae0a3429080a101dd0b168d484ce83bb0f0c8dd867126a503a61e18768806b010c01a80e903ba098e740807683bb03a435a801f0dba208c3c68ecd03ba079632a81e4845f416c8ec913f041f13144c741e5951a236455c41dd803e03a435a86dd10461e349a9869d0a06141430181f9079e4e2445f40e98ca6307c0ee8c13003e1ad436d88230fa6425408180e9008608bc0c441dd81d200d402181230afa148429385030246194c49584190ce20624107897881d303a4092c01f0249014e2a88052824b1ad436e88230f1a194c5a188d9182503a601a801f0d6a1b7441187e5024a040c909896709e2194c60f8b4318524e0432480e92665049635a812480ff) (ReplayFast.packedGroup 6 0x5fc06f835903ae0d6c1768383045e18c4003826300920414185825525ee2a1c10d819e820b0bb41c1884d05a20414116844280930bb41c18e2b0d561b44220883328be3c8434e85ed247a263c2da818f11c200bc426804904b90b16318817f01be0d641c182ed04c6523c1f68fe906da403a15fc26904260bb40bf82d9058e1f32131d48513a509868d7922c847b2dc40c8422f847a07c4916422d817221a482940b7816e2fe2110d227097619da06fc38301bd087e0268ffd138507960f28b1a83cf194c68d41cd8ca633d20c3c037176105be35d86f9144620ea06fc86105da1aac71580df015605bc8c483ef045a00ac42a817f0322061c2bd85410ad905be430822d1c56037c055885502fe05bc0c3c02b05da06442bd850d0ada087c2db416f9c561aac06f81cd239e02ac016896300560bb44af822d0206418442a817f04421a5c36383f707f2061c387816f0a9206442c1800703ce146c3e887d31fea1fd46828b870b7d061e0bf80df039a215471580ab0442473c0168963045a00ac17681910af615b42a28187253a45641f1422d9c56037c055802b05da05fc2438190844338ac8e7802d12c60bb4355854713a61584378421f81720bba0f3cca9183232ec7388bc4839b0864915411d800e413206fc0df05da255428b411b8ade15d4246932f0c49037e10f82190416037c0bf86e9039a094c08d830f023a38ac395840126ba064208dc307023611b433f41cd85da0c3c71586ab0e560d1c20081e7039a11d210fc0df061a1a843cf418983a6445a06fc21f0312037406f867e843f407410582ed12aa05fc17782cb04c2167c15841918322274a108c183147903a60748a8683cf1004219847483cb195468d41d5a7b615ba0e6c43507e21b5c351419f8ca629fa0c4d2250106012418a417f86aa0e1c8fe82db1c560afa0b0d1210a9505062aa8e5a825b065c75441298056107a092cf09243a37c2088c111024a116c22e8e62824b397422f8fda823f3ec44e69474820f041c4c8411b83ce148a08cc5810945044e7a88e6302c23c32088cfbf1f721184725405780ae107a083ce83106d0416015801b025103be176884d055a015c71240ad815a0752074c655142d030e6f187cb20f631e2060cfd31f8e19347be40bd99aa33b42ca8d18816f194c5f840b5a4ee04349d0407f820641ca03dc653160d01de3a8816a80bb1b540a685a08087263c33f403b8d9e02da01ac4e123d1001e003803b006a2e9c1578bfb003e445441687b309ca211c99981b70b060efc8ea8726806b001c01d8043006a0174487807680bb00d4003803b174e2f9c0e18043003e0c648728bc3083a105c0398bd103f22104072840d17b900d600382f1000e00ec5f38ba717de00d403d8bc304de070c484890d003e1b843108823105620b41c6875f0ff21ecc2e385c1077e0a5406888ad00b900d6003803b17ce2e9c18c865721ca2f0c2c090e51786070c484890d003e1b843108823105620b43af87f90f66171c2de83bf095203442c181b5052a1cdc3988035020604448ff876d17a2469c420818b064d00ee021803b00fe02f41b8407f808600ec03f8263000e02d432a80c1017b3b3403f40b5808603a403fc07f000e010c42a82f080ff001c05e8007007619941784073878611948fc8053823604844a6403b800e007c021803b00a601cc32a888b00ed01ce039838b03ca08840818119023e11f41fc86e110461f4c28d8b9b177a070c21b930d27b9014e00382f104de014c01d8007003e1b84411882b105a194c3af87f90f662e8c47f890117c62efc0e185bd0b8e0efc1dd84a901a20e3414a81b50ff6017639793f90386358402e819e80f7160448582f0807701fc003803b165e43945de403b80fe00ec0038655154e4394545403b84de01fc0618007003e1b64370882b105a1fe43d980ef007622d445c81c30b7a02d42e38621077e12a459384d1052a2e4201dc01f000e01fc061807b21ca03bc370882d0f6620ac3fc88230ebe09bc36c88f311ee02d40e1906d0b7a2eac2e383bf052a06d42c184a909a2029c39b87a50e6200d4088876d234e062c918803b177501ee03f80c3000e010c00f810500f62ef459790f51795041632a800700fe03065538a8b21ea2aa203dc6e1105a1ecc41587f910421f6c41187d302b603bc03d88b511722ca45959095206e070c2de810707f2171c31083bf09521634943829501a22ccc86b822d0e6901ee03d90e5177101ee07786e1105a1ecc41587f910461f4c03d8e93206d01ee35988f311ee01ec5e381c320da16f423d80c10b8e0e3414a81b50b0612a45e080d10e164f0c39a40ef964a43945cd40c380fe001c05ec6530ba901fe29580538b02001c021801f0dc2208c415875f0ff2194c32a82f11746240c5f18053179a4bec1ec84ff070a040c1de821080a7240447f86e1105a1ecc41587f90d66070c83685bd08f6171c14a84a90b1a454a01dd217073900d637088230ebe03943ba81a2800f010c003803504c600ea01ac03506320b8c00f86b500a6427c081800721e607e4232877d045e00ee01d8007025a010a01dc03500a6001c18c86b5003e1b74171909f0206208c3c6938903f200ec03f827908ca236423d8ca680ff43942328ae6807743942328c16800f001c43080bc800f02f435a807f003e1b7441687b31046)) (q (ReplayFast.packedGroup 6 0xbec1bd837d10e60b5c133809f051a0f342bd8ef122a21202102c48f0af615b4349820484d30e14144828d094a09a42c9448f809200fa246c04916550d5e51283568907072448285c6826b070c09a4225875a0bcc4eb40d98632036418c8ecd0efd00b69a18cb0803700b400d8224890341d49c9447f856e1964967447da7f62b847668fd688f71ddc47744798996215a161c2c30a861e0223ac0cb09ad11be2f28f7488c7132c05d444f9ada1bc2225c58f07c5084600e88348307060c108444989ea0454996422f83861ecc3b283bf045e479a206cd0b03460c263b0876320921ec4206830483cf0bcc3c141e5837e03e2056c1e51d9a079c688408185b60d24184913f015a0202222d299058a289221dc2510dd110de08a8bc4886b162c96981ec8463012418c4155897a02ea092c44d0462515c22384bb0056055409244338092393a217c0191c8d10662a985b288270ef454f440d84f20efa205d307000d100e35d832128d641e21fbc10f1e060fbe3c687d307dd0f463e9878d062907461c083a30cfe19e41e88a1503a219bc31443f187460b6c905867f135e17321f6c3ed159a352c7668c5c87df0c0434593bc87db1954630410786c2041a1f5c6dd222a1ac464243e191920dfa0c1c15b030606fc61a43a7a7564432149c3a708a2117c70541398b1613cc0f69449107220f43e987f902724252064cfe90976515c24e400581920a4c00243cf92fe298a1d3cf3d08b23822094c017025108c62248447015e08c21c8c391088d0c261a48308868f00a400b8224818300747fd40278166009c22580bf012a024c4fc89ef132e03044b0422391ea26fa036c5e900d905ce34e8223068d03e690b906f118d028e051801700a203e20a9c57d1351014e8f6805313b902b61e783a6810305cc0a980ad05b602047cd84ee82a70b6c0a94173861210840b943cf879e4c320ecd3c7293607621e7c21d079d08ee32d831882e70b6c905867f097e19cc7fc947904763e6c0b99454879f08fc41988f529460f3a1d3c2db0f46482c33f84bf030a087436a83cf11ea053ca3c94a086130ec416d83a706124a221e9c5df0b0e319a1e6c58f09490f164a184a08787045465b43bd822a2ba21d4c4ff110626a21c8cdc70a490e3e9f18b588717371c2eb4153874a13ba056c2db02a60f4c05690270d890e1e02890ec86eb13cc35e926c86db3fa439184a2823310bc3e840ef8b0203bc08c4363847e2a8a17ac2f51bb90d768bb85811f5d054e11f86d302a50d6e00a8027083e52a21acc79f209627a201ac04908161e7c4f48d41006a39a2130ce4104c23a6a1aac5ad29610abe32982ae868b0efc255900c858b001c00f804905890c9e270857f0816174445084b50bb20fcc85e849e858b194c91d832706320b1469d83a30dc2208c3c6834520ca247c88d4327a4760c6432b90e515cd0abe1578bfa858b194c0248319064e4454411878d068a419487981f9126648ec741911b04ce247c1c6858f05890d16872923b17850cfe32c843b0e4d0c9e024911510461e3491d85f1274a0bc446c8d66824f01548b38126862b045418285fb210d0c4e3cc878d0bee4e22187c27d03450c361af810682a73964a34815286172d848328bbe860f0d3c7f3424980560922005c50300150bbe4ea904e85db017c2e742eb89ce16e216cc04922c10b461ba9378858f0d2c1cf91ac858b1efc7fd42bf9df24e4423542bd812202542b842b1803e0ab61a78fa6809708fc025429989fe1b540a6940082e70d2c1e9817326a9098e08a86831f921b6a130c80922f1086655288d9151d084e0d984ae80f701ec585420b929a27aa0e8c4bf097a1c2a07bc10313b503ce67f81c3187d02ae9f681d0809302ac715838305da01246788345047e2a8c8478edb01e6082c10c85a7042603da024c0491c562d1c055c38301563b6c10586ab05da0d148478cf120be03da0c8c58f0cf502ae15e83830d560124378857b20ea0bb4715826101ee064401680aa84c338ac8e7884d04a226bc3f3423d88361812117c2b725d9087e10f825c845b1f7429c421ba8c60d8a109ce2b13a107de66a9095195d030621280c08323379c07b40b18a1602c2027d35f009e43b4051849d015e4cd20a5ce871d2a375c7468e77103e3a72082c29b05323d9a054c027012a02a4a54871509c6107a077d0ed0939039e37784a281bf1d4c0c6407d837a067203cce1909d5012603c82bf0426213471580ef0e56012417680df06b61aac073917700fa456a073c0790092039a077c079042621341c182d3051a013c17680df06b205fc0fb407d8dae492203cc04901be0d640bf807905da0e0c6e980b9045a13142658261005208f416840798706037c1ac810500fa086c303807905a203ba082c04905da0e0c71580df02fe041403e821b278e0ac4116814a820b095479a83dd109903de44f82ac809305fc06f82ed07060d6402480f704260b4c426828d009e00c40fb40f7a4d601f60bf800701be0d6c826404985da38ac06f83590d56012403e821305a6389c4268047009e097431388970c460ea407b407d82fe0e0c17680490cd648b400380df06b646bc986904c809338ac02482d3105e19ec133858e809321840bf82ed070608bc06f80491c66037c1ac82c50c6205fc17683831c564a0c0c88b7126ba131c4c7807c8093) (q (ReplayFast.packedGroup 6 0xe14117405b80b61a2ca1a403f831e00f484680e71d9a190c20b841b080e2b6417986a7040623ac00181d9007e11bc210403f8322030c0a78149007d030e353801d07d620847fa82f704061ac40c880c30cb6439462940c380521bdc2c180c3201e088a073c03d031e0bcc17e81ef0bca179c0018607293601ac80280e704a2091414194bd09464c8c377903481cf19fc33c84d921da039c6e941ef8c0200f201fc2fd07da07bc00e83eb10561fe441187d3007e4acc23e8bfd038e48220f7cc771916302c62a8a4d071e0aaa0c8cc8b21ca315a0c7c03d1d9a147201ec18f007a30140bf8b5303221b9c5d782e303de1e4c3eb803d180a05fc0c78c4f000621144638c668323177c63f86af24ca00f4602817f16a606445d782e3031e07be4228300832300f44758c04807b063c627803d15a6177c0c88baf05e6000c0f78c6703e631fc00e81f10e4e208c84c86550f1a1f4c3f2838321ce2d4c42284b1060a421c0fe83fe83e706442fe41f1803a44520f7c58300060f4c9998c70832306442c181ef031e177c4308fe316a621140db937283df31c40c8800307a506462ef803d15a64b4413c8049281e2d4a0c7c18f175e48ec60286a90bbe064403c8c708323000c0c78baf247630140f785de831f063c8468c7e831f48ec60285df1296253c357801d222a2084415882d1fea1fe43d9800318ce063c6388ef907a61bec1cb81c30689063e0c888da807b063c602803d020e31fa01ec5df031e301400f911510461e340bf8b53007a2ebc832923b1089063e01e83b5031e001c63f418f807a063c5d741ef87a639c20c7c3852386177c02482d302a22d4c33f8659134207e424c828c807b23ac602908d18fe063c1c692af0316177c357801d0dba208c3f28385007a000c83a8c7118ce491c62741eb8cee11fc33f403d832200f40018c6683230e1428c403d803a177c17986af0dba15641f6819106f200f41bb419185e6007435786dd105a1ecc1c683ab1ff60ee432c82b711f219f201ec6d5003a177c2a986af0dba208c3f287d30f1a1d7c4a5894f03160dcc9918191189e467c9218a4706762d4c422918f238e0c147889087007a0f6c3864191913e48020c7c01d0bbe3fec10886590b06063c602819118e2177c18d8ec88323177c35781c31a45063e16a839f26f227cc16391b1252a099c07189f109be409a0c2c26308f904c610b903e82373f3c766806986862a5a01dc775031a066a009c5a3251e00ec00940659a6e36ec2298db2807700ec73c85a30aee0b0403481310092019473c866d056a0ccc4a9886f01b60a1a034c0490b4615dc08d8068826301242d185770e12046e34c8ce281fb007c05640a99e8e3d042298e1080d7000c035406791d60b1202cc6c1089100167d68f891c8a3eac7b384ad000901464758bf8807f290c1318a1a804f0ec43ff4017886e2cda001c03f00ce0fcc00180170af60644013801b14161214054809f03e24a440f982d900a2016425284e7082a046a04fc1eb013d019e01f8017004e02a4001857b0322006c82d905909b2019c354923b026203bc07e80d703de16dc48b86c7023900fe00180170af60644013801b007e2e2c82c806789c64e4c1c384a2804f15ec01382bd245e0762013c0170006083404f81850af63bc48f786a72522087403386a10a1e141c2b383f313a2407c221837f20b610b496f853306621c0c003802680cf0614001821d0af6529c46481d9031e46641bf848500cd000e2bd80030d4e180c303949b0d3a1a7c34b85e9294e082c0c79199090a122c0214205811a12b416141d583862ae2054c57b0151025648890708007005c2bd8095000626bc82c858f0153005443180a88007025400b905b0af610b400182dd0596163c38a4003802e000c2bd809520b610b40ea91510cf219fc2c782b304b6097438784a3043e0d941a7811c83ab15ec94882db0d2a19fc83883a10b1d0256001857b032202542428487007e15a40f981d500320be49e083e108f208da0f9c03f012a1a6c1bf8067931e019c23c867883ab15ec0018191007e15a40f88485012a0754033c067131e3dc20f8c6ed0d2a0df20eac5ef0af6064401f83f3002e4a4435182f30237413c08e40d7935e019a001c57b0006046c06b41918d564b0a08dc36f0ad21bc4355803e81af005c001809f04d607d40f98487090a024c2bd811b07e606441cd80d68323163c33b87030dfa0de437686a281af005c001857b090e046c1f9809f03ea07c424281910cfe1f8406b93e903a9035e0fa81f3003215ec43f85b701ae190486984a48323005c04f826b0126163a08dc11b007e1a4c961409f874e09b2001c0170af6027c378836b06de4664280850d00060f8c25184e509c6136420f801928060812001c57b002e027c378836f0ae20dac0c8871509ca13640018205a3321a642bd85710e0e1fba0c8c0d721e1027e2bd86930ada027c0c883e2813f1a4c2bd856d013e064626c84e710fe000c33c409f802e15ec89b8714802f15ec1c282051de227d414582d3002e0a34142809f04ce000c0c84017802e15ec1c286f11de227d4145820504d2099c140844a84d30b4c34a838505160a247a7809f0e7a19e200bc205070a15ec2b48485002e1bc41c2869505a64ab41be8873013e139c1344017840a121c2428569012a15ec1c28029002e) (ReplayFast.packedGroup 6 0x68465082a12772030c538403b807604948b68cf8824b07740928b0483bb195467b412580922dfc01d90e5194207746e7403b80922dfc538812519f200ec61882430dc2208c3c6925f11d62f82121c125003e33e201dc12519f201245388b7f0076030e67381c70216495478c8be1003a1b84072882d03f209e40618b04807701245bf812519f229c44c186df104620ac416875f0f1a1d3c3d9925f037a042c8c7912502ca0eec9b381b1052a0e743d087550e6200ea092ca710dc633140928ca100922dfc84681ad17c109061b0829a824b049467386e3198a29c40248b7f211a31945f041258dc640848468cc519e610945388be1027a04920f8c10f07dd06ee0dd81a199f2144436c8049034106ee0dd81c580922dfa0ddc6e3211a45b46628be1035a29c20d0cca116fe045482a8cf8833f067c13a82771b25067e6bc82731af50526313824281d3289400e8444811b1a2c77a408b81d22a1c766819e81132a1c101819e810f004c36792e70762461c17580ba810b1abc0dd8591279101fe042865300fe021c00f808913821b84411875f235102260448823029102263f2857f010a022404686570006229c4d391d3233e1aa44ba408580fe021c1da8007011602144fe81f110461d7c4ec820323522702045c07f003e022c40688250dc1022e03f8087076a001c04281a10fd20224046808b0bb61a0434386890482208c3c687e5038a4c340fc855d05fe000c02488ce838b022404689e50006267c8cf855f12da3dec4c5408b80fe021c1da8007010a06843f4808d0116194432a8659038a279444e82b5104607c215ac089011a1f941c28003133e467c2ad896d11b626e20e2c07f010e0ed420541a180fe021c046808b0d6246f412089e51046080c3af91a91395021603f8087076a001c1d681a1010a1fa40a48823101601fc04383b5000e1b3c00f8203254219640e2813513810716046808b0569068604287e90292208c405807f010e0ed4003808d011627642f083ad038a1942042c085168d052603f801f0dc1021e04388eb0291021e0a482c100fe0b1404389010d6a007c36e807e810f052441182c1058e012404386a92991021e3af81a10112021c46a91c712d90b1e41187e500fe0224046923b11d60b1417a899e8583012476686a7252201fc15e82c1003e02340438ea70932126c8c882cd1f650b0603f801f011a022c7bf42bda66201aa15ac5e10ca10686033807e829324d40a486551119052602488bd000624841609365123501fe03f82bd058e216c02488bd056a05243b0904924be4234476414980fe0af4163885b009222f4043810b0112068203fc07f02920b64024888485b3052403f82b505b245b442742d9829201fc15a8089010e06f4085819b0ec2412492f908d11110b1e8b682b482930ad48b681490caa21e20a4c14900920ad40de82c7023646a4846876311721ec494092df11d10b1e0de8149056a0224043810b03361d843b190490f62497c18282c704f24f9a163d08d11f9052615a81490cae45b416c414982920ad40448087037a042c32b819b0ec2412492f908d040624020a4c2b5211a012415a88b922da036410186e311aa232c134813d118640843f48639029101fe17d807e8583022404682c080ff0c44163831b00fe4d9423e407f93360af449282b501120234043919f09ea1fac3f18765037a471c0d0886b00fe046a18dc2b50d4a394a188c2bd058e02240468087062226c449f81c30fc613d49b289808623012416382b50112023418891a90eba41442ad89a70ca604c44cf4311870a0b1c15e8089011a021c45e89210ab61fac3b291c712362bb415a42fba5be0ad2163c385056a15ec8e142b5857a24e416389c523521d74828800313560ad4044808d233e4d944bd42f7821e11f217ad19f12d90b66101887085ab043406c42c7858e194c4fb42c78406277a15ec971057a0234044800312e226ac91d897b0583467c3f58765010e471a15ec04911c50ad6457865513ed0aae0248b3e85370b6c0ad82930cfe0e0487190c685271394856428b874a02ea092c489024a3c02144c2171c4d0a1e01788c91eb9050e1c280490515024604883b10285024605f8090850b00743704283888a357c3784161898e206a096c12d1b8e04aca3b84ff02c104b6096812a8503111ca2b92a884d70f04a2b811083c3056c09e8425024a3c0448c8ed483ab194c66c419783f237b2027c38b009d06563fa91de825b13fc710410583aa11f207fc0ff22e10246048808f1e563aa408281971db904167d38529025a3c340498f81065e0cac082808f1d520c5c8bf8f731eb61dec0f0412d811e3aa40498f8101223cac0118fa7062e4a7c3a08779025a3b7413583291f620a6c0f081951eb644ac7a8426b81223cac94f8747218a024c7c087c91ee504b60488f2b011e04b2134d09709d21ba4810825704364cca12dc04906cd090600e86dc846f000c2c0838b13b6105c035804f0faa03ba0f5c22308e61b8c50690211426088431c84251f3e42341b081eb25be28620f5ca07140a283435e839309ca07aa111c223149508be329803c844719543298a0904173b3401e40a9852602a20f9c13d1d5d07be7f89064812b0a4404a41e5821a07920ecc57b06a906461a782f4829f0d2c709414982b60c4209fc24107a9039e360813e8187))))) (q (q (q (ReplayFast.packedGroup 6 0x4d6095844e81af0b6c06b82d30d4a1a9c08e410785a61a9c35286ab017e031473a8d8281d7349c69786171a71035e01f86950f6d00fe1258da2807b00f4810803e807b04d401e80d70ca6320a06bc15d01ae041c01f40d7807e001401e8433031e035c0ae803f000a054401e86590ca62ecc4ab80eb1811035e06b8c89026a08ba0c7d08d007d057601f80050a3103ae1c982e30d6e177491489a1107220ec41f820103f617dc3c688190f36200c3d9861b20ca03ac90183bb07be057429781a505d904d6002803e81af4b7c01fc20b03b200f406b83170092024409a8655007e2a3a09ac03f0631035e09a803d003e035c003817f031e1ad436e88230f1a085c32a831904331f048794217951e08649c490650e662b2a105c20b03b304d41628049050a208c238865306320f449b28c5281a30a54068826682970d24767413587923b3456c4123823e4b7c65740518166048c09a90b50be209641fd80490632047c1e1851b0fb21e5446c8050826b50bc05941238166047c85a8cb68167047c02c80b3196e048c1a98123009202cc188811f196e11f40e1812b223a075c80b412380920c64059811f196e11f45e1812314b631943718c928247047c95c8cb681670164827813500920c642f8811f1a12311c5fc81c311b202cc1e8878b0f5a0eec1c690b70b5602b467a8217024504d60248319023e01648468d09188e070c1e887ad0fea0eec1c68f16823f012406b828510461e343e98135023e052c18a83188297194c09a411f87e2047c06b8285105a1ecc188847d03860efc15b83bb071a20ac3fc85c3249d04d600f8049029604d40ec8b60826b047c0a5805921ca04d2102c185023507a610e823c826b0fc4024801f023604d45a141d9823e0fc402c90e508fa04d4188414b87e208e208fc11f04063e3406b8203003a012408f82632749047e06b833101ae0ec402c918705ae08ca02cc6c30d9e035c36580ad0296085c05b80130d9a330c08f86ad0de6076408a8059265a0aba02ccbf119aa016467641d981ae01247d4414b840602da08fc0b704061b0c9a083f10d9e001a05bc6cf016e035e1f88006816f02dc34c857b294e076406b40b78d861b34661811f0d9602b436781e9042e081405b814b08f908166618c9517a64c6c3e889b6816f1b0c36580ad03d2085c3678205016d085e2ee85e11a29081608f82e303d21b0c3668cc30d9602b434687d7040a40ec64f912f19d908160f482590d86264c82641e98d861b34661811f0d9602b436786ad0d2e17c449781e918aa321c10285e105c64c9493641e98d861b34661811f0d9602b436786970c0618044d78221042e0fe40f485130fa21f5c3ed8223048e2f4c9948cdc848f10948498fcd1eda1614305868d17bd088e6668be919ca0da4684420597e224bc5da414b97d21a343eb89b6823f1b0c024811f02962e3417d81d185b607420a5c0490d86511408fc6c300921a5c7f08fa881672fe466e83c31a79013e8fc80730b02119420b804e80671c242658706800b4b7c00282030dc602cc9ff949109b50016002843b207d001633f9021209e1a5c3008fff0dd240fc12a86e322da423433c92df02ae3c3c1018ff912e2076c24584bf28f2125c12386d90be2052c002811f044611340198e371c1e395c1028e5084471b8c8b6908d0cf2408496f815704063fe44b881db0dd240fc33f8255209e1a5c300848b1ffe012434c849526a615b409592f704463dbc7ef4005800a3ec2059c0b30b6d05560aa84da83ab07546688ecd06350ad699c8f6b096e0e4c17187b30f2a1c841dc83bb271240e406681a905690c6e579865519b10c466ad8131826208e496f8c18847302440034131a3d60c6c23e8c1b0262161c0018c10826304c41698c190622305460d86b7063611f411c83ca826335546098c170262449a18dc2031ab50c4660b91270ca63b5a17dc0490122001c55642a785f602ec1998679054e1c1a048c20301220cc497383ad25420ccc00193ca85f719b48a1918485eb01245b44217842e4bc203fc07f22f90b0e03f82c285db01fc8b442eb80fe18aa16cc07f0b390b4603f8880859b01fc44742c980fe0bb2163c07f219d0b0603f93f2856b01fc97742a180fe135214dc07f1f0509ce03f90d884cf01fc39a40a780fe029a121c07f0e71077603f8712838b01fc41341bb80fe43820d0c65517b9065e0cb81bf037a309a0cbca37038629b20b9c6531939030e37980aba5be00ea029c03b00a602ac96f8c58815702ac96f8c6c815702ac34b892e815711a4055904f160502ae05593ed08f502ae33782c90cf1014e029817301563b340b98049169e065c82380c2832f01245a781730d4e07e476c82d1175902ae02980ab02e750bc12c4125a1ca326a036cb0115fa19546754053809201b41c28053015641d45a780c3a1ca312a029c06d00a60962036c06d04b2001c1d68331254219b4213406d81562b3c32a8c6a80a7001c1c2908304ce0cc41d692a10cda11ea025d0e5193900ee0258cf9007631bc54e81bb1941012e0e2806d160a012c32b8cee809700ec63789b321ca3284025810b00a629c2025c0c3003e43cc5f0803b18de0c143ca882d0dba1ac45ca804b19e5030e01d819718dd01b603690e5194101b60618cef007631bc4d9841100da05cc3cf40c38db200ec63780671862) (ReplayFast.packedGroup 6 0x4d9464d408f8092023a049c065007e0b145ec406591d60192047c3190ca619545bb8ecd1529020e0438c5880cb020c4b8808f2476020c03282c50249023e67689710399020e0418971010f3b34581408387e20194766801f043206845554065809225c45be82c516ee3b341a18a9480af162c35c81bf18ca12e44de87f5071a1d7c3c681c103460c040c5827d05c24ab4555404d823e001c023c00d0d9e0eb4927833125420ccc33690b707620bcc00190750b1e2bfca03809d2336101402380870b61011e006833105e602c47bd822503ea00ba01fc317000d00960248b8e80474dfc01e4015819a06a40dd400d8126023c0238da300ae009400a86ed00460a341af824f01a6495c137817502b6013403286eb0d4e1a946b98d991b0237046b78d8d001a36ac39e85d3007d009612a80568047015c38780571b46011c0bd80650106008c05f8d8100ae368c023817b009a019401280830d4a1aac0ff835f169234fc1b980c4817f00546ac8d5d04ee39ca041c6a50d521aac2098d68808f01946d18057002a1a9435486ab04aa011c51280bf049e087c064404d80ca368c02b86a50d521aac06d817d04aa05dc0418047009a2894064c0150dda0a3437586a70d4a113c6ac8d5d1ac639cc2fc82771629031600a8dab1b320edc6b940bf80ae1aa4355817b0255019600f8dc080af34d4047803d00ae36dc22c8dc080af023c01e8d35022202fc04780650dd61a9c354849707ca27241ad8057272636046a98d690e32066414783c71ae502fe00a8d988127005433c408f89c6019600a867e804b1a9c35286a9220e32ba011c015033e35246a182711a8d005600a808f007a024c03280bf004a132441880231a5a19d406e4023804a03a412b8da1011e0054032802504ae132441880bf004600f2012c0bf00ca024c0478675019234bc6da8253018a0092064c065011e02fc33a8093007a11540708d32817f024c06b406581260194126824b1a55019605f808f002a088405f8065011e00f435386a501921b9416980ad0c7a2c42064c0cb0192024c00f8d36819302fc049808f002a1bac35280ad019203aa05fc6910d1e18bc7428015011e024c375824d048a34e469b8d2506da007c0498015011e3fa469886a70d4a193c1528d2d1a5217e43268d148127024c04786eb002a0db43278fe9093a025c08340939b82023c01e84591b6d0196047803d002a1a9c348868f0d521aac13780930036094c9c982452392111c0324093812602fc07e8d35020f023c00a8107139200f4088cdb108be3702083c0fd011e00f4083849700cb019408887111a5d044622884591a59041e6ab8d4f08b2348207ec24d04ae03a434786910c661a946d286750dca03f2074c24d011e0054348868f1a8a12ea05fc0e9017e038612b8da0817f03a404980bf011e00f40708d331b6a11646df40e9812602fc047803d018a165c070c08f0c9e023c088803c818b023c00a86eb018a3fa4327849c818b095c6ce8257011e00f422a8da4817f023c01e80150dd61a9c3548d51017e35341b684a11a9e0f9c22b841f009a348205fc08f007a116c6ab40938126025c137808f002a1bac05f8dc1018a0db401240dd88be116c6994025807a1bac35386a91b6a116c2308daf004a34ba062cdb70546023c00a925b22dd02fe047803d018a116422980bf1b65031606280d79a6e032e12b8da4804b04a4012804d07890316047803d08a236c405fc2a3011e1aa4012826c8127365413a8d80811f3e8435386a50d521aac04780931b46095c05f80c5025603a46b440c58dd61bb435486ab1aea34dc0b18134817f3704352808b003a0b6c8af40938d221a3c0498da5131e02fc30484391b3a18cc7428245049a12fc2628d7d1a5636840c38d9e817f0384049808f0d4a369400f898f094e02e422680ad017e3d8c122824d1afa34ac16d877703b636842dd847510b902fe308860f1b3a13246d34093a28e023e16d808f000e007c866408f8d4a1a9c169904c807f17dc079402388b6366a00ac2db0d4e1a9400a82d30239005601f86eb0d2a1bb435486ab047e11043db898f002a008c05f902d025e113a01fc6a70d521aac169803f0126023c05f80c5020e360c6cb8d57023e09d411a88a91166228c32d8dc4807f032c06e803f0d4a0b2c12b820b1b4a36747b1861101f9032e01f86a501ae0b6c0ae8107015a063c0fc825f22be032c6c78d37006e34dc1658693131e129c8a28dc303f636ec9078617065637146d68675053a06d489182d11b7d032e01f86a502ba041c056818f0596076469380370196263c0fdc8152065032e2948d870dca116433a8d8b01960d341078d8883b30b6c06b803f0d4a057408380ad031e07e412f915f05ba0b2c308860f03b20cac4c7914503f600dc1058dbd1b5236e433a829d036a0b346da420b902a41020fdcd2f099234e20ecc6a502ba02b43078611007e035c16d82dd020e063c0fc825f22be1a3c34a834103b236f439e861883b3057408382cb03b2205433b41d9807e1a5434782db01ae1a940ae8107015a063c0fc825f22be0d0416e86930e7a152a0c7c18f1b4609446bb86110c1e35fc6c284c9131d057601f80d705b6057435486a505a61bac35386ed0d56063c00e825b04be0d1c90d8282831f360c1288da482bb00fc06b82db03f2097c8af801d1b81)) (q (ReplayFast.packedGroup 6 0x6f4037840d162901f653f82fd021611cc2bf84e5162a01b461f81bd1a1601f41ab4095800600a2049ccaf009201641fb8b8c8017346486f829917e2507400587f31fea3dac91d8c3e8017346467f802913c2385c53f800b05f20f62047c1d11a320e0403c8003005248ec6578cff03ca247453f408980922e32034c57f00d1020e6fd85551c9101f688585d880e705c400281710106308c003828510461e340248b3f00fa28d403981f901ee0c12041c049167e020c61140878f1a1f4c01883150621020e872831080fb01f408f8c25210a208c3c68311021a1f4c28a868b06020aaa03ec0070092007459f810b01ca07e48238170801b00341d44079801a13aa037c00d23a501b6006929080d3003481440658d820c9202ac00d0de1014e01f8a2a809f099439f81e6800f012c027811f000e1e8c025804f023e01542f2800700a60124766809f0bfe1a7c14882bd012a028c26c849e80af15ec01440558096080c027801f0dc220847fa88230fa6001c0248ecd03d2180c300820d215a482c0fc83f9070e196402b80550052133400f86e110561fe42df85830b8e122c1fc80651db2221c4e884950ad9019600f86e110461f4c00380fb0a3618340cc835f1d35015e0c2806880ab047c2e4847d1df206ba029c2df2915013e295804b8096001a020c053104220b47fa879721863b6402082e30d6a24dc3d9934d1fee0e4c858924b056a513481c84b7052e06a43098229019a090c1649380809705fc025804f24760b141f8805310461e3494c90550615014e84287c2809f000c1f882c5009648ec7008dd9009e00a42c3846b272a0f2a027c2c517c63af423e404b82fe0b14a09817f07e20b145c7801f222a20847fa84730236003416d838907e22e3c15f905f005100d600680788053012c041916d009600d402780890052001453740298cae00d4025804f0112283c9dc81ea80330fec01e400b8e5200a400c800b067203fc143403b801a474c2594035809e01240ad803b007a015c01a8055009e01b401a804f0092080c5bb4035806a015401d8053007a01240ad804f058a0a14411875f00ca06f402b8a1d00fa068c0c5808680cb015401d8657007a01240ad804f2686015c9dc8ade80af0c9c2078358806b00ec02a803d0092013c0328b4100ae024c61482850cae208c55e83d1006a0c4202ac065010601bc02a800518510156032804900de2d040858055157a00ec01e804f0106014c379815b03fe0c143c986e30fae4ccc60e9277288e0624188406f837a020c01d8053011e4a2c037908d000a2f62047c03b009e014c024908d165a0ae4999406f8076014c041928b211a015432b8aaa80ab00ec01e93b9009d00ee0068055009e18fc01d405580aa2c0c047810b009e16ec4c2809b015606f49b38a5d224a1b7c92a85cb052a208c410882b05ca0b9c3af87db0e9e37dc0b581650c6a01bc03881b1033606343ab875b0eb21d0c0ee87a7014e051c211839d0b324be2055c04f00ca080c614409b801a013c047810b007615f403282c5050a208c415875f0f1a195c97f874f231e080404d81bd23a62af204dc16b02ca01c40d1819d013606ac06f872e811f0154024804f0b7601945a08b7d037a261489282b7227e013a043c06500922d0402785bb130a1b7c41687b307760e34892934d04f62cb49578a9480770154024815b009e16ec0328a1d010e2d045be8b5f037a261408f8e3f0dbe00ec411882b269a1d7c3a7807d02ca06ac07694990319021e0ad8049143a019404783f9010e047c01d908510461f4ca628311037a047c01d9085105a1ecc1dd838d24aa2eec411875f00fa068c685818b255e2b7a043c08f07f2056c0248a1d025601540328c2f193e06f42b181f1298a0b8c173874b0fb205943b2807d035606343ab8743253e14a47628b99010d023e02a804f011e02ac1018cec81570154047804902b6287464f812b04fd023e08f803b210a208c04783d102e5023e027806d84064d0c64d40578406013a02ac055009e015c036808f2402113481082810155023e036804f00ae15f402a844d0092056c810808f072202ae846904f0d8600ec9458bc917b610947e6863904062f62047c6c7211204b2036c055021601948108c2b0dc6423460e81e1173d015e02a810b0092056c032812b00ae3b3c1a8808f173e06b4036408f8dc6012402b8055021606f40ad806502563b145cc8ecf06a2021c5e4928b0155021e0f8874b021605ac03781651bee113493b93b1026e04ec3ec82e50eca38bc0c6875703ba0f5c21184431da9015e0ad80490256015408586e3191a3b3c1a8815703e62eea02ad08d00921b8c5b58065168206f40ad804f165a04f402a8489040640845bb8b790c723c3202ac15b16be28749cf9276809f0124027808700ae046c061803b00aa2cb438086e316d5015e027908d009e030c01d808f009e02c45eb8a2900ae1b8c5e440578216015a058c08f00ca065c01d8087009e4a2c0ac86e31edd027606681ba811f45b40274087809e0194043916d146d021e0328055173e013c613804916823194036c6e318390156846804f809e012c043404f98b2012e047804900da3b3415e8055009e012a02acecd057a08dc20b89db024203ba027c04921ca195456f841713b603bc02a804e80db023c036809d0ca64d94025409da1ca) (q (ReplayFast.packedGroup 6 0x1740478051010202460e1809a811f11cc005c2030039001e003800a802f001c00b408b800e022a044c0070825021e00380ac810b001c1de4081800e0f0a03fc00725b101f600388e480f7001c4894079800e22aa035c007138d01a6003897c80cf001c49d405d800e311a02cc007196d014e0038bf880a3001c684404f800e2ea2026c00715d1012e0038b0c808f001c5634041800e2c7a01fc007164500be00388b0805b001c5f4402b800e2ad2013c00715ed00960038a9e803f001c68f400391d608c4003923b196e0f0c5fc800303de00a2006c007001a0fc4623401b8c7200f2006c00700360034048800b008e014200dc007001a0eb436789f9249e00cc01388ef000e080c7de400d800e00340098d08801b001c0248319001a0f0c0e1801b01362c7a00dc00700920c6400683b50b7602cc00583c317f232dc46c87930ec6479c04b92eb056e0a22006c007003634249b2801d000e003458f401d800e413200dc0070afa080c04f400d800e070c0248319013614ac1e14007801a006c823801d0562001a00ec01f0e0a00342c0802d09ca41640068049071601aa00dc01d009200b4101801b001a15f4272806b20b10076012804b003a0094156802b003e0cf40ef402da6ca0032012c52b0019008e2808028803f48ec006c00d1d9a0092006c00d003e00ac011802d14ae014c00e8262805b00b400f93430d5e008c015804906220034012801f253200fc5df81bd003a0a14691909f104620b41c682e50ebe1e343d992af060a0efc0c58635033500b600f811f005600b2011c02b001a012409592990296001a006c059004a3b340128473004a008c015804b001a0b4c609834f003a047c6588969007a11f46f780411c060074357802504de03041088d230e3616440e4802e801b008c025834f004a0b3c1c4840908fa01040069424808300ac025801d007a047c6588def050a20ac3fc896919224d5c90482c31f09008e012830d004a4ee40128e610056304c08f8cb10d5e25a4226815b08fa010414280231056324465687f91d6a162c9ab92090cbe40f40d3804c8083047c01580251cc232c400f8041177d00960128317000d009602e8059023e3f64027847d050a20ac3fc802500ce19544bb80810262000c483802880cf0a1401288990102013c23e882b0ff2041490b809480bb03ec02cd0e5003d013e1018025809206e200fc059003e01249d2401f804a016400f88eb0095007e00f826f009200ac4688b43009e00f4239802b00922d0c88a882d0f6620ac3fc88d10d5e046c74b8483010a37bc3109125072a06ea027c2d3003e4454024844d00ba013c08d40599d9a009402483190caa080c548811b00b20252012c11f00920c64938811f00563b34012405d803e0cfc3224059a10a20ac3fc88230fca1f4c6f9404f905a1ecc41587f9038616f440e83bb077e12a40da80d0805700ac1628285104620ac3e987f9009e00f41c28059023e01e40018029281611f447583110ca6241c65c40598b0201bc015404f89c615ac015404d80fe033c9e4402b80ce00aa01dc56d005100be14b81ba8057000c2598029058a0a1441587f90be2195c03d8e2d0ca601340e192171641008e183800d8096003414288211fea0d3c17991f7071a00ac85085831dd600747fd8659039e012402e8029105a1ecc41187d3036e0eec18880232816098c5a1402b80960d3c01d800d05e647dc1c681910092073c02e8285105a1ecc41187d3036e0eec5a589410056054c01e80291882502c188402b807600340e7804b069e0bcc8fb838d050a208c3c6801d036e3f2c08183010d0a348c0438c40801b012c0a6800d069e0bcc1b1400d8096003401584ed009e035406d826f003a056c1a782608057012c0c8800d0056085416780a11c4d00ae0e5804b069601640a686d5005e00ac285878f05164634124402f80960164006802f0a12072c64c80bb087a484423187c7236101660a1800d8092003401d804b050a208c3af81b700b2160c7c5802900d2201c03e8587023611f408a830e80fb37645c74069850a208c3e9865700d2161c550902b15d501a614288230fa61e3408d831508f901660db804b001a00749198204801b00ec025814d0daa13fca008863001a0d7201dc04b07e2047c0b68de10b0210fc1ae400d8af20032005c00300763464014800b0116016467f81e5014632ba02cc0590017012403e8c3f0702278400581cf0afe0222005cb8d005201a403e8c3f029e2fc401d8d1919fe002c86f8caf209a045404781b701f1023e35d864b071a1bfa044c35f027d01a6034803b1a32335435c807d187e0e04001808f00f248ec01480bd071a33fc78390ab032626f2034c00300922e3466a807d187e00ec68c802900d233fc91d8caf022a210c70380f880d301f40348c3e80fb0224826803b000600a41da8d1908e633fc0799365195e045407c403b80fa33fc01d808b00922e3408583f1187e06f404d8b1526ca024a03ec03b00b3012403e8b8c80770164009c0130afe00ea02cc00300520fc467f8049171a03cc0518caf022a016466a884b03ed01660248b8d07e230fc67f802901e6028c657811501362c5427a805913c20ebc2d7858f05ae345433e8667015a21442f0937d17e1028e2c0809f80de413204dcd0b0612479a03eca7f021601f42be806d187e) (ReplayFast.packedGroup 6 0x13cc40c93ba8167264c506403b9fd2436c01d40058b0a16540024027804e060a058c027079d02be01383b2815b009c19e400385de000a055c02712c902a67518002814f009c4e9409fa09e000a04dc6c90005025636380028123009c61e408f804e2e9a039c02700e5023601383108117009c0e94089804e28ea043c027147102160138a408107009c5a1407f804e2d2a03ec027174501ee0138a8c80f3009c5604077804e281a038d021000501b61b2800280b301dc2e3402f804e075a016c0af017212f40164023800600a4011851f08020284810816109820032002c003000a3404017801b2042341a017c003005e012408d805715f6009c53c80a1199e0cb461c4057a2da000a017c003000a340423e80190092046c8468beb05c6195c587856b00de00bc53c8365092a3e62017c47d023600bc2b1404b8b020284a2b862c808f011c020804b00ae009c23e83110e0225743f98ff503da1964001800502a2040202bc013000645b40208bc7009611f40238a5f18ca0bd2025c0270006012c96f804916d201045e38047062245b41968a5e8097000c8b680470a52012c02ac2690005012e0018041008e0014025805514ae195c0f54055804e0104188928b009f2f0c001800509f5012e01380490d720c4459480d9072604f40de8087250216642cd87af0f561d343cd85651fea05a4191831f00ba4ce403882e9053e0712023c04900061b8c013800325be0c445ae8c970096011c026c3510005012e0018875004e000c18892df192e2d74023cbb9251645b452840438dc6000a020d08d000500fe02c8678806b06fc1f480b5167100be17b811a805b2564006402b805600b4017803500ce026c6ff40359f6a155478f402f80f601a4041402d805a01ec0348e4c805b397c0338fba805701fc0c0807d013d009e4b88002804b01ec0ca401f803e51b453c401f8b2a161c53140178dd2000a005c0050007002c2958002801b008c04a400789e61ae438b400380163b3400380130406000c32a8017001a01b40268027009600fc02b858b02fe00940448557212a191c08c40178026080c0018655001a0134013804b007e007c020808c800f00bc00980170406001c149802b0cae00fc01a80468057080c0474017811a028403c80a1002e010c0264017802e0e0402a8057011a00bc0f780430055005e050808d05fa00bc0428017005a013c048802a810b02340508079011a004c832878d0f5a010c01f804723e2012a017c08d014200bc03cc043010900be47582f3011a02840098043009a00fc02380a7005e012c03c801f23ee0e341dd87ad0f1a1f4c1e88305210e001c0fc93f4805f028404688eb0086004c01f80a7008e013401782fd0406001c1e887ad06e20bcc050812b011606f475f83bf07762e6490c82b7071a48340a2917a814f23ac023804d069e022c0de80790406001c1e887ad07320efa03cc08b037a013403c804b03e21d2c3d687f502ca120c83b93e7103a4fdc0d88395095206ea051c2e30d763852050c41d0dc6002a04fcf271fba15547ea409b9caa155472f408f800e195c015408d80920092043c08d085501fe73381411c0901ae03f8f431e9a01ac706407f810e01fc0478e10810f382c03d8f46801f021c810800e812b00a401d4087882e002a007c031001e105c043400f89c6003a02dc58b0726016a007c6e3000a004c007831709ca1334024916d1ffa026c04a809f0142299454083b301b228ec53982e30b16100ca0792d1044e4b22050c01301422d0c5c7811b16de0e4c99b805d027a159441d40a18d7e004c17180a100e6331c66b8393038e385430784928143004c09e80a1197a3102050cc65251630ca04fc1d51a2633ec5c48a7b1876162c171813d1f49025600d81d5002602545428b9318ca341a04ac095186a046c9458a74812b162c0c185c50fea1fcc3c68ff51ed628f492f8094801f42344b8800e81370d8419a400f89ca026c8b680a10dc6001400984cd013e2e8c5f98bcd1456162c00787f31fea4e0c5f7409f813e026a050c00517c6027e271801a813713948468be500262fdc37181d50b1613348b68a2d04822e9400787f30ffa3fd43d981ed1cda4f9a04bc0230052148204ac0491689021e043801b000d024e22683fc807b119c01e408f88aa00f2040c453007901fe22b803c80fb117401e407180e200f203dc461007901ae22c803c80d3116c01e406788be00f202ec425007900a62bc802880b30acc0a44053824632c2028c05f05d9009600186550ca600947668006808719540014041822a420200fc1c3008d0076054803c8027014c009801f016e1b0c00e403384d600f200fc01f0cfe0b7415b80430066413c153804100a1010e00f867f075e0e8c9ac82df23c60552019c01f0d9e0cc41d6803300850076295801c803f26bc00f40539d9a4b7c005401f8b1e078c96f801e80a3001c32b802e8083004c02480050a5601f4035806700f64bac034401f80061954017400b8016000a006c0031d9a002e3298006800700342c0806f00060174020800d001601440e180490632026c08189db0039003604a800d003e154c047807f00a2000c02e81c3010201640294081800601740068159003d01660478051001a007c02c81e50116000c02e81c30126007407c81030102518418c40939d9a010402483190006)))) (q (q (ReplayFast.packedGroup 5 0x4db423b4029805a003401480a90066122c28f4033814200ca016c0a1007a00b401980a1043500f605080130b6d00ee20c801d016200147e88fc30102399a00ac58108da0052011c04f0cfd0056054851e800319640a8800b00820bc400080490475000600a805f0c2e183c00085dd05c60c5c35b8609007a1bd418e802310321f7429e80088047011427880a100e6008c27b802900760144782403d802a0b8c35b803d0f3220e4191804300e6018429686fa80c30054000803d10721adc171804300e61774884878b20ca0bfc08185fb20f216549368097011900f600080150d6e0b8c2ee88190f1a41940818045014201cc27b8096802b017c030803d0002177417186610cc61adc1c98015240604cc05b808f0b061eb440c84f10a5a022c04a854a80bf00f400082e30cc2198c02f90390626018a02fc00105c6017c03c808d001200642ee837480f3000402f801b0bba0b8c35b8609014201cc02e861f1002206427884f7005200ec7e6405f8cb24e72011c07309ee13cc0468097004645d47e6852f1e1901468ba8096808b02342798008807b195c000c65b0002002c0484009808601ca000c39300020b8c33086630d6e017c30982290012480c01e9049100a4e2483281fd008a4b441dc87ad0ebe4a2c29681b301e20b2413980510eae13f40c682130132469a022c00100be00f48248af4807b1adc33186610002018430982290012480c30b860f07260b8c3d7883b07760ee47b581a905760b0417590230f7209e413d82ff0f221e2c3e287170a5a03c413990ff102641dc15082d9007a13d427e8093008a0b1a004c3930011017e1c982e3207200263cc879b0f1a1ebc55f40018cb20004005815100f1000617186630d6e0e4c04e805f00020024052893709a61e6c10387af0ed63b8c1dc409d8cb2028c04e809507260b8c33086630d6e005481c92030c2604cc05b8583011e1eb440c84f10a95023e1dd808f0771028e17186610cc61adc32c80a2816f056404792d08147002c1c9805702a2284444d801520b90276005815115e1022e32c808b251601ca047c1a501390056390879b107e1ebc37d83bb002a0ee2031c5dd05c60e4c35b80a30642100c0d4879d0f361fc43d7861f0772018c04e408b801601cc02b804902a203645328a0d03fe19e415b83f4806300c42c080a90a41005e1ee801680db05ec00b404f84ae005a018c031014201c40bb8033002e05e4071808a809b005c026804f0be20bc2027c01700da0134024865302a215ac32c84cd145e0c64047847317ce10d48ef8bd10fea02840f8804e816b08ac14b816e816301cc0de80b0810f17740398087011a) (ReplayFast.packedGroup 4 0x345df8057145607c43d687f5037a0efc15b867f099a477c104401580260104329804d17f500460008020801b000c006805701b20aa408d81c70022011c017812b002a3b1c00b806700d2016200bc1c70a36203c3e98024802b000c023805705a90046005800300ae010406c80130086003c08d801116d200d45b94011801a015c06c811b008200542468b6f0726195c54980110ad50056001800d00ae036408d804100b62cc459481390cae19640a88a8a801f010c02a400d801a01ec005865701050036239811b1da2004c0a8807f0cb210d40044005808e000e03880030062211a001c0a9000600140369170800b001400180230152005c7fe8522800b000c02780150cfd000e02b80030096006c050800d002610640188999003a0014035800f1ea6044c00f401b8142003400984190006006c25d8fe928ae00aa00dc057014200340098419000600c400e800500d6122c0078f531e96155478d40058142003400984190016000c0588027015a001402e801b1fa10076009800b0006003401880a100760074013801b0159000e05480a10b02147c2008003066e11da001c4dd0052027c34d809b0026029c1c180570b0201bc04f809b01521484001842f024e10c44c7803f04b900a62c080a90a4203d46f4800d814200b400684c10052)) (q (ReplayFast.packedGroup 3 0x2c0208057001a0024021801b003e007400b401f99ae0044039401d821e1afc17184f3027a24543a587990fba059c0b2905d00ca14dc29c80c708520a6c87b8075006e00e49d383028037000c35f82e314ae2a04044886d015e299400091c5267205bc05a84f3107220ec41f8229284e1e343cd87df0f66178c30a906501ce0eec29a8117021203342cc82c680130024001800d002a004c005805715020224000933910721e340af400980060054005800d0012005e046801100a5002600680150026002c00b80090086335a004c00d002a004400480178d7e0b8c279813d00ba2454116401580060104005801500fa) (q (ReplayFast.packedGroup 2 0x1afc171801300ae00040428087000e4ee43c5938b00ed000600784f30bba0004279801300ae45744c98a1880030004a13944a801f010c009805714d601cc00089a103fe02ca005c0030086002400a801300ae0034002810f003a01cc00894150f261f5c00792e9025602ac01785f51d8d002600180150026) (ReplayFast.packedGroup 1 0x4900e20aa4001800100ae2d8c095802f004e3b12000c00500120004006801500320b8c29f400180120054006800b000a000c00780430bba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31369 : (runProg 6 (evenMask 217) (s31369,get4 s31369 0) p31369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h93 h102 h108 h116 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3786,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z884,Z4732,Z884,Z884⟩,⟨Z1740,Z5590,Z1740,Z1740⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6775 u44 44) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u84 Z187 84),Z4048,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1108,Z4893,Z1108,Z1108⟩,⟨(R Z1894 u38 38),Z5697,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),Z6934,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,Z4347,Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5288 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z5842,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3256,(R (R Z7274 u44 44) u108 108),Z3256,Z3256⟩⟩,⟨⟨(R Z594 u108 108),Z4587,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5397,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6386 u44 44) u108 108),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3545,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z4794,Z908,Z908⟩,⟨Z1765,(R Z5621 u117 117),Z1765,Z1765⟩,⟨Z2651,Z6811,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z292 102),Z4235,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1149 7),Z5207,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5767,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u121 Z2963 121),Z7016,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z481,Z4439,Z481,Z481⟩,⟨(R Z1363 u28 28),(R Z5309 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2185 u108 108),Z5954,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,(R (R Z7373 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4630,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u93 Z1581 93),Z5436,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2428,(R Z6550 u28 28),Z2428,Z2428⟩,⟨Z3608,(R Z7753 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,Z4837,Z961,Z961⟩,⟨Z1808,Z5642,Z1808,Z1808⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z6846 u28 28) u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4266,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),Z5241,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2016 71),Z5791,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z7073,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,Z4468,Z514,Z514⟩,⟨Z1393,Z5344,Z1393,Z1393⟩,⟨Z2232,Z6042,Z2232,Z2232⟩,⟨Z3424,(R Z7466 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z772 14),(R Z4659 u117 117),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1633,Z5468,Z1633,Z1633⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z6694 u44 44) u108 108) u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3647,(R (R Z7814 u44 44) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4010,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4868,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1837,(R Z5676 u117 117),Z1837,Z1837⟩,⟨Z2842,(R (R Z6878 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z368 71),Z4306,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨(R u102 Z2067 102),Z5817,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7198 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4508,Z551,Z551⟩,⟨(R u84 Z1438 84),Z5376,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2325,Z6134,Z2325,Z2325⟩,⟨Z3454,(R Z7591 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),Z4688,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),Z5487,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6741,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z891 84),Z4772,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,(R Z5594 u117 117),Z1746,Z1746⟩,⟨Z2613,Z6785,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4195,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),(R Z4900 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1923 u117 117),(R Z5704 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2946 57),(R (R Z6955 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,(R Z4353 u117 117),Z450,Z450⟩,⟨Z1326,Z5293,Z1326,Z1326⟩,⟨(R u121 Z2123 121),(R Z5848 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7283 u44 44) u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z598 u108 108),Z4597,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1541 126),Z5403,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,Z6426,Z2406,Z2406⟩,⟨Z3551,(R (R Z7701 u44 44) u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4805,Z932,Z932⟩,⟨Z1782,Z5626,Z1782,Z1782⟩,⟨Z2658,Z6817,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),(R Z4240 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5213,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z5772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4447,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1372,Z5317,Z1372,Z1372⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨Z3353,(R (R Z7392 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),Z4642,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1588,Z5441,Z1588,Z1588⟩,⟨Z2435,Z6574,Z2435,Z2435⟩,⟨Z3613,(R (R Z7772 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),Z4844,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1816,(R Z5649 u117 117),Z1816,Z1816⟩,⟨(R u54 Z2725 54),Z6857,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 Z340 7),Z4278,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),Z5246,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2022 71),Z5797,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R (R Z7103 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z522,Z4486,Z522,Z522⟩,⟨(R u84 Z1425 84),Z5350,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2237 u108 108),Z6058,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3430,(R (R Z7475 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z778,Z4670,Z778,Z778⟩,⟨Z1644,Z5473,Z1644,Z1644⟩,⟨Z2482,Z6716,Z2482,Z2482⟩,⟨Z3663,(R (R Z7823 u44 44) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4022,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),(R Z4872 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1845,Z5682,Z1845,Z1845⟩,⟨(R u120 Z2857 120),Z6882,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),Z5275,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2073 120),Z5823,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z7223 u44 44) u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4565,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u93 Z1474 93),Z5381,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2336,(R (R Z6154 u44 44) u108 108),Z2336,Z2336⟩,⟨Z3489,Z7602,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R Z4696 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z6754 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z4778,Z897,Z897⟩,⟨Z1752,Z5609,Z1752,Z1752⟩,⟨Z2623,(R Z6791 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4205,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5198,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1957 102),Z5755,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2951 121),(R (R Z6978 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z457 14),Z4362,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1338,Z5298,Z1338,Z1338⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨Z3319,(R Z7292 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4603,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1559,(R Z5408 u117 117),Z1559,Z1559⟩,⟨Z2411,Z6446,Z2411,Z2411⟩,⟨Z3568,(R Z7734 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R Z941 u20 20),Z4826,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1791,Z5631,Z1791,Z1791⟩,⟨(R Z2662 u116 116),Z6823,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5217,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z5778,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7055,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z492 u78 78),Z4452,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1378,Z5321,Z1378,Z1378⟩,⟨Z2207,Z6006,Z2207,Z2207⟩,⟨Z3373,(R (R Z7419 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z4647,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1597,Z5449,Z1597,Z1597⟩,⟨(R Z2449 u79 79),(R (R Z6614 u44 44) u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3618,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z4859,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨(R Z2745 u61 61),(R (R Z6865 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4289,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),Z5251,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2048,Z5802,Z2048,Z2048⟩,⟨(R u121 Z3058 121),(R (R Z7141 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4492,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u84 Z1429 84),Z5356,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2241,Z6082,Z2241,Z2241⟩,⟨Z3439,(R (R (R Z7484 u44 44) u108 108) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z804,Z4674,Z804,Z804⟩,⟨(R Z1656 u128 128),(R Z5477 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6720,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3707,(R Z7830 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,⟨Z1077,Z4882,Z1077,Z1077⟩,⟨(R Z1866 u108 108),Z5687,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2868,Z6894,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z402 1),Z4322,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1271 121),Z5279,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R Z5828 u117 117),Z2083,Z2083⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7251 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z575,Z4571,Z575,Z575⟩,⟨(R u93 Z1484 93),(R Z5386 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2345 u125 125),Z6234,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3501,(R (R Z7627 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),Z4706,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5497,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R (R Z6760 u44 44) u108 108),Z2560,Z2560⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z4783,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1756 102),Z5615,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2633,Z6803,Z2633,Z2633⟩⟩,⟨⟨(R u14 Z261 14),Z4216,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u7 Z1141 7),Z5202,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1965 102),Z5761,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2956 121),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z469,Z4430,Z469,Z469⟩,⟨Z1352,(R Z5303 u117 117),Z1352,Z1352⟩,⟨(R (R Z2161 u46 46) u58 58),Z5862,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3326,(R (R Z7303 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z663 14),Z4618,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1574 u29 29),Z5431,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2418,(R (R Z6518 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3574,(R (R Z7746 u28 28) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z4831,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1797,Z5637,Z1797,Z1797⟩,⟨Z2669,(R Z6839 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z332 71),Z4255,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,Z5237,Z1184,Z1184⟩,⟨(R u71 Z2007 71),(R Z5785 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),(R (R Z7064 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z499,Z4463,Z499,Z499⟩,⟨Z1389,Z5326,Z1389,Z1389⟩,⟨(R Z2213 u44 44),Z6026,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3385,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z761 14),Z4651,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5464,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u79 79),Z6642,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3635,(R (R Z7808 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z4863,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,Z5672,Z1828,Z1828⟩,⟨Z2825,Z6871,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4294,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),Z5256,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u120 (R u102 Z2059 102) 120),(R Z5807 u117 117),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3071,(R (R Z7163 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z545 u79 79),(R Z4498 u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u84 Z1434 84),Z5361,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6114,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R (R Z7548 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z4679 u117 117),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6728,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3715,(R (R Z7843 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4035 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u54 Z1089 54),Z4888,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5692,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6920,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5284,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2097 57),Z5837,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7262,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z584,Z4582,Z584,Z584⟩,⟨(R (R u93 Z1496 93) u125 125),Z5392,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2380 126),Z6354,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z864,(R Z4716 u117 117),Z864,Z864⟩,⟨Z1712,(R Z5504 u117 117),Z1712,Z1712⟩,⟨Z2576,Z6770,Z2576,Z2576⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),Z4768,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1741,Z5591,Z1741,Z1741⟩,⟨(R (R Z2608 u116 116) u118 118),Z6776,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z189,Z4190,Z189,Z189⟩,⟨Z1114,(R Z4894 u117 117),Z1114,Z1114⟩,⟨(R u102 Z1898 102),(R Z5698 u117 117),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2940 57),Z6937,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4348,Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z5290,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2117 121),(R Z5843 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,Z7275,Z3257,Z3257⟩⟩,⟨⟨(R Z595 u108 108),Z4590,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5398,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2401,(R Z6394 u116 116),Z2401,Z2401⟩,⟨Z3546,(R Z7690 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z4795 u117 117),Z909,Z909⟩,⟨Z1767,Z5623,Z1767,Z1767⟩,⟨Z2652,Z6812,Z2652,Z2652⟩⟩,⟨⟨(R Z294 u78 78),Z4236,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1158 71),Z5209,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5768,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7018 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z482,Z4442,Z482,Z482⟩,⟨(R Z1364 u28 28),Z5312,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2186 u108 108),Z5958,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3341,(R Z7375 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4631,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u93 Z1583 93),Z5437,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2430,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2430,Z2430⟩,⟨Z3609,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z4839,Z969,Z969⟩,⟨Z1813,(R Z5643 u117 117),Z1813,Z1813⟩,⟨(R (R Z2692 u20 20) u56 56),Z6850,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4267,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5242,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),Z5794,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3045 121),Z7075,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z515,Z4474,Z515,Z515⟩,⟨Z1421,Z5346,Z1421,Z1421⟩,⟨Z2233,Z6046,Z2233,Z2233⟩,⟨Z3425,Z7469,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z774 14),Z4666,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1634,(R Z5469 u117 117),Z1634,Z1634⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6702 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3649,(R Z7815 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4869,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1839 u44 44),Z5679,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2843,(R (R (R Z6879 u44 44) u108 108) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z369 71),Z4307,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5818,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7217 u28 28),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z557,Z4510,Z557,Z557⟩,⟨Z1439,Z5377,Z1439,Z1439⟩,⟨Z2330,Z6138,Z2330,Z2330⟩,⟨Z3456,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),Z4689,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1678 1),Z5488,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2521 57),(R (R Z6744 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),Z4774,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1749 102),Z5596,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2617,Z6786,Z2617,Z2617⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4196,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),Z5193,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z1951 102),Z5707,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4354 u117 117),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1328,(R Z5294 u117 117),Z1328,Z1328⟩,⟨(R u121 Z2125 121),(R Z5849 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7287 u44 44) u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4599,Z599,Z599⟩,⟨(R u126 Z1544 126),(R Z5404 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2407,Z6430,Z2407,Z2407⟩,⟨Z3563,(R (R Z7708 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4807,Z935,Z935⟩,⟨Z1787,Z5627,Z1787,Z1787⟩,⟨Z2659,Z6818,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),Z4245,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5214,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z5774,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7038,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z489 u78 78),Z4448,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1373,Z5318,Z1373,Z1373⟩,⟨Z2200,(R Z5990 u28 28),Z2200,Z2200⟩,⟨Z3357,(R (R (R Z7393 u44 44) u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),Z4643,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1590 93),Z5444,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2439,(R (R Z6586 u44 44) u108 108),Z2439,Z2439⟩,⟨Z3614,(R (R Z7778 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3959 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),(R Z4845 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1817,Z5664,Z1817,Z1817⟩,⟨Z2731,(R (R Z6859 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z341 7),Z4279,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5248,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2023 71),(R Z5798 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),Z7115,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z523,Z4489,Z523,Z523⟩,⟨Z1426,Z5351,Z1426,Z1426⟩,⟨(R Z2238 u108 108),Z6066,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3433,(R Z7477 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z801,Z4671,Z801,Z801⟩,⟨Z1649,Z5474,Z1649,Z1649⟩,⟨Z2484,Z6717,Z2484,Z2484⟩,⟨Z3665,(R (R Z7827 u44 44) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4023,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1060 93),Z4875,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1851,(R Z5683 u117 117),Z1851,Z1851⟩,⟨(R u120 Z2858 120),Z6888,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4318,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1265 121),Z5276,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2074,(R Z5824 u117 117),Z2074,Z2074⟩,⟨(R u126 Z3205 126),(R (R Z7244 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4566,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1475 93),Z5382,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2339,Z6158,Z2339,Z2339⟩,⟨Z3491,(R (R Z7608 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z5493,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6756,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z4779,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1753,Z5611,Z1753,Z1753⟩,⟨Z2626,Z6794,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4206,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5199,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1959 102),(R Z5757 u117 117),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2952 121),Z6979,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u14 Z458 14),Z4364,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1339,(R Z5299 u117 117),Z1339,Z1339⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5856,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3321,Z7295,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z653 14),(R Z4606 u117 117),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1560,Z5411,Z1560,Z1560⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,⟨Z3569,(R Z7735 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z4828,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1793,Z5632,Z1793,Z1793⟩,⟨(R Z2663 u116 116),Z6826,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4252,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5218 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z5779 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z7056,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4454 u117 117),Z493,Z493⟩,⟨Z1379,Z5322,Z1379,Z1379⟩,⟨Z2209,Z6010,Z2209,Z2209⟩,⟨Z3375,(R (R Z7440 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4648,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u79 79),(R Z5450 u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2450 u79 79),(R Z6622 u116 116),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3619,(R (R Z7799 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),Z4860,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,(R Z5668 u117 117),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6868,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4290,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5252,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5803 u117 117),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3059 121),(R (R Z7148 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4494,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1430,Z5357,Z1430,Z1430⟩,⟨Z2295,(R (R Z6086 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3441,(R Z7486 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4675,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R Z1657 u128 128),Z5479,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6722,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3708,(R Z7832 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4030,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,Z4883,Z1079,Z1079⟩,⟨(R Z1867 u116 116),Z5688,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2877 u117 117),(R (R Z6897 u44 44) u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4329,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5280,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2086 57),Z5831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z577,(R Z4574 u117 117),Z577,Z577⟩,⟨(R u93 Z1487 93),Z5389,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2346 u125 125),(R (R Z6334 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3503,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),Z4707,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z5498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2567 54),Z6764,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z4787,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1757 102),Z5616,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2634,Z6806,Z2634,Z2634⟩⟩,⟨⟨(R Z270 u38 38),Z4229,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1143 7),Z5203,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1968 102),Z5762,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2957 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z470,Z4431,Z470,Z470⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5864 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3333,(R Z7305 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4623,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R Z1577 u29 29),Z5433,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2420,(R Z6538 u28 28),Z2420,Z2420⟩,⟨Z3575,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),Z4832,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1799,Z5638,Z1799,Z1799⟩,⟨Z2674,(R Z6842 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4262,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1196,Z5238,Z1196,Z1196⟩,⟨(R u71 Z2010 71),Z5788,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3031 57),Z7069,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z500,Z4464,Z500,Z500⟩,⟨Z1390,Z5340,Z1390,Z1390⟩,⟨(R Z2214 u44 44),Z6030,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3386,(R Z7450 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z762 14),Z4654,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5465,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6646 u116 116),Z2454,Z2454⟩,⟨Z3642,Z7809,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3999,Z88,Z88⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4864 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1830,Z5673,Z1830,Z1830⟩,⟨Z2836,(R Z6872 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z365 71),Z4295,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5257,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2061,Z5810,Z2061,Z2061⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7167 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z546,(R Z4499 u117 117),Z546,Z546⟩,⟨(R u84 Z1435 84),Z5362,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6118,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z809 u79 79),(R Z4680 u117 117),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u1 Z1666 1),Z5483,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6733,Z2507,Z2507⟩,⟨Z3716,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4042,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u54 Z1092 54),Z4889,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6923,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4338,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5285,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2099 57),Z5838,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7263 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z586,Z4583,Z586,Z586⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5393 u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6358,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3521,(R (R Z7663 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z873,(R Z4718 u117 117),Z873,Z873⟩,⟨Z1726,(R Z5505 u117 117),Z1726,Z1726⟩,⟨(R u54 Z2579 54),Z6771,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z886 u20 20),Z4769,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1743 102),Z5592,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2611 u118 118),(R Z6777 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z194,Z4191,Z194,Z194⟩,⟨(R Z1124 u118 118),Z4897,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z1899 102),Z5701,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2941 57),Z6939,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z446 14),Z4350,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5291,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5845,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7276 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z596 u108 108),Z4592,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5399 u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2402,Z6398,Z2402,Z2402⟩,⟨Z3547,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,Z4797,Z915,Z915⟩,⟨Z1773,Z5624,Z1773,Z1773⟩,⟨Z2655,(R (R Z6814 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z303 7),(R Z4237 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1161 71),Z5210,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5769,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7020 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z486,Z4443,Z486,Z486⟩,⟨(R Z1365 u28 28),Z5314,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨Z3351,(R (R Z7379 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),Z4632,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,Z5438,Z1584,Z1584⟩,⟨Z2432,(R (R Z6562 u28 28) u116 116),Z2432,Z2432⟩,⟨Z3610,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z61,Z3947,Z61,Z61⟩,⟨(R u84 Z997 84),Z4840,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1814,Z5646,Z1814,Z1814⟩,⟨(R u54 Z2720 54),(R (R Z6852 u44 44) u108 108),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u7 Z338 7),Z4274,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5243 u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),Z5795,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R (R Z7078 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z518,Z4478,Z518,Z518⟩,⟨(R u84 Z1422 84),Z5347,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2234,Z6050,Z2234,Z2234⟩,⟨Z3427,(R (R Z7470 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z775,Z4667,Z775,Z775⟩,⟨Z1637,Z5471,Z1637,Z1637⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6710 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3656,(R (R Z7819 u44 44) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4014,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),Z4870,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1842 u44 44),Z5680,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2848 u56 56),(R (R Z6880 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4308,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),Z5272,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5821,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7218,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4554,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1440 84),(R Z5378 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2332,Z6142,Z2332,Z2332⟩,⟨Z3458,(R Z7594 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z825 1),Z4691,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6751,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),Z4775,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1750 102),Z5597,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2619,Z6788,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),Z5195,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u102 Z1952 102),Z5753,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6967 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4355 u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1336,Z5296,Z1336,Z1336⟩,⟨(R u121 Z2126 121),Z5852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R (R (R Z7288 u44 44) u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z625 u29 29),Z4601,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1553,Z5406,Z1553,Z1553⟩,⟨Z2408,(R (R Z6434 u44 44) u108 108),Z2408,Z2408⟩,⟨Z3564,(R (R Z7714 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z4808,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,(R Z5628 u117 117),Z1788,Z1788⟩,⟨(R Z2660 u116 116),Z6820,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4246,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5215,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),(R Z5775 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z7043 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z490,Z4450,Z490,Z490⟩,⟨Z1374,Z5319,Z1374,Z1374⟩,⟨Z2202,Z5998,Z2202,Z2202⟩,⟨Z3359,(R Z7409 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),Z4644,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1592 93),Z5446,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2441,(R Z6594 u116 116),Z2441,Z2441⟩,⟨Z3615,(R (R Z7783 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),Z4847,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨Z2735,Z6860,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),Z4282,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1217 120),Z5249,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨(R u121 Z3056 121),(R (R Z7124 u44 44) u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z529,Z4490,Z529,Z529⟩,⟨Z1427,Z5354,Z1427,Z1427⟩,⟨(R Z2239 u108 108),Z6070,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3434,(R Z7481 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z802,Z4672,Z802,Z802⟩,⟨(R Z1654 u128 128),Z5475,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2489,Z6718,Z2489,Z2489⟩,⟨Z3689,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,⟨(R Z1072 u117 117),Z4876,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1857,Z5685,Z1857,Z1857⟩,⟨(R u120 Z2859 120),Z6889,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4319,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5277,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u120 Z2075 120),Z5826,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3206 126),(R Z7249 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z573,Z4567,Z573,Z573⟩,⟨(R u93 Z1476 93),Z5383,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2342 u125 125),(R Z6162 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3498,(R (R Z7614 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z4780 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,Z5612,Z1754,Z1754⟩,⟨Z2629,Z6795,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4207,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5200,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1961 102),Z5759,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2953 121),(R (R Z6988 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4366,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1340,Z5301,Z1340,Z1340⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5858 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3322,Z7298,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z654 14),Z4614,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1562,(R Z5413 u117 117),Z1562,Z1562⟩,⟨Z2413,(R (R Z6478 u44 44) u108 108),Z2413,Z2413⟩,⟨Z3570,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z4829,Z943,Z943⟩,⟨Z1794,Z5633,Z1794,Z1794⟩,⟨(R Z2664 u116 116),Z6832,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4253,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z5220,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z5782,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7059,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z496,(R Z4455 u117 117),Z496,Z496⟩,⟨Z1384,(R Z5323 u117 117),Z1384,Z1384⟩,⟨(R Z2210 u44 44),(R (R Z6014 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3382,(R Z7445 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),Z4649,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨(R Z2451 u79 79),Z6634,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3620,Z7803,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),Z4861,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1824,Z5670,Z1824,Z1824⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6869,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4291,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1223 120),Z5253,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5805,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z3060 121),(R (R Z7154 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z543,Z4495,Z543,Z543⟩,⟨(R u84 Z1431 84),Z5358,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,Z6090,Z2310,Z2310⟩,⟨Z3443,(R (R Z7508 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4676,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1658 u128 128),Z5480,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2504 u128 128),Z6724,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3710,(R Z7835 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4031,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,Z4884,Z1082,Z1082⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5689 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 Z2914 120),Z6910,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4330,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5281 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z5833 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,(R Z7254 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z580,(R Z4575 u117 117),Z580,Z580⟩,⟨(R u93 Z1490 93),Z5390,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2347 u125 125),(R Z6342 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3505,(R (R Z7639 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),(R Z4714 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5499 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2572 54),Z6766,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),Z4791,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1758,Z5617,Z1758,Z1758⟩,⟨Z2635,Z6807,Z2635,Z2635⟩⟩,⟨⟨(R u102 Z286 102),Z4231,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1146 7),(R Z5204 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5764 u117 117),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u121 Z2961 121),(R (R Z7005 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,Z4434,Z476,Z476⟩,⟨Z1358,Z5306,Z1358,Z1358⟩,⟨Z2180,Z5868,Z2180,Z2180⟩,⟨Z3334,Z7340,Z3334,Z3334⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4624,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R Z1579 u29 29),Z5434,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2423,(R Z6542 u28 28),Z2423,Z2423⟩,⟨Z3577,(R Z7751 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z4833,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1802,(R Z5639 u117 117),Z1802,Z1802⟩,⟨Z2680,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z334,Z4263,Z334,Z334⟩,⟨(R (R Z1204 u20 20) u56 56),Z5239,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2012 71),Z5789,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z7070,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,Z4466,Z503,Z503⟩,⟨Z1391,Z5342,Z1391,Z1391⟩,⟨Z2215,Z6034,Z2215,Z2215⟩,⟨Z3388,Z7461,Z3388,Z3388⟩⟩,⟨⟨(R u14 Z770 14),Z4655,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5466,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z6650,Z2463,Z2463⟩,⟨Z3644,(R (R Z7812 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4000,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4866,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1831,Z5674,Z1831,Z1831⟩,⟨Z2838,(R (R Z6874 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),(R Z4298 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5268,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u120 Z2062 120),(R Z5812 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z7168 u44 44) u108 108) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R Z4500 u117 117),Z547,Z547⟩,⟨Z1436,Z5373,Z1436,Z1436⟩,⟨(R (R Z2320 u46 46) u61 61),Z6126,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,(R Z7588 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z811,Z4686,Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z5484 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6735,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3718,(R Z7846 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4044,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u54 Z1095 54),(R Z4890 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1885,(R Z5694 u117 117),Z1885,Z1885⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6925,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4343,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5286,Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5839 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3254,Z7265,Z3254,Z3254⟩⟩,⟨⟨Z589,Z4584,Z589,Z589⟩,⟨(R (R u93 Z1498 93) u125 125),Z5395,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6362 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3522,(R Z7671 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z881,(R Z4719 u117 117),Z881,Z881⟩,⟨(R Z1733 u38 38),Z5588,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2584 u58 58),Z6772,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),Z4771,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1744 102),Z5593,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6783 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4192,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),(R Z4899 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u102 Z1902 102),(R Z5703 u117 117),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2945 57),(R (R Z6942 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u14 Z447 14),Z4351,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1322,Z5292,Z1322,Z1322⟩,⟨(R u121 Z2121 121),Z5846,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7277,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z597 u108 108),Z4594,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1539 126),Z5402,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2404,Z6422,Z2404,Z2404⟩,⟨Z3550,(R Z7694 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z4800,Z917,Z917⟩,⟨Z1779,Z5625,Z1779,Z1779⟩,⟨Z2657,Z6815,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),(R Z4239 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5212,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R Z5770 u117 117),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7025 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4446,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1366 u28 28),Z5315,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2188 u108 108),Z5978,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3352,(R Z7390 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4635 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1586,(R Z5439 u117 117),Z1586,Z1586⟩,⟨Z2433,(R Z6566 u28 28),Z2433,Z2433⟩,⟨Z3611,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),Z4843,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1815,(R Z5648 u117 117),Z1815,Z1815⟩,⟨(R u54 Z2722 54),Z6853,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4276,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),Z5245,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),Z5796,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),(R Z7080 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z519,Z4482,Z519,Z519⟩,⟨Z1423,(R Z5348 u117 117),Z1423,Z1423⟩,⟨(R Z2236 u108 108),Z6054,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3428,(R Z7472 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z777,Z4668,Z777,Z777⟩,⟨Z1638,Z5472,Z1638,Z1638⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6715,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3658,(R Z7821 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4018,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1051 93),Z4871,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1843 u44 44),Z5681,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2856 120),(R Z6881 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z387,Z4310,Z387,Z387⟩,⟨(R u57 Z1245 57),(R Z5273 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z5822,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7220,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4562,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1443,Z5380,Z1443,Z1443⟩,⟨Z2334,Z6150,Z2334,Z2334⟩,⟨Z3488,(R (R Z7601 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z827 1),(R Z4695 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),(R Z5490 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6752,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,Z4776,Z895,Z895⟩,⟨(R u102 Z1751 102),Z5608,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2620,(R (R Z6789 u44 44) u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4204,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5196,Z1129,Z1129⟩,⟨(R u102 Z1954 102),Z5754,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2949 121),Z6975,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z456,(R Z4356 u117 117),Z456,Z456⟩,⟨Z1337,Z5297,Z1337,Z1337⟩,⟨(R u121 Z2128 121),(R Z5853 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z7290 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z644 93),Z4602,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1558,Z5407,Z1558,Z1558⟩,⟨Z2409,(R Z6442 u116 116),Z2409,Z2409⟩,⟨Z3566,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z4809 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1790,Z5630,Z1790,Z1790⟩,⟨(R Z2661 u116 116),Z6822,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4247,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5216,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z5777,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R (R Z7049 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4451,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1375,Z5320,Z1375,Z1375⟩,⟨Z2204,Z6002,Z2204,Z2204⟩,⟨Z3372,(R Z7413 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z4646,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1594 93),Z5448,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2444,Z6602,Z2444,Z2444⟩,⟨Z3616,(R (R Z7791 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),Z4848,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨Z2738,Z6863,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z343 7),Z4283,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),Z5250,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,Z5801,Z2035,Z2035⟩,⟨(R u121 Z3057 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z535,Z4491,Z535,Z535⟩,⟨(R u84 Z1428 84),Z5355,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2240 u108 108),Z6074,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3437,(R (R Z7483 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z803,Z4673,Z803,Z803⟩,⟨(R Z1655 u128 128),Z5476,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2495,Z6719,Z2495,Z2495⟩,⟨Z3696,(R (R Z7829 u44 44) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z156,Z4026,Z156,Z156⟩,⟨Z1076,Z4877,Z1076,Z1076⟩,⟨(R (R Z1865 u108 108) u116 116),Z5686,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2860 120),Z6892,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4320,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1270 121),Z5278,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2076 120),Z5827,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3209 126),(R Z7250 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z574,Z4570,Z574,Z574⟩,⟨(R u93 Z1481 93),Z5384,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2344 u125 125),(R (R Z6218 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z5495 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u117 117),Z6758,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z4782,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1755 102),(R Z5613 u117 117),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2632,Z6797,Z2632,Z2632⟩⟩,⟨⟨Z247,Z4208,Z247,Z247⟩,⟨(R u7 Z1139 7),Z5201,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1963 102),Z5760,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2955 121),(R Z6994 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,Z4422,Z460,Z460⟩,⟨Z1341,Z5302,Z1341,Z1341⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5859 u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3323,Z7300,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z657 14),Z4616,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1563,(R Z5414 u117 117),Z1563,Z1563⟩,⟨Z2415,(R Z6486 u116 116),Z2415,Z2415⟩,⟨Z3572,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z4830,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1796,(R Z5634 u117 117),Z1796,Z1796⟩,⟨Z2668,(R (R Z6835 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z4254,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5235,Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z5784 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z7061,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z497,Z4462,Z497,Z497⟩,⟨Z1388,Z5325,Z1388,Z1388⟩,⟨(R Z2212 u44 44),(R Z6022 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3384,(R Z7446 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z758,Z4650,Z758,Z758⟩,⟨Z1614,Z5453,Z1614,Z1614⟩,⟨(R Z2452 u79 79),(R (R Z6638 u44 44) u108 108),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3632,(R Z7806 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),Z4862,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1825,Z5671,Z1825,Z1825⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6870 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4292,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),(R Z5254 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2055 u56 56),Z5806,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3069,Z7160,Z3069,Z3069⟩⟩,⟨⟨(R Z544 u79 79),(R Z4497 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1432,(R Z5359 u117 117),Z1432,Z1432⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6094 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,(R (R Z7518 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z4678 u117 117),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6727 u44 44) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3713,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4032,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1088,(R Z4885 u117 117),Z1088,Z1088⟩,⟨(R (R Z1869 u108 108) u116 116),Z5691,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z6913 u44 44) u108 108),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4331,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5283,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z5834 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7258,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z583,(R Z4576 u117 117),Z583,Z583⟩,⟨(R (R u93 Z1495 93) u125 125),Z5391,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2377 126),Z6350,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3506,(R Z7645 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z859,(R Z4715 u117 117),Z859,Z859⟩,⟨Z1706,Z5502,Z1706,Z1706⟩,⟨(R u54 Z2573 54),Z6767,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4793,Z907,Z907⟩,⟨Z1762,Z5619,Z1762,Z1762⟩,⟨Z2637,(R Z6808 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u102 Z289 102),Z4232,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1148 7),Z5206,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5766,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 Z2962 121),Z7009,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z480,Z4438,Z480,Z480⟩,⟨(R Z1362 u28 28),(R Z5308 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2183 u108 108),(R Z5871 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3337,Z7372,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4627,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u93 Z1580 93),Z5435,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2426,(R Z6546 u28 28),Z2426,Z2426⟩,⟨Z3579,(R (R Z7752 u28 28) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),(R Z4834 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1805,Z5641,Z1805,Z1805⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6845 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4264,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5240,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2013 71),Z5790,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R Z7072 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z512,Z4467,Z512,Z512⟩,⟨Z1392,Z5343,Z1392,Z1392⟩,⟨Z2228,Z6038,Z2228,Z2228⟩,⟨Z3422,(R (R Z7464 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z771 14),(R Z4658 u117 117),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5467,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6682 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3645,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4002,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4867,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1834,Z5675,Z1834,Z1834⟩,⟨Z2840,Z6875,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z367 71),(R Z4300 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1228 120),Z5269,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2064 120),(R Z5813 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7192 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4506,Z548,Z548⟩,⟨(R u84 Z1437 84),Z5374,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2321 u61 61),(R Z6130 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3452,(R Z7590 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),Z4687,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),Z5486,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),(R Z6738 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4046,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1105,Z4892,Z1105,Z1105⟩,⟨(R Z1893 u38 38),Z5696,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z6928 u44 44) u108 108),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4345,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5287,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z5841,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3255,(R (R Z7268 u44 44) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z593,Z4586,Z593,Z593⟩,⟨(R (R u93 Z1499 93) u125 125),Z5396,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6374,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3524,(R Z7676 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z882,Z4730,Z882,Z882⟩,⟨(R Z1735 u38 38),Z5589,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2596,Z6774,Z2596,Z2596⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31369 ok31369)
