import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s32344 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 702645114081869848) (lf 765694405930991638) (lf 90117)) (node (lf 53330676293661) (lf 9150395792063801491480) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953832472922519257092) (lf 864791189114060854) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175177957) (lf 1130493676355878932) (lf 16175177957) (lf 16175177957))) (node (node (lf 106507) (lf 94566456066059) (lf 891820485338775620) (lf 106507)) (node (lf 12282355879) (lf 774704903854850076) (lf 12282355879) (lf 12282355879)) (node (lf 13624688778) (lf 125351037075514) (lf 13624688778) (lf 13624688778)) (node (lf 974935) (lf 1130500274902138922) (lf 974935) (lf 974935))) (node (node (lf 7674638256168252833928) (lf 131948912001031) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 85769021243420) (lf 11745452199) (lf 11745452199)) (node (lf 14161584277) (lf 963880277192048712) (lf 14161584277) (lf 14161584277)) (node (lf 3326231) (lf 675614717875765256) (lf 3326231) (lf 3326231))) (node (node (lf 10330573011789929414664) (lf 117656200593419) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711688375) (lf 9150666019036560490540) (lf 16711688375) (lf 16711688375)) (node (lf 123710025162959) (lf 1080981565830152278) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162443) (lf 6051225687487578062860) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 83572212580376) (lf 6493974574551758274586) (lf 1204359)) (node (lf 864779649611399312) (lf 7379562404179991855128) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 7896134315035445444742) (lf 1008906378532192310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16108085454) (lf 1130514567211335702) (lf 16108085454) (lf 16108085454))) (node (node (lf 95118293049477) (lf 1008905281637974068) (lf 122052770775128) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 8264961085922410414108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1026943867054456890) (lf 6375989323) (lf 6375989323)) (node (lf 1941693) (lf 1130512371275055172) (lf 1941693) (lf 1941693))) (node (node (lf 29138736029715) (lf 105560230330379) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 810742496966901804) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 109958277054536) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162407) (lf 8191102041038283653128) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 1026943869403299936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 864790089602433076) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668560) (lf 131949851967578) (lf 140752589668560) (lf 140752589668560)) (node (lf 3318163) (lf 747674509863337996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 85765799510027) (lf 8191246169420499304480) (lf 2483134469)) (node (lf 15235080355) (lf 963853888912982040) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 1008906379203444790) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057660081) (lf 1130525562596212762) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81605370723245044590002182) (lf 100064886997046) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 864776895462899740) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 900825485704495168) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 138002668781648) (lf 3326211) (lf 3326211))) (node (node (lf 12147925125) (lf 1117002667811340360) (lf 12147925125) (lf 12147925125)) (node (lf 3691405331) (lf 1080958476085575724) (lf 3691405331) (lf 3691405331)) (node (lf 53332287234073) (lf 1080981565829988428) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244337) (lf 7674737322161552801800) (lf 3244337) (lf 3244337))) (node (node (lf 2214830093) (lf 9329164394) (lf 2214830093) (lf 2214830093)) (node (lf 8523309103) (lf 1026919677798481972) (lf 8523309103) (lf 8523309103)) (node (lf 1603338648727339044) (lf 1130488177992351752) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162479) (lf 6272586620770541846548) (lf 3162479) (lf 3162479)))) (node (node (node (lf 188423) (lf 85771236130844) (lf 8191246172719034187814) (lf 188423)) (node (lf 12148121765) (lf 1026904284635807768) (lf 12148121765) (lf 12148121765)) (node (lf 110514207752328) (lf 105560230330426) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023635) (lf 1130496975964553252) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 109960223064122) (lf 2214731785) (lf 2214731785)) (node (lf 8707709974640019669132) (lf 900805695837372444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178546321) (lf 1026926274868363328) (lf 132505178546321) (lf 132505178546321)) (node (lf 3326221) (lf 5534689829625983565832) (lf 3326221) (lf 3326221))) (node (node (lf 7896026202252887867526) (lf 131948912148491) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 1080958476085723180) (lf 1499191) (lf 1499191)) (node (lf 630813) (lf 125352782102604) (lf 630813) (lf 630813)) (node (lf 3211583) (lf 6051198665889813790732) (lf 3211583) (lf 3211583))) (node (node (lf 846764701413179532) (lf 8264843990133075312664) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033730115) (lf 1026919679543509044) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238713250562086) (lf 1130491476795719692) (lf 13208400238713250562086) (lf 13208400238713250562086)) (node (lf 3473785) (lf 81370840498196) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 819738704393715736) (lf 882787996242837526) (lf 155659)) (node (lf 87046200935750735069642768) (lf 819738700165857304) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369576645) (lf 864791191127326774) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 1130512368053829652) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 98965375107124) (lf 909835982286176326) (lf 1155211)) (node (lf 1450151) (lf 810733699934355484) (lf 1450151) (lf 1450151)) (node (lf 44535388921869) (lf 8456339514) (lf 44535388921869) (lf 44535388921869)) (node (lf 136356019486902) (lf 138000118513706) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 5570207763) (lf 8456192011) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 8412724189696705167388) (lf 1450033) (lf 1450033)) (node (lf 1605780) (lf 109958276939848) (lf 1605780) (lf 1605780)) (node (lf 3195163) (lf 7674539163777948139528) (lf 3195163) (lf 3195163))) (node (node (lf 10268893333) (lf 125353386082394) (lf 10268893333) (lf 10268893333)) (node (lf 1581237) (lf 819754093328646196) (lf 1581237) (lf 1581237)) (node (lf 123160269340878) (lf 1026943867054456922) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211601) (lf 7305604284502109274124) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 1026904284635267083) (lf 6493992588950267789338) (lf 1335435)) (node (lf 1008911880453030032) (lf 8412580072309605793816) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 963883583311200390) (lf 100064014467126) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957436039342) (lf 137998776467478) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 774704907479523466) (lf 1080962875944468532) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 783720904639398026) (lf 819740902544556060) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 1080989262411497530) (lf 7449862223) (lf 7449862223)) (node (lf 17249018097) (lf 1130514570432561222) (lf 17249018097) (lf 17249018097))) (node (node (lf 10182728842672787832836) (lf 1116998270033264704) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607917) (lf 7379517379178834346028) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917328870719638) (lf 1008916274808094792) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3309863) (lf 7453250292487068925960) (lf 3309863) (lf 3309863))) (node (node (lf 10470252682) (lf 1117015861950873696) (lf 10470252682) (lf 10470252682)) (node (lf 12684992669) (lf 8855301945472603127860) (lf 12684992669) (lf 12684992669)) (node (lf 140752589553824) (lf 9150612004428334268512) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391845) (lf 7453277316283856453644) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 864776894657298443) (lf 1071944679627227168) (lf 9463472261)) (node (lf 1351717) (lf 83569997873176) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1026920779055136822) (lf 48933166948361) (lf 48933166948361)) (node (lf 1085498367919390896) (lf 1130494776672829472) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695889) (lf 1026920779927552054) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 8412580074508629049372) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1008911876090331200) (lf 62127843418185) (lf 62127843418185)) (node (lf 3383707) (lf 138004682096728) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 117657073008716) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 7896071249239915102252) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987383320) (lf 7114276940) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3375413) (lf 909801897425715208) (lf 3375413) (lf 3375413))) (node (node (lf 103914654638235) (lf 131949851967499) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581121) (lf 963869282344288308) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 1130496974085505032) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408241) (lf 6272613642368306118676) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 94561892663307) (lf 999890383050309670) (lf 1237127)) (node (lf 15369412773) (lf 83571340165144) (lf 15369412773) (lf 15369412773)) (node (lf 50033081294923) (lf 109956263641146) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056371) (lf 1130517866685792292) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 117653516009483) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 1026906483658948636) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360086160) (lf 105561572720704) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3260687) (lf 7674512142180183867400) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768341) (lf 136348770959436) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 8412679162496524402732) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 131949851967564) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440961) (lf 7231790286609372577804) (lf 3440961) (lf 3440961))) (node (node (lf 6375612447) (lf 9150287705672744402968) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 864791188308705334) (lf 13624713411) (lf 13624713411)) (node (lf 8121098345) (lf 1130500272888872972) (lf 8121098345) (lf 8121098345)) (node (lf 3219847) (lf 6272613643467817746454) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 864774700399067160) (lf 8781541974282720559126) (lf 548899)) (node (lf 106113677893785) (lf 819738703521300504) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026930679425286276) (lf 900819987072614454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523751535) (lf 1130534358286712852) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 900818890580885556) (lf 936857581124190278) (lf 1155085)) (node (lf 11879620745) (lf 8412526031313100505116) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 1080981565829988410) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161176) (lf 1130511270421233712) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 105562445021248) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 1008892086894460956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 8265105225299742343240) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 720650713075810312) (lf 3178785) (lf 3178785))) (node (node (lf 88520954912905) (lf 131950724382810) (lf 88520954912905) (lf 88520954912905)) (node (lf 2040001) (lf 819754095341912116) (lf 2040001) (lf 2040001)) (node (lf 53332690018385) (lf 123153758814298) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359063) (lf 693631315408535564) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 1080947480969019403) (lf 891797394520850458) (lf 1597603)) (node (lf 2886000675) (lf 7896107267041817853976) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 963870384271835190) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913457) (lf 1130494776270176282) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253969) (lf 100059450884103) (lf 253969) (lf 253969)) (node (lf 95668988559498) (lf 963856087936090140) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040730831) (lf 136347495776314) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 138001997692998) (lf 17248821441) (lf 17248821441))) (node (node (lf 12147925139) (lf 109960223096904) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607889) (lf 8412535047308448284716) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 1026930674659786824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260715) (lf 7453277314084833198088) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 1080989264223535204) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362559519) (lf 900818887560986676) (lf 4362559519) (lf 4362559519)) (node (lf 6778806339) (lf 1080989263351119972) (lf 6778806339) (lf 6778806339)) (node (lf 3359079) (lf 909804096448970764) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 85771235721244) (lf 7453277329477995986980) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 963853889181499416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874249) (lf 1080963974583681078) (lf 57729796874249) (lf 57729796874249)) (node (lf 974947) (lf 1130512368859136032) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 1080963975187660854) (lf 1695879) (lf 1695879)) (node (lf 103915728511117) (lf 900805692481929244) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901283135817486237712) (lf 1116998268757835840) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260681) (lf 5460866824533992112136) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 123151745384459) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 900814488574951468) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107521051) (lf 1026943867054456908) (lf 6107521051) (lf 6107521051)) (node (lf 3522869) (lf 999873890375893000) (lf 3522869) (lf 3522869))) (node (node (lf 88521223348365) (lf 6641530511643681980440) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559201) (lf 1026919677798596660) (lf 12953559201) (lf 12953559201)) (node (lf 1062975421309026468) (lf 1130517864806744072) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539313) (lf 6494019607249497178132) (lf 3539313) (lf 3539313)))) (node (node (node (lf 40133852209157) (lf 963864884028997643) (lf 7453367404769078444074) (lf 40133852209157)) (node (lf 125905692565637) (lf 1008889887871205400) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1026930672914726970) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126035161941164210) (lf 1130496976098770982) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11879456909) (lf 123154631229498) (lf 11879456909) (lf 11879456909)) (node (lf 385067) (lf 85770363306012) (lf 385067) (lf 385067)) (node (lf 1728595) (lf 8855464081656258527296) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 5682272789415183171592) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233367) (lf 117656804606038) (lf 48930482233367) (lf 48930482233367)) (node (lf 16577388711) (lf 1080958476085837868) (lf 16577388711) (lf 16577388711)) (node (lf 69825364451415) (lf 117654858448982) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227973) (lf 666609716570521612) (lf 3227973) (lf 3227973))) (node (node (lf 253975) (lf 7895981166252251250712) (lf 253975) (lf 253975)) (node (lf 14161600707) (lf 100061598400566) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 1130517865075179532) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408255) (lf 6272631657866327261206) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 83572212465688) (lf 999881587628425238) (lf 1204357)) (node (lf 123708011454621) (lf 83568923983896) (lf 123708011454621) (lf 123708011454621)) (node (lf 5839052867) (lf 8855337975369133785142) (lf 5839052867) (lf 5839052867)) (node (lf 7449960495) (lf 1130494776001740822) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000833945388945089052676) (lf 98961147199499) (lf 999907975907491910) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 7379517370382741323804) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 7114276922) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 138000521166896) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 105562445135936) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 1080949679992946716) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 9150548940839411433544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293473) (lf 738665111585325064) (lf 3293473) (lf 3293473))) (node (node (lf 1269787) (lf 8456454151) (lf 1269787) (lf 1269787)) (node (lf 3959840811) (lf 98962086772788) (lf 3959840811) (lf 3959840811)) (node (lf 141302345490641) (lf 125352782102618) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195229) (lf 7453205258689818394636) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1409359877) (lf 774704907143184412) (lf 747685506053357600) (lf 1409359877)) (node (lf 12013838499) (lf 900803495471939608) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1080963973643976758) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792662138928) (lf 1130512368456482842) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 647179) (lf 100064618446902) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 85769020981276) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 900825483691229248) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 1130525565817438282) (lf 3227907) (lf 3227907))) (node (node (lf 10268876933) (lf 1008916276754251848) (lf 10268876933) (lf 10268876933)) (node (lf 3959857203) (lf 900814488306401324) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 117653784674380) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457325) (lf 7674728314962298044424) (lf 3457325) (lf 3457325))) (node (node (lf 1946378261) (lf 131950724382826) (lf 1946378261) (lf 1946378261)) (node (lf 8523358263) (lf 900818889976905780) (lf 8523358263) (lf 8523358263)) (node (lf 125359560868002) (lf 1117024657439916144) (lf 125359560868002) (lf 125359560868002)) (node (lf 3359083) (lf 6272568606372032331796) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 85771235967004) (lf 6494019617145101828134) (lf 13221666949)) (node (lf 15369281699) (lf 8855401009271242670104) (lf 15369281699) (lf 15369281699)) (node (lf 110514274869385) (lf 963875879145439290) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 1130525562998865952) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 100064618856502) (lf 1140957193) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 8412616103305648078876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178595529) (lf 963875880487796800) (lf 132505178595529) (lf 132505178595529)) (node (lf 3195149) (lf 7453115184498247565320) (lf 3195149) (lf 3195149))) (node (node (lf 118209782161559) (lf 125353654517836) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058213) (lf 963864884029259820) (lf 12685058213) (lf 12685058213)) (node (lf 745549) (lf 123153758814284) (lf 745549) (lf 745549)) (node (lf 3391803) (lf 1071931485487693832) (lf 3391803) (lf 3391803))) (node (node (lf 720662262378037388) (lf 7379400274593406222360) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197630113) (lf 98964502954036) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047012391) (lf 1130534357481406472) (lf 7047012391) (lf 7047012391)) (node (lf 3375481) (lf 891794095985967124) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205143287027277830) (lf 1008900883591462956) (lf 891809489148756016) (lf 9740205143287027277830)) (node (lf 3691372583) (lf 774704901707366428) (lf 3691372583) (lf 3691372583)) (node (lf 99740291233317385788735498) (lf 109959619084346) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 1130517866820010022) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 7114014727) (lf 14026940553) (lf 14026940553)) (node (lf 909359) (lf 8855401011470265925660) (lf 909359) (lf 909359)) (node (lf 1728707) (lf 105561572851776) (lf 1728707) (lf 1728707)) (node (lf 3211543) (lf 6493929528659879837704) (lf 3211543) (lf 3211543))) (node (node (lf 48929945329673) (lf 1026938371845161046) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953510069) (lf 1026915281496997932) (lf 12953510069) (lf 12953510069)) (node (lf 105784551419033653416149022) (lf 9150593984532266614870) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227975) (lf 5682272791614206427148) (lf 3227975) (lf 3227975))) (node (node (lf 18144022470681) (lf 7379508360984463310872) (lf 18144022470681) (lf 18144022470681)) (node (lf 1613893) (lf 1080963973643714614) (lf 1613893) (lf 1613893)) (node (lf 58830516477995) (lf 1130534357749841932) (lf 58830516477995) (lf 58830516477995)) (node (lf 117656804573195) (lf 8191102048734865047574) (lf 117656804573195) (lf 117656804573195)))))) (node (node (node (node (node (lf 155653) (lf 774702701744422923) (lf 765694407004733462) (lf 155653)) (node (lf 35736342700049) (lf 810731504266543128) (lf 35736342700049) (lf 35736342700049)) (node (lf 13490495683) (lf 7896071254737473241142) (lf 13490495683) (lf 13490495683)) (node (lf 16175177901) (lf 1130494775867523092) (lf 16175177901) (lf 16175177901))) (node (node (lf 221195) (lf 819754091852234763) (lf 936856480538820676) (lf 221195)) (node (lf 819750800901554310) (lf 810733698726395932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263322349706) (lf 7114162234) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130775) (lf 1130512369530224682) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 131948912001035) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 1080949679992815644) (lf 16040452267) (lf 16040452267)) (node (lf 1720516) (lf 109957203198024) (lf 1720516) (lf 1720516)) (node (lf 3408153) (lf 5903651732698609958920) (lf 3408153) (lf 3408153))) (node (node (lf 10330573015638421454856) (lf 123154362794074) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1499289) (lf 1080958477025542188) (lf 1499289) (lf 1499289)) (node (lf 123160269340878) (lf 117656200757334) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195211) (lf 6125012663782550487052) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 1008889888475185176) (lf 7305631313796454940698) (lf 1335431)) (node (lf 1008894837687255184) (lf 864774696439644184) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 927851487757353094) (lf 1026920777310109750) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16108085422) (lf 1130517865746268182) (lf 16108085422) (lf 16108085422))) (node (node (lf 6346382602072256233604) (lf 1026919680147488820) (lf 130849266532440) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 8412535038512355262492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 123152416636986) (lf 7449731147) (lf 7449731147)) (node (lf 140754267504828) (lf 1130514570298343492) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 29139004465171) (lf 105562445267008) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 810742499382820908) (lf 12953460909) (lf 12953460909)) (node (lf 135804653068487) (lf 1080973869248626760) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211559) (lf 747672311913824264) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 123154362876000) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 7896071253637961613364) (lf 12953559197) (lf 12953559197)) (node (lf 123709957996704) (lf 136347898544218) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342687) (lf 6494019602851450667020) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483200005) (lf 85771235573788) (lf 891800694129475616) (lf 2483200005)) (node (lf 12013887651) (lf 83568924131352) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 1008906380545622070) (lf 57729796874309) (lf 57729796874309)) (node (lf 141303419117745) (lf 137999044902938) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187979) (lf 1008906381149601846) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 7896071240443822080028) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 900825487046672448) (lf 44535523156041) (lf 44535523156041)) (node (lf 3482023) (lf 1130534362313244752) (lf 3482023) (lf 3482023))) (node (node (lf 6641530511650192507012) (lf 109960223506504) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 1116987273641410604) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 117656200593484) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260721) (lf 891787498916200456) (lf 3260721) (lf 3260721))) (node (node (lf 1946329101) (lf 1117024658043895920) (lf 1946329101) (lf 1946329101)) (node (lf 8523309087) (lf 98963160662068) (lf 8523309087) (lf 8523309087)) (node (lf 1603336999258325028) (lf 1130491476527284232) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 6493947549655459119124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 810742500255236140) (lf 891803992664358950) (lf 319495)) (node (lf 11611185285) (lf 83569997987864) (lf 11611185285) (lf 11611185285)) (node (lf 114362699792520) (lf 1080969471201902650) (lf 114362699792520) (lf 114362699792520)) (node (lf 2023603) (lf 1130500274499485732) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 109955995090955) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488437388) (lf 963856087936237596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353681) (lf 105560230543424) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162383) (lf 5682263782215928414216) (lf 3162383) (lf 3162383))) (node (node (lf 963870386017198214) (lf 131950724382796) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3691405351) (lf 1116987273641558060) (lf 3691405351) (lf 3691405351)) (node (lf 1567305452923486236) (lf 131948912394316) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3277119) (lf 6124985642184786214924) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 8412417942723020161048) (lf 2214846491) (lf 2214846491)) (node (lf 5570601027) (lf 98964503085108) (lf 5570601027) (lf 5570601027)) (node (lf 7584161893) (lf 1130493675819008012) (lf 7584161893) (lf 7584161893)) (node (lf 3506553) (lf 6272586621870053474326) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 83571943882776) (lf 891795195497594902) (lf 286731)) (node (lf 87046201075363972919820304) (lf 819738701105381400) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490495621) (lf 9150449851752004452406) (lf 13490495621) (lf 13490495621)) (node (lf 7584211051) (lf 1130514567077117972) (lf 7584211051) (lf 7584211051))) (node (node (lf 1269899) (lf 864790088797028363) (lf 909835983359918150) (lf 1269899)) (node (lf 11879637129) (lf 7896017197248293535772) (lf 11879637129) (lf 11879637129)) (node (lf 5167996997) (lf 117653784674362) (lf 5167996997) (lf 5167996997)) (node (lf 2039929) (lf 1130525563669954602) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 9329164346) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 1008892085552283676) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 1080973869248512072) (lf 1761367) (lf 1761367)) (node (lf 3244315) (lf 693629115311538184) (lf 3244315) (lf 3244315))) (node (node (lf 88520954929289) (lf 125351037190155) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482905) (lf 7896026217641687826484) (lf 1482905) (lf 1482905)) (node (lf 14967029966) (lf 123152416637018) (lf 14967029966) (lf 14967029966)) (node (lf 3244369) (lf 7453178237092054122508) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 83572212711448) (lf 6272640667264605274138) (lf 1597579)) (node (lf 1335331) (lf 864774698452910104) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 963870381855916086) (lf 1646665) (lf 1646665)) (node (lf 16040706222) (lf 1130534358420930582) (lf 16040706222) (lf 16040706222))) (node (node (lf 774704907278172292) (lf 1116991672695062580) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 783720904639398026) (lf 864776894657544220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 1117018059967332410) (lf 14027448523) (lf 14027448523)) (node (lf 17249018081) (lf 1130517868967493702) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876947) (lf 105562176995392) (lf 10268876947) (lf 10268876947)) (node (lf 132503030833297) (lf 819749695282135084) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951382) (lf 9150593976835685220424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162411) (lf 765686709349597192) (lf 3162411) (lf 3162411))) (node (node (lf 85772310036618) (lf 123154363039840) (lf 85772310036618) (lf 85772310036618)) (node (lf 864795044384964764) (lf 864790092957876276) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1859683) (lf 1026943868799320160) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 792710507210866700) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 864776899690758172) (lf 6272640672762163413028) (lf 10000343173)) (node (lf 55528894275619) (lf 1080947480969445400) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 1080963973644107830) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445818464107209818288) (lf 1130496975696117792) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1433739) (lf 100064618692662) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 864776897476165660) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 1026926274868248640) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 138003608305758) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 6040420359) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 864785692495446060) (lf 12282388627) (lf 12282388627)) (node (lf 6376087635) (lf 131948912263244) (lf 6376087635) (lf 6376087635)) (node (lf 3391797) (lf 909801898499457032) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 136348502573176) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362477601) (lf 8412679166894570913844) (lf 4362477601) (lf 4362477601)) (node (lf 129757741859012) (lf 1130500272620437512) (lf 129757741859012) (lf 129757741859012)) (node (lf 3441009) (lf 720657310145576980) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 94567328596012) (lf 91266445148198) (lf 1368199)) (node (lf 15369281669) (lf 8412724187497681911832) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 963880277192015930) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 117657073008698) (lf 5436219409) (lf 5436219409)) (node (lf 401455) (lf 85769021128732) (lf 401455) (lf 401455)) (node (lf 1080987069898670224) (lf 8412724209487914467392) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293455) (lf 666607517547266056) (lf 3293455) (lf 3293455))) (node (node (lf 13745439023113) (lf 9060728908) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388647) (lf 963864886713696300) (lf 12282388647) (lf 12282388647)) (node (lf 69825498701911) (lf 136347898544204) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473729) (lf 7305577262904345001996) (lf 3473729) (lf 3473729))) (node (node (lf 2080595991) (lf 6641602569237720039448) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 900819985864540214) (lf 14161584323) (lf 14161584323)) (node (lf 7584161865) (lf 1130511268005314572) (lf 7584161865) (lf 7584161865)) (node (lf 3416479) (lf 720658409657204758) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774695634010123) (lf 936831191771381782) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 864774695634288664) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 1130488178931875862) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 24740152582149) (lf 900818890849321012) (lf 999907975236354118) (lf 24740152582149)) (node (lf 1351817) (lf 810733703289798684) (lf 1351817) (lf 1351817)) (node (lf 5436448781) (lf 117656200593466) (lf 5436448781) (lf 5436448781)) (node (lf 206716307046488) (lf 1130512369932877872) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161191059) (lf 963875882433953856) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 1026906484061798428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641470535) (lf 8412679177889687191624) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211553) (lf 8191075019440519381000) (lf 3211553) (lf 3211553))) (node (node (lf 10805780629) (lf 136348502523994) (lf 10805780629) (lf 10805780629)) (node (lf 16711688345) (lf 819754096684089396) (lf 16711688345) (lf 16711688345)) (node (lf 53332690018337) (lf 125351439925338) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227993) (lf 8781343810401557757964) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 1116976279532273688) (lf 84669375381530) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 900803494398197784) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 1008906378532306998) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 1130496975293464602) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 100064886734902) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 85767947239452) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 8456585274) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 1130534361642156102) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657349) (lf 963880280480464968) (lf 86321931657349) (lf 86321931657349)) (node (lf 8855301943827497320592) (lf 819749697295401004) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348809) (lf 1080973869248757832) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309867) (lf 792708307113869320) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 1117018060974129252) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523358267) (lf 8265042163909842763828) (lf 8523358267) (lf 8523358267)) (node (lf 876643) (lf 1117024657037197418) (lf 876643) (lf 876643)) (node (lf 3408231) (lf 76972793987084) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 963856091224653852) (lf 792723701350400036) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 8265105198911463276568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745161) (lf 1116992771602710582) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 1130514567882424352) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 1080963975456096310) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 7896107269240841109532) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 105561572606016) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293449) (lf 5682227753418909384712) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 123154631229516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 7896107278036934131756) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 123152416637004) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 74773770731528) (lf 3359031) (lf 3359031))) (node (node (lf 103914654638229) (lf 6715317487938654404632) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557105825) (lf 98963160776756) (lf 106115557105825) (lf 106115557105825)) (node (lf 129757741613220) (lf 137997836812296) (lf 129757741613220) (lf 129757741613220)) (node (lf 3359091) (lf 7453250299084138692628) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9739988966106397196292) (lf 963864887586111532) (lf 891806191687614506) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 1026904285038542872) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 109958276907066) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 1130500274633703462) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 125353386082362) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 963856088204754972) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1026926276613275712) (lf 6107619411) (lf 6107619411)) (node (lf 3227925) (lf 5903633718300100444168) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346057) (lf 117657073041494) (lf 48929945346057) (lf 48929945346057)) (node (lf 16577388695) (lf 94566456442924) (lf 16577388695) (lf 16577388695)) (node (lf 69825364451407) (lf 1080981565830021206) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342661) (lf 8191020978444014092300) (lf 3342661) (lf 3342661))) (node (node (lf 6375596055) (lf 8412490000317058220056) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1008906378532044854) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642313) (lf 137998105247756) (lf 66528037642313) (lf 66528037642313)) (node (lf 3441023) (lf 738672808166719510) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 963853892201398296) (lf 1071939182069088278) (lf 1335429)) (node (lf 123705863905425) (lf 1026904284635545624) (lf 123705863905425) (lf 123705863905425)) (node (lf 5839118407) (lf 900819989488533558) (lf 5839118407) (lf 5839118407)) (node (lf 69826438324303) (lf 1130496975025029142) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 98965375254580) (lf 111057654448202) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 819740899189112860) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 131948912263226) (lf 6376005711) (lf 6376005711)) (node (lf 2056381) (lf 1130525564072607792) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 1008911878707740736) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 85770363551772) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 963880279876485192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178789) (lf 6494001586253917896712) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 9060728922) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959775259) (lf 1008905279020417076) (lf 3959775259) (lf 3959775259)) (node (lf 123710025113761) (lf 131948912394330) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162463) (lf 7453223273088327909388) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483101701) (lf 810733703893778460) (lf 7453250305681208459296) (lf 2483101701)) (node (lf 15235063971) (lf 8855337958876459368472) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 1116992771199811638) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657386792661942320) (lf 1130514567479771162) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385055) (lf 100064886882358) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1080949679992553500) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7896107289032050409536) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 138002266128458) (lf 3260675) (lf 3260675))) (node (node (lf 12147957909) (lf 1026930675263766600) (lf 12147957909) (lf 12147957909)) (node (lf 3557187603) (lf 94563100737580) (lf 3557187603) (lf 3557187603)) (node (lf 48934106505241) (lf 1008923970718318668) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522861) (lf 882780299661443080) (lf 3522861) (lf 3522861))) (node (node (lf 1946378253) (lf 136348770959466) (lf 1946378253) (lf 1946378253)) (node (lf 8523358255) (lf 963869282075770932) (lf 8523358255) (lf 8523358255)) (node (lf 1876069) (lf 1130480481410842632) (lf 1876069) (lf 1876069)) (node (lf 3391851) (lf 7453160227091591118868) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 1080949681536499740) (lf 7453250308979743342630) (lf 13221798021)) (node (lf 99517413499043) (lf 9150548914451132366872) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614601) (lf 105559156588602) (lf 114912455614601) (lf 114912455614601)) (node (lf 1666396739890462770) (lf 137999447556128) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 100064887291958) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 900805694495195164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 8855401031261475225664) (lf 132506252353743) (lf 132506252353743)) (node (lf 3244301) (lf 7674476113383164837896) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 7114162187) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058197) (lf 94564040409132) (lf 12685058197) (lf 12685058197)) (node (lf 745501) (lf 125351439925324) (lf 745501) (lf 745501)) (node (lf 3440955) (lf 5534689831825006821388) (lf 3440955) (lf 3440955))) (node (node (lf 846764701413228692) (lf 702645109854011416) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027620096835744) (lf 8412724202890844700724) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7449665575) (lf 1130484879725854732) (lf 7449665575) (lf 7449665575)) (node (lf 3408249) (lf 891794097059708948) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490135177) (lf 1008900883859898412) (lf 891809490222497840) (lf 13490135177)) (node (lf 10846928735012479320070) (lf 7379472334386467536924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13826089154) (lf 117653516156986) (lf 13826089154) (lf 13826089154)) (node (lf 8121147447) (lf 137999850078246) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 9060565050) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 963856090620674076) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 9150666030031676768320) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 7305586267904576503816) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233353) (lf 1080981567373705302) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499317) (lf 1080958476085968940) (lf 1499317) (lf 1499317)) (node (lf 105785658228184424664121374) (lf 1008923972731666518) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260743) (lf 6272568601973985820684) (lf 3260743) (lf 3260743))) (node (node (lf 18143888220177) (lf 810731500911099928) (lf 18143888220177) (lf 18143888220177)) (node (lf 55530236715075) (lf 1116992771199549494) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545429098570) (lf 1130485979774369812) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 123154362793995) (lf 747680008495218710) (lf 123154362793995) (lf 123154362793995)))))) (node (node (node (node (node (lf 286725) (lf 774702708119928856) (lf 7305703369191469744150) (lf 286725)) (node (lf 53330676293657) (lf 819738698957897752) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571876035) (lf 864791190053584950) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676909) (lf 1130496974890811412) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 819754097556504628) (lf 936856481612562500) (lf 352267)) (node (lf 1368229) (lf 7084360458003596869660) (lf 1368229) (lf 1368229)) (node (lf 44535388921925) (lf 131948912148538) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 1130514568553513002) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 131950724382778) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1116978477548650524) (lf 16040452263) (lf 16040452263)) (node (lf 1720468) (lf 1008916274136842312) (lf 1720468) (lf 1720468)) (node (lf 3424537) (lf 6493947543058389352456) (lf 3424537) (lf 3424537))) (node (node (lf 88520954929301) (lf 123151745499147) (lf 88520954929301) (lf 88520954929301)) (node (lf 2039991) (lf 1116987274044571692) (lf 2039991) (lf 2039991)) (node (lf 15034212566) (lf 1080981566769725526) (lf 15034212566) (lf 15034212566)) (node (lf 3244363) (lf 6272586616372495335436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 1026904284635267079) (lf 720660609754202138) (lf 1597575)) (node (lf 1008911880453062808) (lf 7896071238244798824472) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 963880284776317062) (lf 100062672289846) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131957436039342) (lf 137998776336406) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 702640716170477700) (lf 1026919680415924276) (lf 1071978764487688286) (lf 702640716170477700)) (node (lf 90068884532267570048622602) (lf 819740901202378780) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 123153758814266) (lf 6375989319) (lf 6375989319)) (node (lf 8523735135) (lf 138001863344196) (lf 8523735135) (lf 8523735135))) (node (node (lf 29139004497941) (lf 1080969472745799744) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 819749694074175532) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 1117002666804461640) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227943) (lf 6494019600652427411464) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 123154631311456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058221) (lf 864790090541957172) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668512) (lf 1026943867457142880) (lf 140752589668512) (lf 140752589668512)) (node (lf 3514795) (lf 7453250294686092181516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 864776894657298439) (lf 999887084515426336) (lf 4630683653)) (node (lf 15235113123) (lf 1008889885857775640) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 1026920777712959542) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731837136) (lf 1130534358689366042) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1187975) (lf 1008906381418037302) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 864776896402423836) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434573) (lf 963875879145537600) (lf 62127843434573) (lf 62127843434573)) (node (lf 3514795) (lf 138003608223832) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 109960491941960) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 94566456180780) (lf 12148170915) (lf 12148170915)) (node (lf 66526426767385) (lf 123151745499212) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309873) (lf 8191246156226359771144) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397525) (lf 131949851967495) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417493144888000542) (lf 1080962874132234292) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1603338648727093284) (lf 1130493675550572552) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309935) (lf 7305604288900155785236) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 909818391173873702) (lf 581639)) (node (lf 15369347237) (lf 1080947480969560088) (lf 15369347237) (lf 15369347237)) (node (lf 114362699776136) (lf 1116998268757737530) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056419) (lf 1130512369127571492) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 109960491499578) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 85767947386908) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 1080969471202115648) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3211535) (lf 5903624711100845686792) (lf 3211535) (lf 3211535))) (node (node (lf 963870385950048390) (lf 136348502523980) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 94566456328236) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 8456585292) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 6272559594774731063308) (lf 3309887) (lf 3309887))) (node (node (lf 2214846487) (lf 702645111867277336) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 9150666023434607001652) (lf 5033746499) (lf 5033746499)) (node (lf 8121032805) (lf 1130494775330652172) (lf 8121032805) (lf 8121032805)) (node (lf 3539321) (lf 693636811892932630) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 83566776221707) (lf 8191246163922941165590) (lf 286739)) (node (lf 87046201075363972919787536) (lf 8412535036313332006936) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571875973) (lf 900819986133090358) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574827) (lf 1130517865612050452) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1400971) (lf 864790093830291508) (lf 8781560015069509140550) (lf 1400971)) (node (lf 1368201) (lf 810733700873879580) (lf 1368201) (lf 1368201)) (node (lf 42336231399437) (lf 1026938369496236090) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264484952) (lf 138000118644778) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10134659219) (lf 900825487650652224) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 8855446047466539712540) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 1117002666804346952) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277083) (lf 693629116385280008) (lf 3277083) (lf 3277083))) (node (node (lf 10805780631) (lf 9329000538) (lf 10805780631) (lf 10805780631)) (node (lf 2039989) (lf 8264961099116549947444) (lf 2039989) (lf 2039989)) (node (lf 1843297) (lf 1080987063388209242) (lf 1843297) (lf 1843297)) (node (lf 3342673) (lf 693631314334793740) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 1080947480969019399) (lf 6494019610548032061466) (lf 1335443)) (node (lf 2617548835) (lf 864774699795087384) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 8412679167994082541622) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 1130491477735243802) (lf 1974385) (lf 1974385))) (node (node (lf 139275) (lf 98965107228724) (lf 139275) (lf 139275)) (node (lf 95669055742090) (lf 900805692213379100) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027448519) (lf 125352782102586) (lf 14027448519) (lf 14027448519)) (node (lf 17248952545) (lf 138001997561926) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339626131) (lf 105561572507659) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 7896026213243641315372) (lf 16174817457) (lf 16174817457)) (node (lf 1108003719927611542) (lf 1008916276150272072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195179) (lf 765686710423339016) (lf 3195179) (lf 3195179))) (node (node (lf 10403070090) (lf 125353386131556) (lf 10403070090) (lf 10403070090)) (node (lf 4362559543) (lf 900818886621462580) (lf 4362559543) (lf 4362559543)) (node (lf 827491) (lf 123153758896224) (lf 827491) (lf 827491)) (node (lf 3457381) (lf 891789697939456012) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 900805696441352220) (lf 7453250307880231714852) (lf 11074084997)) (node (lf 55528894341157) (lf 1116976278525280280) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 1116992771199942710) (lf 57730333810761) (lf 57730333810761)) (node (lf 1153054011731607728) (lf 1130500274231050272) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1695883) (lf 100062672109579) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 8855301932278463594524) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 105560230428736) (lf 53331750363153) (lf 53331750363153)) (node (lf 3211529) (lf 1130534363252768862) (lf 3211529) (lf 3211529))) (node (node (lf 84023517438318590189256710) (lf 6040420363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 819754100241744018) (lf 864785693569187884) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6376087627) (lf 136347495645260) (lf 6376087627) (lf 6376087627)) (node (lf 3424565) (lf 936823495189987336) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186389) (lf 136348771008632) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 9150548929844295155764) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757741858980) (lf 1130512367248523272) (lf 129757741858980) (lf 129757741858980)) (node (lf 3457393) (lf 6272631656766815633428) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1630343) (lf 864785695783780396) (lf 1071947978161979430) (lf 1630343)) (node (lf 99517413499013) (lf 1008889886529028120) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 109957203165242) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 137999715991588) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 9060433978) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 1080949679992700956) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906933904) (lf 1008911876761583680) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3326223) (lf 8191020976244990836744) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346069) (lf 9329164364) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282388631) (lf 1008900880974168108) (lf 12282388631) (lf 12282388631)) (node (lf 69825498701903) (lf 1008923970718351446) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522881) (lf 7453151215494289850380) (lf 3522881) (lf 3522881))) (node (node (lf 253979) (lf 7379472332187444281368) (lf 253979) (lf 253979)) (node (lf 15235326147) (lf 100060658876470) (lf 15235326147) (lf 15235326147)) (node (lf 8121032777) (lf 1130512367516958732) (lf 8121032777) (lf 8121032777)) (node (lf 3359103) (lf 8191075027137100775446) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 900803497418096664) (lf 999881586957287446) (lf 1106053)) (node (lf 106113677893777) (lf 900803493190123544) (lf 106113677893777) (lf 106113677893777)) (node (lf 5302198343) (lf 8412616117599299239990) (lf 5302198343) (lf 5302198343)) (node (lf 8523735147) (lf 1130491477466808342) (lf 8523735147) (lf 8523735147))) (node (node (lf 42334217805837) (lf 98961147199495) (lf 108858631192646) (lf 42334217805837)) (node (lf 1450121) (lf 819740897981153308) (lf 1450121) (lf 1450121)) (node (lf 1695823) (lf 123151745499194) (lf 1695823) (lf 1695823)) (node (lf 17181909238) (lf 1130514568956166192) (lf 17181909238) (lf 17181909238))) (node (node (lf 10403111059) (lf 105559156588551) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 8855464061865049227292) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65427317907527) (lf 963880278534307912) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244321) (lf 720650714149552136) (lf 3244321) (lf 3244321))) (node (node (lf 10805780617) (lf 136347495645195) (lf 10805780617) (lf 10805780617)) (node (lf 2039961) (lf 900818886352912436) (lf 2039961) (lf 2039961)) (node (lf 53332689952801) (lf 1080989262411497562) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490139) (lf 6272613637970259607564) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 83571944439832) (lf 747685504979615776) (lf 1089541)) (node (lf 11208532131) (lf 8265042148516679974936) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 1026920777310224438) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454063665) (lf 1130500273828397082) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 647185) (lf 864791193341919286) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 1008892084880883740) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1117024657037197370) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 1130517869235929162) (lf 3187075) (lf 3187075))) (node (node (lf 99516339658901) (lf 963880280748900424) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 819749698637578284) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 109959619362888) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375405) (lf 792708308187611144) (lf 3375405) (lf 3375405))) (node (node (lf 2214830107) (lf 1117018061242564708) (lf 2214830107) (lf 2214830107)) (node (lf 4362526767) (lf 8855337974269622157364) (lf 4362526767) (lf 4362526767)) (node (lf 15369789635) (lf 131949851967594) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 5682272796012252938260) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 85771235835932) (lf 891802892078989348) (lf 13221601413)) (node (lf 11611185315) (lf 8412679151501408124952) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527527676485877828) (lf 900825483422728250) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811091) (lf 1130517866417356832) (lf 811091) (lf 811091))) (node (node (lf 927837190414745734) (lf 1116992772206690358) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 103915460010125) (lf 900805693421453340) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 963875879414054976) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326217) (lf 5903588682303826657288) (lf 3326217) (lf 3326217))) (node (node (lf 100615582834835) (lf 125353386082380) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387137825643986964) (lf 900814490588217388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 1080987063388209228) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522871) (lf 1071931485487562760) (lf 3522871) (lf 3522871))) (node (node (lf 103914654638221) (lf 702645108646051864) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953460897) (lf 1080962874132348980) (lf 12953460897) (lf 12953460897)) (node (lf 7449944135) (lf 1130525561388253192) (lf 7449944135) (lf 7449944135)) (node (lf 3391859) (lf 765693306419363860) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760533807327459983364) (lf 94564040146955) (lf 909820589123387434) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 8855464059666025971736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 1080973869248479290) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523817079) (lf 1130512369261789222) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 125351036928011) (lf 10805715081) (lf 10805715081)) (node (lf 385063) (lf 8412679153700431380508) (lf 385063) (lf 385063)) (node (lf 12470404365078690807826) (lf 1080969471202246720) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3277077) (lf 6051207670890045292552) (lf 3277077) (lf 3277077))) (node (node (lf 18143619751945) (lf 1008923973335646294) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 1008900882987483180) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451359) (lf 117656200626262) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162439) (lf 666609717644263436) (lf 3162439) (lf 3162439))) (node (node (lf 778271) (lf 774702707247513624) (lf 778271) (lf 778271)) (node (lf 15235375299) (lf 1026920777309962294) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860028488) (lf 1130525561656688652) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473791) (lf 7305658333195195957270) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 83568923705351) (lf 6051252716781923729434) (lf 1597573)) (node (lf 123708011454617) (lf 83569997725720) (lf 123708011454617) (lf 123708011454617)) (node (lf 98530627489893313900199942) (lf 963870381587398710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735119) (lf 1130500273559961622) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017453136196747268) (lf 963869285364187188) (lf 1071967769371410506) (lf 81000834017453136196747268)) (node (lf 58827831877675) (lf 7896026204447548293148) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 136347495645242) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 138000521297968) (lf 2105581) (lf 2105581))) (node (node (lf 7748434236364146507923) (lf 1026926277217255488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 7379508371979579588652) (lf 12953460911) (lf 12953460911)) (node (lf 103367511405016791359471638) (lf 1008916274136957000) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195173) (lf 7305658325498614562824) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 8456454155) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 98963160514612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345490593) (lf 8456585306) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277151) (lf 738667311682322444) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 819740903148535836) (lf 765699903489130528) (lf 4630585349)) (node (lf 11476983971) (lf 9150485864056349065240) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 100064014581814) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657386792259289136) (lf 1130517866014703642) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 647199) (lf 963870384875814966) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 85770363158556) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040845519) (lf 900825484630753344) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 1130534361910591562) (lf 3293443) (lf 3293443))) (node (node (lf 10537312389) (lf 109960491778120) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 94564040261676) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 1026938369496236108) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178801) (lf 882780300735184904) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 9060728938) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523358239) (lf 98962086920244) (lf 8523358239) (lf 8523358239)) (node (lf 57731139018789) (lf 1130484879457419272) (lf 57731139018789) (lf 57731139018789)) (node (lf 3441003) (lf 675621313871790100) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1105927) (lf 1116978478555529244) (lf 7453376409769309945894) (lf 1105927)) (node (lf 125905692565667) (lf 963853891597418520) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 1008911876090232890) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056439) (lf 1130534359092019232) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 105557411708939) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 8855337961075482624028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 963875881829974080) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260685) (lf 630578720528236552) (lf 3260685) (lf 3260685))) (node (node (lf 819738705199775878) (lf 9329000524) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148056213) (lf 1008900880974053420) (lf 12148056213) (lf 12148056213)) (node (lf 794701) (lf 1080989262411497548) (lf 794701) (lf 794701)) (node (lf 3473723) (lf 5682263784414951669772) (lf 3473723) (lf 3473723))) (node (node (lf 846764701413228684) (lf 7895909108658213191704) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1597507) (lf 1008905281033994292) (lf 1597507) (lf 1597507)) (node (lf 13208400242012188328006) (lf 1130485979237498892) (lf 13208400242012188328006) (lf 13208400242012188328006)) (node (lf 3424633) (lf 7674755343157132083220) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7379382255801213173892) (lf 94567328989228) (lf 96764003287088) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 774704902915325980) (lf 11745419427) (lf 11745419427)) (node (lf 113263322349706) (lf 6040420410) (lf 113263322349706) (lf 113263322349706)) (node (lf 1040503) (lf 1130525563401519142) (lf 1040503) (lf 1040503))) (node (node (lf 14027071633) (lf 7114014731) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 1008892084881145884) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 1080969472141819968) (lf 14430134467) (lf 14430134467)) (node (lf 3277079) (lf 675614716802023432) (lf 3277079) (lf 3277079))) (node (node (lf 10330320810210796666888) (lf 1117010364392734806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581239) (lf 1116987273641803820) (lf 1581239) (lf 1581239)) (node (lf 105785658228184424395685918) (lf 8855464093750886432854) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3342663) (lf 675616915825278988) (lf 3342663) (lf 3342663))) (node (node (lf 35736342732825) (lf 810731501850624024) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505150531) (lf 100064014319670) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545429098538) (lf 1130488178797658132) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 9060728843) (lf 6494019608349008805910) (lf 9060728843) (lf 9060728843)))))) (node (node (node (node (node (lf 548869) (lf 819738704125280280) (lf 792716003695263766) (lf 548869)) (node (lf 87045020344130017658339344) (lf 7084369463003828371480) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543875) (lf 8412580088802280210486) (lf 15369543875) (lf 15369543875)) (node (lf 131957302001836) (lf 1130500273425743892) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 614411) (lf 98959939239947) (lf 107759119564868) (lf 614411)) (node (lf 11208532105) (lf 7379508363183486566428) (lf 11208532105) (lf 11208532105)) (node (lf 5436448843) (lf 136347495530554) (lf 5436448843) (lf 5436448843)) (node (lf 16577650871) (lf 1130517867088445482) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 136348770959418) (lf 1812111379) (lf 1812111379)) (node (lf 1071953480082866342) (lf 85770363420700) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14094467220) (lf 1026930672914759752) (lf 14094467220) (lf 14094467220)) (node (lf 3490073) (lf 7305604282303086018568) (lf 3490073) (lf 3490073))) (node (node (lf 84122774184073) (lf 123154631229530) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711606425) (lf 7379517383576880857140) (lf 16711606425) (lf 16711606425)) (node (lf 15034212558) (lf 1117010363788755030) (lf 15034212558) (lf 15034212558)) (node (lf 3178833) (lf 6493947545257412608012) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 1026904286984699928) (lf 6272631660065350516762) (lf 1204363)) (node (lf 1008911880453062800) (lf 864774697379168280) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 963883583378350214) (lf 1080963973643862070) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 131957436039342) (lf 1130525562327777302) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 774698310208405636) (lf 98965375500340) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90068884532267569981440010) (lf 8855256896282189807644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 125351439925306) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640414) (lf 1130534361507938372) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29138736029701) (lf 1116998269764829248) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174686381) (lf 7084369473998944649260) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951430) (lf 109959619231816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260711) (lf 7305676339897124077576) (lf 3260711) (lf 3260711))) (node (node (lf 85772310036618) (lf 1080987064931844192) (lf 85772310036618) (lf 85772310036618)) (node (lf 12685058205) (lf 864790091615698996) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564843680) (lf 8855464099248444571744) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375461) (lf 765688909446594572) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 864776899422322716) (lf 87967910264864) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1026904284635693080) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 8855464076158700388406) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153054011731837104) (lf 1130493677161185312) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1433745) (lf 1026920779659116598) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 8265006121918684200988) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 105559156686912) (lf 53331750395977) (lf 53331750395977)) (node (lf 3547567) (lf 16845176920) (lf 3547567) (lf 3547567))) (node (node (lf 47830433718291) (lf 117656804573260) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170899) (lf 864785691555921964) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 125351037190220) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326257) (lf 891787499989942280) (lf 3326257) (lf 3326257))) (node (node (lf 88521223397517) (lf 131950456062064) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696716321784971294) (lf 98964502839348) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 125909316706469) (lf 1130494775062216712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375473) (lf 693635712381304852) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122439) (lf 94561892663303) (lf 8781559997477323096102) (lf 1122439)) (node (lf 12148056197) (lf 1116976278525394968) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 105561572507706) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 1130514568150859812) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 9328754746) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 1008892084881031196) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 1116998268757950528) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244303) (lf 7305577260705321746440) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 136347495530507) (lf 1253401) (lf 1253401)) (node (lf 3691307031) (lf 963864884297777196) (lf 3691307031) (lf 3691307031)) (node (lf 53332690034775) (lf 1117024657037197388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 6493920523659648335884) (lf 3350935) (lf 3350935))) (node (node (lf 270367) (lf 8855139800492854706200) (lf 270367) (lf 270367)) (node (lf 13356277955) (lf 1116991672091082804) (lf 13356277955) (lf 13356277955)) (node (lf 7047258185) (lf 1130496974353940492) (lf 7047258185) (lf 7047258185)) (node (lf 3187075) (lf 8191048005539336503318) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 83572212318232) (lf 891795196571336726) (lf 548883)) (node (lf 87046201075363972785569808) (lf 819738702179123224) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15369543813) (lf 7896107283534492270646) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929871) (lf 1130525562193559572) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1663115) (lf 900818886352863239) (lf 936857580050448454) (lf 1663115)) (node (lf 1450149) (lf 8264952078723155656732) (lf 1450149) (lf 1450149)) (node (lf 5167996941) (lf 117654858416186) (lf 5167996941) (lf 5167996941)) (node (lf 206716307161192) (lf 1130534359763107882) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403094675) (lf 105562176585792) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 9150593952646429409308) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775720983) (lf 109959619117128) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293467) (lf 7305631303900850290696) (lf 3293467) (lf 3293467))) (node (node (lf 10268893321) (lf 131948912263175) (lf 10268893321) (lf 10268893321)) (node (lf 1581209) (lf 8412535051706494795828) (lf 1581209) (lf 1581209)) (node (lf 6510338129) (lf 1117015860944044122) (lf 6510338129) (lf 6510338129)) (node (lf 3277139) (lf 8191048000041778364428) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597587) (lf 1080947482513244184) (lf 7453250302382673575962) (lf 1597587)) (node (lf 2885984291) (lf 900803493458673688) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 963870382929657910) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913489) (lf 1130493676758532122) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 139271) (lf 98964502642699) (lf 139271) (lf 139271)) (node (lf 94569476931722) (lf 85767007715356) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966989007) (lf 131948912394298) (lf 14966989007) (lf 14966989007)) (node (lf 17248952513) (lf 1130525565549002822) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537312403) (lf 105562445430848) (lf 10537312403) (lf 10537312403)) (node (lf 16174686353) (lf 819749696221659180) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553853078) (lf 9150611991234194735176) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244331) (lf 7305703361494888349704) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 1080989263955099748) (lf 1286173) (lf 1286173)) (node (lf 4362559535) (lf 7896107282434980642868) (lf 4362559535) (lf 4362559535)) (node (lf 7181475939) (lf 125352782151780) (lf 7181475939) (lf 7181475939)) (node (lf 3539301) (lf 891789699013197836) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221568645) (lf 85770967285788) (lf 765702103586127908) (lf 13221568645)) (node (lf 55528894275589) (lf 83571340050456) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852041) (lf 100064014712886) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153054011597390000) (lf 1130511269347491872) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1433735) (lf 100064887128118) (lf 1433735) (lf 1433735)) (node (lf 130304007577765) (lf 864776898818342940) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 1080969471202000960) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 138004682096744) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 9328869452) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 864785694911365164) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 8456454220) (lf 6376087579) (lf 6376087579)) (node (lf 3473717) (lf 936823496263729160) (lf 3473717) (lf 3473717))) (node (node (lf 103914386186381) (lf 6346382606463792283672) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559217) (lf 1008905279020679220) (lf 12953559217) (lf 12953559217)) (node (lf 125909249589412) (lf 1130514566271811592) (lf 125909249589412) (lf 125909249589412)) (node (lf 3482023) (lf 6272640663966070390804) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 94563100622859) (lf 792726999885283370) (lf 1122313)) (node (lf 125906229502117) (lf 9150593950447406153752) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 1008916274136809530) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 1130534359360454692) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 9328869434) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 1116978477548535836) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898621072) (lf 1026926275271098432) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3178773) (lf 666607518621007880) (lf 3178773) (lf 3178773))) (node (node (lf 18143619768329) (lf 117653784674311) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282290327) (lf 1026915279752085548) (lf 12282290327) (lf 12282290327)) (node (lf 52232909938767) (lf 1026938369496268886) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 7674512144379207122956) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 774702703892070424) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 963870381587251254) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 1130514566540247052) (lf 66528037642341) (lf 66528037642341)) (node (lf 3383707) (lf 720658410730946582) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 83571944030232) (lf 82470352125974) (lf 1138821)) (node (lf 123705863938193) (lf 83567984459800) (lf 123705863938193) (lf 123705863938193)) (node (lf 5839069255) (lf 900819988146356278) (lf 5839069255) (lf 5839069255)) (node (lf 7449960527) (lf 1130493676490096662) (lf 7449960527) (lf 7449960527))) (node (node (lf 80999653353768227677749252) (lf 98965106819124) (lf 1071965570348023878) (lf 80999653353768227677749252)) (node (lf 96768164659336) (lf 7084369465202851627036) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 125351037190202) (lf 5436465227) (lf 5436465227)) (node (lf 2105595) (lf 1130517867491098672) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 105562176700480) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 1026906485403975708) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 8855401035659521736776) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277089) (lf 7305649318299359805448) (lf 3277089) (lf 3277089))) (node (node (lf 720660063086346376) (lf 136348770959450) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1116998272919437464) (lf 98961147248692) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332287299617) (lf 1117018059967332442) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178845) (lf 7305631306099873546252) (lf 3178845) (lf 3178845)))) (node (node (node (lf 872488965) (lf 83572212875288) (lf 8191102054232423186464) (lf 872488965)) (node (lf 11476967587) (lf 8412616101106624823320) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 100062672404534) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792662138960) (lf 1130511268944838682) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 253963) (lf 900819990092513334) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 1026906483658801180) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 136347898544186) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 138002265997386) (lf 3195139) (lf 3195139))) (node (node (lf 10537345173) (lf 109960223211592) (lf 10537345173) (lf 10537345173)) (node (lf 3691421747) (lf 864785690750566444) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 1080973870188331080) (lf 53332287348761) (lf 53332287348761)) (node (lf 3440941) (lf 7305793433487435923464) (lf 3440941) (lf 3440941))) (node (node (lf 15944730714125) (lf 125353386295396) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362526751) (lf 9150485879449511854132) (lf 4362526751) (lf 4362526751)) (node (lf 15369789603) (lf 136347898544234) (lf 15369789603) (lf 15369789603)) (node (lf 3342697) (lf 5903633724897170210836) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074183301) (lf 1008892087498440732) (lf 90166933520420) (lf 11074183301)) (node (lf 12148056227) (lf 963853890255241240) (lf 12148056227) (lf 12148056227)) (node (lf 114912455614661) (lf 105558217064506) (lf 114912455614661) (lf 114912455614661)) (node (lf 811059) (lf 137999447425056) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 1116992772475125814) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 8265042150715703230492) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 8412679173491640680512) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178765) (lf 7305541231908302716936) (lf 3178765) (lf 3178765))) (node (node (lf 118207768879251) (lf 125351037075467) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347742228) (lf 900814491930394668) (lf 169328347742228) (lf 169328347742228)) (node (lf 794715) (lf 1117015860944044108) (lf 794715) (lf 794715)) (node (lf 3359035) (lf 999873891047030792) (lf 3359035) (lf 3359035))) (node (node (lf 103914386137229) (lf 7084252369413516525592) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559281) (lf 1116991671688183860) (lf 17248559281) (lf 17248559281)) (node (lf 7449944103) (lf 137997836943368) (lf 7449944103) (lf 7449944103)) (node (lf 3252619) (lf 7453376399873705295892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 94567328858156) (lf 93465468403754) (lf 9740205138888510980100)) (node (lf 1368103) (lf 83571340296216) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1117002666804314170) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 991351) (lf 1130514568285077542) (lf 991351) (lf 991351))) (node (node (lf 11879456905) (lf 125353654517818) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 963856089278496796) (lf 7449468967) (lf 7449468967)) (node (lf 1761491) (lf 1116998268758081600) (lf 1761491) (lf 1761491)) (node (lf 3162391) (lf 6124994647185017716744) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233365) (lf 1008923970718318603) (lf 48930482233365) (lf 48930482233365)) (node (lf 1107986125593821334) (lf 1026915280154820652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364418639) (lf 1008923971389489238) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211591) (lf 8781316788803793485836) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 7084360455804573614104) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 100062672142390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 137998105378828) (lf 61030076604459) (lf 61030076604459)) (node (lf 83571943604235) (lf 747680007421476886) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1138823) (lf 83571944144920) (lf 6272613645666841002010) (lf 1138823)) (node (lf 123708011454609) (lf 83571339903000) (lf 123708011454609) (lf 123708011454609)) (node (lf 118211393167559) (lf 100061598548022) (lf 118211393167559) (lf 118211393167559)) (node (lf 110621361578709332567638062) (lf 1130512368188047382) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 95118293082253) (lf 98965375369268) (lf 114356189331536) (lf 95118293082253)) (node (lf 58827831894059) (lf 819740900128636956) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 8456454202) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 1130534360165761072) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 105562176831552) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 810742496027377708) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215052822) (lf 1026930672914874440) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227941) (lf 747672310840082440) (lf 3227941) (lf 3227941))) (node (node (lf 85231410240267290920763402) (lf 9329164378) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559221) (lf 7379562419573154644020) (lf 12953559221) (lf 12953559221)) (node (lf 141302345375905) (lf 1117024657037197402) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293535) (lf 6272640659568023879692) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1409392645) (lf 819740903416971292) (lf 891800693055733792) (lf 1409392645)) (node (lf 12013854883) (lf 900803496814116888) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 8412724203990356328502) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507191877809) (lf 137999044771866) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647215) (lf 100064618561590) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 7379562406379015110684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8781650092566125297862) (lf 8412616123096857378880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3318163) (lf 1130525566220091472) (lf 3318163) (lf 3318163))) (node (node (lf 12147990677) (lf 1080973870792310856) (lf 12147990677) (lf 12147990677)) (node (lf 3691405347) (lf 94565114003500) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769417) (lf 117654858416204) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211569) (lf 7453376393276635529224) (lf 3211569) (lf 3211569))) (node (node (lf 2214830101) (lf 8456585227) (lf 2214830101) (lf 2214830101)) (node (lf 8523309111) (lf 1008905279020564532) (lf 8523309111) (lf 8523309111)) (node (lf 1603338648727339076) (lf 1130485978969063432) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457387) (lf 6051225691885624573972) (lf 3457387) (lf 3457387)))) (node (node (node (lf 73735) (lf 85770362912779) (lf 891803991590617126) (lf 73735)) (node (lf 125906229436579) (lf 1008889885857890328) (lf 125906229436579) (lf 125906229436579)) (node (lf 114362699792580) (lf 1026926274868150330) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023651) (lf 1130494776941264932) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 105562444922938) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 9150485866255372320796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085524113) (lf 1008911876090445888) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293453) (lf 630578721601978376) (lf 3293453) (lf 3293453))) (node (node (lf 963853893275631750) (lf 131950455947340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846776247694688404) (lf 1026915279751970860) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794653) (lf 1117018059967332428) (lf 794653) (lf 794653)) (node (lf 3506491) (lf 5903624713299868942348) (lf 3506491) (lf 3506491))) (node (node (lf 846763051944411276) (lf 702645110793535512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 8855464075059188760628) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012188327974) (lf 1130488178260787212) (lf 13208400242012188327974) (lf 13208400242012188327974)) (node (lf 3449251) (lf 999880487445659668) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 94566456066055) (lf 891820484265033796) (lf 1138699)) (node (lf 12282290339) (lf 7895981168451274506268) (lf 12282290339) (lf 12282290339)) (node (lf 13826089098) (lf 123151745384506) (lf 13826089098) (lf 13826089098)) (node (lf 8523800663) (lf 1130534359494672422) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 9329000506) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1026906483659063324) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1116998269160849472) (lf 14430134419) (lf 14430134419)) (node (lf 3293463) (lf 8191029983444245594120) (lf 3293463) (lf 3293463))) (node (node (lf 10330573015638421454868) (lf 117656804900950) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953510041) (lf 94566456573996) (lf 12953510041) (lf 12953510041)) (node (lf 105785658223678075989245982) (lf 1026938371241181270) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457353) (lf 5903651734897633214476) (lf 3457353) (lf 3457353))) (node (node (lf 53328528777241) (lf 8855247886883911794712) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 7379562420672666271798) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630361895557480490) (lf 1130491477332590612) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 702645113813434392) (lf 7453250300183650320406) (lf 702645113813434392) (lf 702645113813434392)))))))
set_option maxRecDepth 524288 in
private def p32344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4410c876f18821f948604b9197220dec1c48c08972344c491b86650d3233dc5c88c0907220e3c6268a0f0cea48d491cc24d0b9a311291ac65d0cce385c1a887510ede1f948578691185e05cc2a2852d1b8a305c22c850299ef199434c837d070a2e9c67b85cd0cea48d467752378cd2199432e8699189e0ddc1c2837b050a36dc5f185cd0cee36bc91ac24d0b5a48ce2f290b8a4630a541498e35056a38ba917c08b021e072c0d5522d86fa0e245c8512181de4482915c16f02d637fc8af8ddaa19b38cc2fb8e3a8aeb43346e0419d892a12dc25884bd033a44bc0758ebf1d6a154c71e419d833a15d472052298c9e189a913c4b101a948967388e830bb23a32911c3e5002548868df8ea8a40312942509200a43f043c88d521d9c0205a470b521b81824544396520d8fce1caa86ed20d21ba379a90cce8521de3a0a90bc3c9062d48563eb8724a427386c7028dc9242305ac0a5520f81c603746dd520d85760adc730520b8e2a1b3e3eb86cea413373c8778dcca3c7018c8f152078bee39da902c16f040d480e25184a7240339dc8778e74a3ff0184060917702a547f628585170b1639f28fdc0eb018147e63f78756a3ef05cc75b51f5887a3ada8f9c0e301ba45b48d08dbaa3e3175c75d51ef81a646fa8f6c0e701c6370a8f5c35123d3443434751e78e5a45fc18950dd856a378a025c04b21b9479662786111895478e01c8072a21f443c34751e19cee176c75451df8fd21b62896d12d06253ac62ed85d71d6147761b09132a3b738c471d85db21de38e28ecce310bae390a8ebc0892385475607380eb1c92431c73c51d3a1621e9a8e8ceab232e3afa8e7cded232e37d28e6c3f90a05472e308860b1b39472607991c780a6028a8e2c2a30e461fa439651c381e6029a8cbc4b9232d470602980a6a37f023c23f51bd8dc61f9c36b51bb887a3a228dcc0890092028a8dbc0690d3646d403e818b030e076a8dac69b0092012c0ef51b3811e12ac23f51a1895646828d8c4a3094e3aa28d7c6e7018146b63eb8778a3570b2415651a980c6019473a51a784560ac28c7d18f234b12e48c651a38566029a8d0c08908fd467e34d8699233b0a4c16d80a6a33700b41585199a2be39328cbc5250b15465673985d71d39464e25184a723233a548778e92a31f162c292918d8bb63a4a8c5c6330c623b028c4cb7b0c2a2e0a8c3d0ef1d5d461671c90ef1c75460e0398003029545c6075849d22e10c5618a80c0a2e745cc24e8dd0a303025c18886d922ff1fa439f517d811e12ac06a5175a2ea03028bdc7d70df533f667e861519e945e634c86970c8d45de37d87d70dcd45d637490db029545ce176916d1ba245c60608633062b1bac18a86bf8d7e1d128b7c083010a38ca8b6c0eb01c637428b5c089014d448604481d1224145a63f386f6a25301cc06091290d95459e3e1870ca2cb08f415850e7a1ce0c428b1c0890149450e8a18720a2c307ac0a5515f838e45328aec7e70e41456e3f48708a2b30b8c11b82b0a2af1f9c3ba51558182454e38491518fd21b928a7c0c122521c428a6c08b0351448e89181b3011237e235ac6b50d9601ca8a5c10d02b9452613d86fd0f861c9a8a3c14b00e6451637b91438fce1b2a8a0c7130de31fa4378513f82c601f489ec45b0a4d44ee02480a6a1b3023c86c51398dfe08c413d91378d7e1ca289ac7f10f771fac3dd5131811644c2899c23104f544c608a81aca25f0c44896c0c122571cf4894c7e70dc5449e07583110e7a1ad437180c1092e12643e6512587d2172a891c1af036206cc7088df922430144051511f894a12843e6ceb321de3af2361c6c30f9942ce859868ca23b1024281511b811606b288cc4b90b15445e25c85a08fdb191c3aac64f0d8f12c431542418d8e1d5211fc23f048219c2364c6c90fd9445608f8196a2270ce4888c691221f0d4c886c7db0e971fac3a546c98d921f64348510b8d02105c28c5109823e0d4a883c6a90d29441633a8690a20708e4019510189ee04fc28247538fde1d4a87fc4f721fb04dc28250fb866e0d4a383c07b08c51b163628706a1f308642d447918fde1e423a6d0f70ce10cc63ef874c86430cc419080d4a1ef00b401785b8a1eb052428d50f386020aaa3e3c6ab0d2913be35386370fda1fbc3e344e589ca032427750f18a4a148408e50ef811e12cc1f78482a1db06140868142a1d743ac2f185e51acd43ae6af85e91ab943a68748f4d086e3d0a874d0e11e9e10ec7a050e78e4243963f3873ca1c70e8435150e1889a10d47a350df80da108a86ec06701ea064403e477b8ef6436e3e186fc847703340688032847308e411d8670a1b312d424150d781ea062c11050d58c8a193c17f84bd01a9134e24b84d2a1a7431c866479b8fce1e6a868c0c5044d14be3f387868a5314bc33085288b3f167c35150cf8b321a8a866cdcf0aa63752865d0c90a5111f604783e908f94326256806d08ae0f9c21150c78b3612bc2c350c580ce03e422e807c88fb12ac23e4273895a116c210425f84e6097c01950c38cf643062a18690a17f0ea435150bd87461a8a85dc30305590aa611e82a8a1731a3c2e090b78fb61ea63f587a8a16b135c26f80d4a1671f64858c7ef0fd942be33c853d0d21069e08d81a6a15b19ec34850ab89f213ec01950a9861a18f2853c23d06020a0a22ac41708a9) (ReplayFast.packedGroup 6 0x11ac34d86690cba1a641e488fb0e560ddc140916511f1049e3ab81270e570f245bb8e6d1965049e14d8757033a1fb471a82eb0d361a640938e3322de21f416d8e31052608c46e082a301c60f0e39590e50621049e34b869b0fda1d5c30e83db071e049c0678e350536199c18083031c62391403189c10786313c1b38e1302ba043428243c385d60efc1e186a5119a39048b890c71c791d5e09387ed1c6a0bac14d86690cba0d841408e3106ee018c1be837b11960a641818e450eae38b40f383cb01ce248467c912f0d4a129c72091971c711d5e7228e3505d627043ab8cf907861a9472090c71c7a24848b849c19c8a38d434b869919661a9472090c71c7a192c4dfc633195d1d5e33383b317c60ce41ce87570fde1d244dec353023e141247dcb3f16fe0ecc5a648cb80c638cc8b78231238a44ca093c7ed0536232c0938e30919711ac8b2887d11962cfc5bf83b306fa2d32465c69b0d3223e243ec69b0d3223e40ce461d96ee31820cecb7b167d049e14d87ed08d61a6c34b8277024e0f241ed837d07220e3c0ce446b8d361a64046808905be21f20cec0630fda38d4175829b08d618744658c4f119a30dc6da87210fce1cf418880d701d6035471e819d218e39143528e408c3b11ac3f6829b0d361a641df836716fe26f46db8e1302ba00b415882db04ca390c2f28dae88d71fb414d869b0d322cfc47d8bf719620d9c709815d005a0ac416d82651c86179465341279c62018c3f68e3505d60a6c34d86990c3a38b44df8cb319322cfc47f88fd18c20ee45fb8db50e521c941bd83830f421f5c5ce8a1d0d7a1cbc1528e33056200c4115823705c603bc11081d11bfa12046418127024238ec2358012937f18747168b7d00d238c43f68e3505362ddc1c189bf01ae038c07580dd044208a46e08e3d1bbe46dc04490b4937f2ddc1b0806305d643041d983b1138236d439487210f421f9c375873d062618b48d389bf0181469e24a80d50c4e03f4722849d1c7936d60318db4a183018c49183110e821f5c3928db5a26609ec8d38e328c3b38c403187ed1c6a0bac14d81e70796039c4908cf9225e1254315861d1c892df671886690cba384c1bb836716ee2fda47cc28505b51fb614d87ed16fa4304193832316ee23e41d98db50cca1a6414783851c8617346db85ef1b5d23e65be88f91c8543063f68b7f07660efc5a6837d16652df63f686690cba44c4144837716ee0c8c5bdcb7f077e2cca5bbcb77075a0efc67c4b77989e0ecc60448f98cca0a3c34c85cd11f22d3467783270bc633d247cc32307220cb45bd8b770bde2df23f6cb3f064e0c8c6578c610fda44c465986690cba0a241bb8e6c8fdb32cc332869907722fdc14783851c86173465885ef194d0a6e3f6829b1966199434c88f9051e38bc2e68ca7049a2e741c4837b18c239b61dc8bf691f344c465986690cca197434c8289051e0ddc2e68bf7194e0ee4630839107120cb46588b9d1cda32ba3f6c29b196619a4332865d0d3223e489887ed218231841dc8bf706ee0dec1428b9d1cc617341268ca6a1830acc8e08e812262387434d869706fa0f6c5fb90c106ce0a1473947ed8566470447f869b0d2e1fb4630837d07220e241c783db17ee32c45ce8a1d066e06a48af821921ba328c12490c3246344341a847eda26232cc334865d0d2e1a641868caf07722fdc1bb82810fd923e671a829b11fe0acc91880c711f238bc15a82bb1c66377c157801b014d2e4610c83da91f30a6c71a923111fe0acc14282931b82038c5c88e3101a638d417588fd11f232cc719830704620a9c397872d0fae1fa4392873f246f44cc1dc8317246b18b4310523185d60a6c47e88ff11f232cc15982ad1c660ad49188e2f1b820a140718e311c8608c4153872f0e5a1f5c3f487250e7e44cc1dc85d7062e39143168622a45b0ce41a851c1811648b25c8c237055d0a6e159829b17220d8419e83bf075a27044de8cf9238238cc157802d047a38c41b3838f02ba384a8e0c9c1056633dc1c48be3238248b615791c3805a446a8e0c6650d3248d47304b91a3861d5c3f7874923822e441d9922c97230a6c91b9131172148b63328699245a0df41bd8ba706a209242e6923aa45b199434c8c09245a0d441249238a3830a6c8e051c385360e7419e91c186722e448989237076648b45d3837b18112e461598e33011a0abc156801b046e031c17d8e2f1c6a0aec0538dde85370acc14d8b91247a47041d9923f24620a141478dc11c62390c71a805f01c644cc15b87211bbe1f9c04480530e7a0c5c31a91c31c7948fe71786650d32173491d8c09188a0934916523b86fa0dec5d3824d19dd47063328699189e4704717837b247547064e082b3051e0df471a8cf9056e0f2c6ef91c11c5948f65c882b30d361a5c1df83ad138233e491e828f1c6a0f6c15b8ddf238303bc8e0523d8cca1a64717838924772f8c91ac24d0b9a36ba5c8c39917220efc1d68cf919ee48d2736c24d0bde39b291ac38f14ee0e245f191310116199434c81ad021e43042e68daf049a487472350c185320f548af90dd1bd20ae47314cf78492022c34d8697051e0e441c4838f07b636dc5f18a7703520d4410c87511b5a1dbc3f290c2972344c404583990d3619a432e8697246e0ecc5c88249050a0a3c1bb8c09245a0e441c783db189a283c1a886750352)) (q (ReplayFast.packedGroup 6 0x3a0c8cb84b925c2386a972c4af0b154b8e2a792cb0cd219747478ebd011a233473f92e32362125c23791971d860ddc71590c70e56042c1b38e5d17ee066c49052e39d1e02344668e7f24aa07b4041805f01821b8c37387e70fae1b2c3bc91ab1d66465c25c8e2b25c3162c085836725bf142c8ff51ab87ca46ac96ec43d1d9146ae046805f083a01dc28580370076162c6fc8e6f01a646aa91fc6e70fae1c9437187e70d963a3c04688cd1cfe495402f923f05f608b492182b104f6059c011802d06c20d9c0ae8e2aa59712f496592db860a18aa965c4bd03da4ad496892cb25aa465c9668e711d12386c96cc17325af0d9c8a352d5a5a63aa47418497253e3aaa969c49f09323a1494f8eb4a5a30bac17a8e72a5974ad425e81ed0106017c06086e70fae1de496592cf253a3a0a967c4bd0b16142c0f68083232e4b3473892b31c354b3634b86990606189c951864ea59712f42c5850b00be4a641f2841d087a18ac1818e88a5333a1494f9298a56b12f486052b382160d9c8ff454fa56a153c96492b2995f185465752c9a1de3b3475785d51d954b1e73e8ecd0bb63aba161c2fb05854b0696086330c3e4b16047805f0872182c26a8567257d4a9604784ab01fe4a9424152c180be10e496052c38bb23b3a960c08f0ae24afe20e83dd090149ae02f8eb324d63a9a95ec03701354aee2858162a57312b47548ebd256f175475d47eb80be023446682b11cee008c018823705ee399c060803b0dc61f9c3f591e0a56b4a6c959c54f0aa23ae293ec05f119a0ac473e823705ea49f473552b181c603646f452af8f0e1342951c08d0562008c95152ad9d2a3a1434d86970d3203f40798e5307b64aae6f782df24bf0adc92f52a38d361a6404682ad0562035411b92a2a553107403a92a78a16059c0af52a5804a0352911c0830d361a641cd8e8b011a233418182ad25420ac473e8eb9045608dc17a8e6b0076488c75f84b12549488e02f80e5092e0304372862b0fd212ec35b92231d5d4a9631380d50c7e4a8e07982e2a543023418182b1006212dc241529980be3a1475a808d119a0c0c0729298a53f12c494ec3030c554a6e04784b708fd4a6615884391cee08dc17a8e6724fb030401d927ca52f3b3428b8e2aa52b199c32e84130a62386c7458e8f0a2e1a946ba52939d16379c743855323423a12948ce2b02160e6c0d2528fa37e46c2946ce2125170044937523d8d4a48f2891ce5d22460e6c15981a5001a0a82944c6ed01814a1e71385531c414a1671584a31c414a0e90c84a31d1d4a0690c85531d15232e8b79281193e069408588caa50339b41cd8e1b1d161a9428b857ea4ff030493ec6e30fce1b2c03b527b9c9606c47025279887205ac03a527782d6053293ac05f02de0532939c05f006a01da938c127219a3912937c5f708f149b63528553160d48e61789238a4d700f42198076a4d317dc932401185e20e6c0078011034a11c41535267a1de3ae2932c5511931498e28b91fe8c27183c3098cf8924305bc49051b1a3623acc24f8ebca4c31b8c060525f87960e6c59b5185894212948c2525d81820f2c895d12b062d496e21c84d4a4b30e6c64a5257864e0ab292ac2f905ea39fa8c3d1871d71494e1e58ce88fd71b2c3f552518bee3262927c52b0851469e25184a7234d1d8e3b180c08fd7108c21580768fab1fac3ea865aa49b08c41cd82b3054147168e2924b875a0ee464f4c05980a33a41df8c5aa487017c92143c587360f12924c6cf0e81491e02f8078a48b142c2c68584a48700ec039524182de03841749146a47f3a3c1608e6e92ef197434b8667010a02040438e4b1bce3a1490c90ef2342145c29885a71d0e16544bb46b580be1ad291ec5f71d7148be01b80391bca48bc701523b80be00f42258074a4730be474751c787960c5a8c1c59509a9451e02f91830f421ca413d800d000a451a8c1c05f0da61bfc8c1511f8952447a8e2cc3d07662fc28d3ce5321de39423b1c6e90f861d8a35ac6b50dc545c625084a51c4243bc70f5165894203028a9c3671c3945468bd870aa29f004c06091510d6d439637582a10e671e8439950c185fe18aa736ce6d1c890b0611b82c0a14b1de420e4e6d87363a3a3b8c7d70ee1395e17d8e709c031d9c3be42c381120b0c1564db5a37a03026d7c39b0182454c0cf452f8182135429786e299ef0e6c7404cb1811a233247cc8f907990b0604682c1055d313690582068eaf1f743ab4be380be03645f14c41806e00e47008ddb11f6381a5f1c09700ea1b3c36d4b9d8216052a5bec08505412dee3f680c0943b446c08781e0938305e40b98dfa8eb31fac3ac492180be03840f28207029645ec38a46e18ece1b8247dc08901e20b348e348f985361da2466c23d06020ac235ec7a10d79232e71386a51c5521f68a7820a8fdb1f0c37447dd8fba38540bd8dbe8fbb05cc0b88dc28eaf389472b816f1ba5187631f862688d719d4347429b8fbe1f720d4c6eb0181067619c8352824f0a6c3f68127226211ac34d86970d321d5c43e819d0c3a0f6c1c88389035a06a48af802d04320b7c17182b104ca034c18185870c8e232c4668be3189e0ce467b48cd91960efc61b8c4d188231148f285690bca4292465ccb3193232c46518ca70ad21794765487d88d61a6c334865d0d320ddc1409165050a0df416d88fa8eaf) (ReplayFast.packedGroup 6 0x9401780d505f6232c0c6815ea4471b943f487830826126415280830832488c8f085db08e649ee937848924b339c41618de4a4473b342868ec888f3017c24c843921821b9c3eb877918821b943f487830dc61f9c3c38c6d237e10e424c8413054a020c20c91e10bb611e473e8e490c16460a636c4c10d2e169c1528ecd1cba48fc2ca92589883104c20e83dd07ca4bfc370d1e11d790dfe21c849908261304184808300be07b41bf9255097e030437186e50fce1fa436587090dc2142c6368c412446059c0c28075007238442ed8e02a4470344066815f1cf700bc2404c4181a20a940cc805f0d3649ec0af8167031201d40ed803b188131b604181ed00be030437487c30f3a1b943f4870901a60334152819911964a5c93e85170bb63862370c6e70fae1de406684390932017c95f437f83da1264041805f0dc20dfc06082f51cfa1df62868e7a86ff1b841bf81ed01a6034421c849908261304152805f00de1b8c3f386cb0f0e188c31684d50b1a1df40b3807508c6000c6368d270ad6488a3bec0c907aa08a2370c4b703da034c06684390932020c02f8cbd01820bc417a92991ce20f9416182ad083a3794159877d09121b8495e4cbd80be1b9437387e90fae1c243bc931108390dfe25b81ed09321304152808300be1a5c2d3837f01820bc417a92991cfa39c472482c30b2a37942448d4486ff12dc06884390932104c26082a500be01bc37286e70fd21f5c384877926221074285931524f605940af846306fe31b469383b319794c5698a85d91cfa145c70c53159d96145c714527b83da034c0668083005a040c08682b1034a06841cd927aa62307b41528083001e0f940d2839b25314c36388820ca46b03048bb814c8eeb0b9431547558eea1f9c3c3923509a911ee209875507ba0f9423d52ff811e120a3aac4a70b16142c02f841d087a176c73d447b88f647822c2c6e70fae1de437187e70f0e10e402f83e5083a176c2858e730b0a18cc3aa52eba5fe020c02f92eb1d2a18cc89652ff85da0bdc73947898bb639c22a7c03707ca122404c86db0db21f5c3f487790f124912152c54f0cd2197415280d701c2038c06c80e5260e4c141cd930d01124bfc985930f237e4c448638e531ca239248cb90c106ee385472e931386ce17dc5fb5311a6161594334865d1d6a474495b8e7906ee0d9c8608bf70bee3b0a985c4af09723aaa97fc54f054a038406c80e5261a0224071930701ae4bfc985930f80d60bf406a52ff8a9e12d497f530d9be2431c6f0530ba1824c248638e5d0bb63922984d2fd1d854c1e72690c71d2d4c1698190c71c960b0c6f053039be20b0c74353019d1e0b0c6fc52ff854a03942a784af0aa23ad297ec5db1cf10a962a792e30549490634b8699098212743e69229860a48a2752c43d08663a92152d241073607b42a7808300be0a9424a858b0b0e142c2c692f925fa3aa403691971c423adc0858173029a1bdc37d87e70fae1c44385819f25fe4b6c75e849d1d6a431c729820d03660f2c6f78e9501120bf497452ff9c420bc496b8e76a5fb4904152839b08d311a42378c82a5f70f2c63052f9892a161c2c681ed00be104c24f8499236247d475a90c70d8e394c75b82ff02f63a541e591f780f2482c10642a5a4820bc40f6854f0106017c06086e70fae1bec15285511d52465c25c8e210b16042c28591f702994bde763858b0a16017c959810b029a05cc76452b7a3a2388a959ceb3232e38aa92dc1ed01064aca763c4b9097a3aca152c2a50aa24ada75dc05f000e01da3aac58d09a90a962a786970d32496c75d82a51d7a12f418287550c4d0a9692082f1010607b402f80c10dce1f5c3bc86e50fd21cb4384854f00220a94069830525f6162a75dcec71cee176475d4ec7a4820bc404181ed00be030437387d70ef21b943f4872d0e121b8c3f387870736153c00892f925ea162c285841d087e10f4763525ba4820bc404181ed00be030437187e70f0e153c97e82fd054a3af425e86270d8e161c3168eb50b1a496a152d24105e2020c0f6805f01821b9c3eb87790dca1fa439687090dc61f9c3c386cb0736153c00892f70872491420e846d0912142c93988ff054a162c15980c9097a029c6fc52fd8a9e4bf495a8ebca5fb4904178808303da017c06086e70fae1de437287e90e5a1c2437187e70f0e0e6c2a7801125f24bd497b858b05fe4bee28592dd08394be602f8439248a1074236850b054e162c11884bd1cfd4bde02f92f50b16142c20e843d0c563b2297ac4af097a3b0a922c05f0872107492284cea483153c92092e3811e4b8625a847ea48307b42a792cb25c64b8425391b1093a128c941806d232e3ad404688cd250a431c90183671ca6490474a82fb25d14b8697182f903da153c041805f01821b9c3eb86fb25c232c497a8e83232e12e470d858b0216142c0a681731d114bd665892ef8baa3a32970d2e305f2020c0f6805f01821b9c3eb86fb0a9e4b9c97792f30aa23aa48cb84b925c23882979c05f1cea465c25c8e190b16042c285814d02e639ea978c05f22a63a6470e817302a14bbe17c81ed08264784975c08300be030437387d70ef20f942ed92ed01a6162c28592eb08394bb604686e30fce1b2c02f82b1046e397c01d807725d710f473d52e98d2e12e42c380d501fe03ec2d452e785f2020c0f68e710bb6))) (q (q (ReplayFast.packedGroup 6 0x495e7478e870d4a03fc4cf80d4a4a34c2c891923d247e37b4922c39b0d4a327a91fd1231d8612b4759523d9d0e12b47415123896212ec755437f81820dfc3724eaf897a12c475f4ead8b52161a732c52d0b15395e285805f1d06149470d8e89021605cc0a64ded9d5e3a2c76690ef0736494475c4c41854a020c7668e8b25923ae41f2926e91f732c43528c9f0af60e6c2c88e888fbb069400180768e37163c2bd461d854a32f41cd856b193d001e144800684a30bbc89941bb85fe1872003c007054a19a432e81ed0376125412885872182163438d87eb21de465c1bb9285238a1f749018367187a186c61b47dd80de3b0c97b8ec9218e1bdc3ee8e5d0fce4c323f5c495251d1c6e24a8413251d094624a8251223e3b3425384a324ce49f2128c495218106ee0f680070106017c0dd82512182495406086e70fae1de437d871b08f64bcc0dd800704a207b4041805f054a430492a80c10dce1f5c3bc86fb0e3611ec37187e70e221b2c2c3858d0b16142c2b2806f0cd2197492d92b7218e1fac8cb83771c2a1d5c8e2820c8fd73944756817b0412490c0d781b31cca23ec6f6471b8b16142c02f92f725ba3102128c4af25ea4bf498541bb800e0a9412890c1037639f473c8e7f0d4a03fc64f899b133e03541cd8e56837707b4041805f000e0944860925501821ba43e1879d054a06ec20990ef0e361fac1cd8c99247a327a3f5d0ef082601b40f680832446448c90c82fb0fd5488e75f8e8b098f03fc263512380da07b415286a5257a267c2bd912301aa0bec152865d0d2e3a2434a85351b45448e0cc869b01fe03c407d93031caa077475dc1b324d91c6e0f6808300be030437287e90f061cb438482a51d8648fc3e680ff073608c4008847311de068c1508095035e0acc0548df88377495400382a524fa176c37287e90e5a1c240f682a501063b0c91f80ff073608c40d181a50542448c08382b31c2206ec8908df884a307b400382a50106017c06680d31d76495406086e30fce1b5c365871b244649342568ebf1d861a9464f839b1d0e4c0c16082b1055a00dc734801b005a08ac159924304a2025c0b3834f024a06bc0a18e0ca44707b4041805f01821ba43e1879d054a488c73e8e7f0efb1df495e52238bb607b4041805f01821b943f487830e5a1c241528ec3247e12ac95c922187363b0600881a30ac211ca75dc00709623a8625d8e791d5611e62ec8ec086ff1fa43c14007800e125424c849d092e43043e6400783da0dfc26082a50106017c34b80070b16161c28590c124aa030437286e70fd21f5c384872d0f061de437d847708f24bdc979806d21de465c92d928d0b524b9c07d84c7811a0bec06a44798b16142c860808303da017c06086e70fae1de423b86e50fd21e0c37187e70f0e1b2c2c3858d1d663ab422784cf24420a940418ebb091249bc6f682c31d0511de02f84391881001e0f6837f054a020c02f84b9097a12d492a80c10dc61b9437387e70fd21f5c3c387830ef2001c73a8e771cfe0f9493d9244800f020c0f6805f01821b943f487830e5a1b8c3f386d7096a12e406980cd054a131c21c8ec71d5211e423b84730bee001c75044c7810607b402f80c10dca1fa43c1872d0dc61f9c36584bd097212d406882a5098e3aa423c8ebb08e5131e04181ed00be030437387d70ef21b943f487090dc61f9c36582a5098e0e6c0d28103001e000c08585db083a01d49538e2a898f020c0f6805f0182176c91f437f86fe131c636c49b092e461a263d22306fe0a948609255098e49f2265c0fb01a9131e877808303da017c06086e50fd21e0c15284cb089e31b4263839b193e495c76444c78dd21f0c3ce86e50fd21e0c0f682a50106131c91f4c6d885601b41ee8422899743bc37287e90f061c2437187e70d9607b4152808300be4a64265839b193e068c0d281af000601d40b38c6d24af49bc98c4c6da4ae31b2265d0ef00da1ba43e1879d0dca1fa43c181ed054a020c91f93170d4a15ec2c88e8905f61fac19584730996368292bc0fb24ad49f67578eb30d4a327c6ce899b0c160e6c6d08e8305f60cae04682ad06560352911c49506fe0a94041805f03da488c92a80c10dca1ba43f487c30f061e7492690ef24fa4afc98884c7073649bc64f93198d4a3ae2263d3170d4a15ec2638d4ea62f3ae47458473058612246fa531186fe017c1529223092a020c0f6925501824afc92686e90f861e7493e844f085603441ee93110a161092988c1ed092a4af476252bf8dca1fa4396870903da020c3e6923f00224afa93ed0ef0dca1fa43c184c1054a1a5c34c9299257e49f43528d9d0c1619146d0527d83da125406980cd054a020c93e52bf8dca1fa43c1870903da125406480cd054a020c3e6923f08e60e6c242848903463a9c6fc81af00aa029293ed27d1d7249bc74552bd8d4a15fa94cc6e30fce1b2c75d525787aa0882926c0d3019a0a947578eb30d4a327c6ce839b0c163a0c92b8da0a44707b424a80d3019a020c25b84bb1d5239d417a80c10dc61b943f387e90dae1c24396878308f211cc00380111d433a0c16182ad1bda0acc04d447985ea03240668083090a12247508ded05860154741924d014d0dfe1bf90c124aa10e424c82a50106066402f81ed01821b9437386e90fd21f5c3e187090ef21e74620850b08f203ec911808f0906) (ReplayFast.packedGroup 6 0x34c97647dd8eea176c961477583da1dd43ee82f118da020c02f80c10dca1fa4396870900f2448c00782a50736327c47781a5034600340d782a105660adc15a8e5f197b017c06086e70fae1c9437187e70e7a48da636c07903da020c02f87dd05e2030437387d70e4a1b8c3f3873d0eea448c00782a518da39e23eec07903da1dd4891800f000e0bac96692731d1a114c74447758eea1f74178800f054a020c02f80c10dca1fa4384872d197a0e6c47781a5034600340d782a105660adc15a8e5f9bca472472f4cbd8dce1f5c39286e30fce1cf4258805f18db44cc1b086210c5a471418b47dd80f211e473c4775801e1f74258929f0eea07b48dd92728fbb003c03c8e791d0e0bd4046830305620ab40f6822b0566492a007c079000e3a5c152808300be07b43ee8e9f05f2030437286e70fd21f5c384872d0f061bec0078e93232231b4658928b1d0131b62568e9f03da0a9434b86991ce64b7474d88fb8d4a1ece32387b2801f001c0f687dd24f632c400747dd800e01e474b84b125b601e40038e97096207b4152808300be4b4406086e50fd21c2439687830fba46449668e8119ee3b023eec00703da01e474b929f001f3a04007843d1d3101e600382a50cd2197403c84950932127424b8c6d0f9a490447d90ef232e39dc3ee92ca91f7126424b8c6d25c63aa23eec3771c4211de1cd836717e101e626080070d2e1a6423b864b00f20a94041805f257223ec65e8cb1247207b406086e70fae1bec3ee8633257e326c6f6839b1cae162a3eec477197a32c491c808300be0a9403c84c1000e1a5c34c864b03da030437287e90f061cb438486e30fce1b2c0cc87dc997b07b423b92550106017c06086e30fce1cf495c84c1000e1a5c34c864b054a32f43198da119364b261d98316997b32f4046847724aa020c02f80c10dc61f9c36592b91cfe4a3403b844f1d914a36041805f01821b943f48709054a00d40018005006e06849258df9035e0acc0554cbd88ee4954041805f01821b9c3eb86fb0dca1fa43c1872d0e120a9403c84c1000e1a5c34c864b257232f487788fb2592162c97992f725ce1494285925b251923ee95c847725d632c491c81ed0106017c06086e90f861e7437287e90f061cb438486e30fce1b2c65884c1000e1a5c34c84770c9601e4152819925e212e46f688fb0fb94bc67598e830c660e6c64d52eb83da11dc95c9255054a01e423b84c1000e1a5c34c864b197a12e406980cd25920ac4156822b0566492c73f92bf1cf9492e041805f01821b9c3eb8725054a44bc925827aa593020c02f80c10dca1fa43c1872d0e121b8c3f386cb0982001c34b869908ee192c03c82a5033237b495f87dd8f9a3a3c73680110fba326c2648472a57f18cc3528da0997b32f475952b98982001c34b869908ee192c03c82a50106017c7498e9f257207b417c808d119a030473986e70fae1bec96492bf25bb162c292850b25e14b2600382a509724afe74d92a78d4a1ece6ce85858c16368223bc0790982001c152808300be11dc2c28cb124520bac25b84bb03da3aa474180c10dca1fa4384872d0f06004424384728b0b130400386970d32193c2c2461d8faa1eca2c2c4c100f211dc31082a50106017c06680d3097607b473a82f501821b8c37387e70fae1cf439286230c5a44b418b82b3238a0ab41b091331d0511de00386970d323a4c25d864f0c4101e60f6861d00f232c491c808300be030437287e90e121b8c3f387870d960a9400384c10d2e1a6432592b90b0a10e495f8e8f0c66368426a86a50b1a161c7454079800e18742c282a50106017c92a807903da030203cd25509821a5c34c864b08721b8c37387e70fae1b2c3bc872508ee142c2c5927b197a4a5c034850b00be39fc94b807700f200140b3827b06c2058a93dce730bb63a7a30ec0070982161491481ed0c3948a634b86992451187621c808300be187417880c10dc61b943f387e90d961c2495f400f8106017c00382f101821b9c3eb87790dca1fa438486e30fce1b2c14c82a519ee23b40d28103001e000c085841d00ea4a9c70e461d800e4b4430e858508724a74939c08300be030437387d70e4a1b943f487090dc61f9c39e86cb054a39c403b8003000a18840d2827b0c5a0eb418b461d800e3a04181927a8b0b07b415280070b0a32c430e92390872020c02f80c10dc61b943f387e90d961c2493992bf87361f76152808300be1f7295cccf71d3e326464f92998c1a326a939c4c10d2e1a643258e811d1e32f631991aa8c3b07b425b84bd0192034c0668439054a020c02f8cbd05e2030437186e50fce1fa436587870e12188c939862d09aa134430e8eb909120e6c6fa81a3250b06bc052461d8872187265ec4b7097a16146588439000e020c02f8e8b197a3a022c2c1ed0b0946ae6d086151b351616003928524aa46ac14c808300be0304209843925724a6473e8e7f096a16148f052b9853249541529299248a39fa94cc08300be030437287e90e121b8c3f386cb054a066403b85db000639b40d2528fa48a3a7a8d5c00701a6033426092850f120ab415882b30062104c041805f01821b8c37387e70fae1b2c3bc8481097e4bac8d58ebc8f131e24747528581a649ee260800724df1a5c34c864f0c4532f617580c1197a1434744526da37e3ad2933c4950932127424b92db0f99)) (q (ReplayFast.packedGroup 6 0x6ea18ed0c10aee0bfc00380cd096e12f425d831d0ada0a9403c82f508f115de06c80e5260511e624a82ff001e11e22b6c0071c7202cc741431d800e38c40598e70854b001c71d8e850167466c0d6400f800e049c236800e80f307c40fa8e2722623902007c0870872017c06086e30c461f9c31692ae800f001c07280e301c20a9400780b300f24c1c9478e9a80f30a240598299054a001c07180d901ca003c03c80e1073632642bb841321de0c7492285f71bda431c729431d800e035c15280b3073623bc47680e101ca003c07182990ada035418f831d1936316c31d87d10ede1db41e64577854a02cc1cd800f193e326430a8e7f25863aca2b6cc9f1932494430a847ba58639fa059c00701c6003c05992b11d3e3a0404488cd232902ce152800701b2039400780e126024c14059806b19620bf4745925725de4942059c00701b2496407080e5260a003c98082a501ae02cc2ed927d00da488c3528d9d133e035418f858481670a9400380e301b203940078079095a176c92640799d2e3b0c981839b248a326475f85f71d6a12d4936400f800e039407180d7054a003c25881bb08f64ac4044839b11da03541828e7300f230145f89153071e28640ae810d1d3205e47034079801e12c40dd800701ca038c23d839b054a035c958808911da03541828e7301c2393405880b30106017c334865d06c20ddc899837d031a3a9c394400f800e039406c80e301ae0a9474b8df126060bfc1cd808911da03541448ea0800f003c00382a50d361a5c3d98079223e1f74620839b1932327c30d8ecd218e0f6c72e81a38796316a03cc07903460c1436341a39d2601e43f587b3000e0a9434d86690cba1a5c1cd81a3218e0f6c6028c5b06ee0f2c8cb8e50834715b415287b3073623b403c87eb001e39f40d18bf1180a0d9c713838f143205740868ec502f2383a0d1c39b054a39f405e80bf0106017c1b0913306fa0e0c3948c5b0f420f2c3878e59034603f40d782208adb003c24a8079237e1ecc1cd82a5193e003c2b68c950aee322c25092010aca23b414c80070d361a5c9568ec117e230141b383db043208741c49171156628645cc815d024a04347054ec1854a02f405f808300be19a432e869706c20ddc899815906fa1ca42d28ea78f42088438781af03453a4e03c87eb0f66003c252849f000e0a941cd8e9325c64be2749c2990d361a6475c91a105be37d4746c2b7167901e63d9800f092a01e400382a50cd21974914839b1cf23a3475590ef1d6a128495b91d106ce0ddc5f84e8d801e01e424f84a51d6a4b8c75f47eb801e125496d800700f23a5c00782a50d3619a432e86970fd63a4c8c884a11d36431c8cb83db06ee30168e28c048fd7003c003849f094a3a549718e9a8f67003c00382a50d3619a432e86970f66447c3ee8c411cae129c2519283011a23348c390c70fd60f6c8d38e69a32e0ddc72fc3cb1809395e34d86971d9a431c1ed8e5d1d920f2c0bd8c050706289a620c00f00f23b0c25187eb21de3ad23eed1931d3d1ece00780070eea1ecc90c846709424b2c74547b3894a4b4c9718e8a8eeb1254966447b9d2e3a0418192a2801f11ec3ba807903da020c02f800f000e0bac06086e50fd21cb438482a50736326464f88ef034a068c0068107035e0a8415982b7056a1ecc30a87dc9197142c2c547dd9c2237e473780570fb91ece64f8c990d2e1a6432592991d8511ee3ba807903da020c02f800f000e11ec65882eb01821ba43e1879d0dce1f5c37d82a50d2e1a6474787b324a2232c2c58ded0d4a191c74688fb8c623682465ce8f054a142c72b92bd1bd91ece3d9847b196201e474387751d1e07b4041805f001e001c17580c10dd21f0c3ce86e50fd21e0c384806b054a066434d869711f6471460283db218e232c620818d25764af247dccb101060d841b792951c36162c08592de8f6711ec65880791d0e1dd474781ed0106017c00782eb01821ba43e1879d0dca1fa43c182a5095e12ac6208e850d4a0f94239855d0af51dd603c81ed0106017c007847b05d6030437287e90e5a1c243ba830500f2001c1528083073623bc0d281a3001a041c0d782a105660adc15a86c71c1a37c4734922900ae03240514775860a32c43638e8688f707b4007808300be1dd492a80c10dc61b9437387e70fd21f5c365873d0e121c9423d87b3054a01e414c925124aa0e6c64c91bf11f631b69038e7e91f707b404182a507360694001810311da327c02f913300e60d84760816702ba4a423d9c47b03da020c02f877524aa030437387d70df6001c15286970d321ecc73f92f311f639f23d9c47b00f207b4041805f0eea495406086e30fce1cf40078007054a1a5c34c8c6d1cbe023475387b31d83185430892c919313a9e007808300be030437187e70d963acc94690c900ee3a9c2248ec89cbf11ec3ba800f00f2001c152869b0d2e0c1c7478e8324a201b49738ded0d4a267c06a80fd07b6494c7254c6d8d2e1a643258ec3239646aa23dc07903da020c02f877524aa030437287e90e5a1c2437187e70d96003c209930908f60e6c15280831932327c47781a50346003408381af0c2a0a84708926b05660adc02c8df90fbb03cc051477d855e0acc896447b854a1dd40f6808300be495406086e90f861e7437387d70ef21f7473f8e7118da11ec3be8e7c98db) (q (ReplayFast.packedGroup 6 0x380c73b808502d6053437b86fd0fce1f0c36586e90ada0302211cea11d92161c007831b0fd6022c8988eaf035a0084087802f25a21a5c34c86211c12108c89cc4dd0c9d448e1b381528adb19a432e8377001e001c093869b0d2e125c237856d180a431c1ed4ec9801e3a8418d87eb011644c48a68eaf035a00840878cbd06064b4402f8ec91ce248bc70c8e031cfa02140b5920122513b260078ea106361fac04591311d5e06b4010810f005e4b44704865d0cce493a65ec6970d32189c06a8cbd0c9d382670f8ec91c1132f634d91228fd74b440038e351c7638e471880e30fd6162c2928e131c7e07c496c47eb800e4b347198127010e38d4071805f00f239048c28cbd0c4218b4896829d0a9a327a18dcea1001e1a6c3f5808b229a06b4010810f063648a418280d5224703f407981e086373a8420987eb22623b140078eaf011606b408792d10c560c0c18d90cd9cee38847058ec986ce05ac8a34ec5800e19743338e6500f13abe07080e323324ac218dc3e5093e021c968808b035a043c081913100be030437186e50dce1f9c3f487d70d961adc37d872506363abc760ce191c0647f493b4eaf811606b408781032262017c1188013007237ec1b391328637022c0d6810f2262381470d831b1ce11fae75092db0fd53a8600780d31c1b12c4937463b85e20bac740431d863a017c7028e1b1d0e00e493c456d863a39e47118e0d063705ac8f1400f801e15b418d8cb105fa18ec8df8576863715b40038ea10636023c87784831c7200bc0d6431b9d42003c92a856d000e049c02f86690cba3abc0459131229a06b431d8377035e040c08782fb0636162c2858e931d8217dc73b8e211c160d9c01c816b029e1bdc3f386ef02513b068988e851c3607c47594e9380be38ac7478e7f03e20d9c89c8e2686370bec8988007024e01e47498eb32432461c73b8e210d4a0d9c5fe829d166a0c6c3058c509d67022c0d6810f020644c4003812700be021c25185f71ce2381470d816b06ce052c37e87c30dd2030407080d91c96457c6f34e93800e01e404581ad021e040c898805f1d1e3b347138085223e1bf43e186e91d260302757c0071c7215dc036808d05f60ab419280d49d4315b4750858b0826003c32e8667078244c42964ea1801e15b40038ea108ce023c241802f22363a9e8ed8e449d43003c20992550ada001c09391b1078218ec17d8789010a3a642fb91e09d33022c0d681032262001c03c8e2b252e39fc1b391ff1d27038406c86c68c771a6c31d4577800e49c22b6c289000e15b4620807901a60334007812724aa15dc91f8e93226206b40168103021e0ac491e85f71d3243bc9528eaa9d330a9418e84ad1d513a4e71e84ad1c71310606980cd000e049c25792f5096a38f475a81ad0bee00b41588e868aef003c2b680d30aee4a949844577800e01e4007925501a6033409383c1226206b40168103021e0ac415280e101b21e2436385f71ca6457c6f7456d8512001c2bb856d00f2003c92a8c408adb034c06880cd000e049c76392e9096a15b42fb8ea89883039424a80d3019a017c6209131035a00b4081810f05620a9423390ef243239d470f8e09010a0d9c0b59174854b1254003812700be0a9404280c10dce1f5c37d8e270bee39dc710871b1c15389e02f8e2b1c221c6c73f42a5892a034c066805f00de0a947388e1b010e0d9c060917724253106072849501a60334003812700be38e472290ef219a38ec16082c3055a021c7178ddf0566030401d8489237a026a2bbc00f0aee0a2425fc0d3019a06b401682b1021e040c8988007024e12fc25a8c411bdb07c47158e2118db17dc70d4c41a472039424a8007024e017c3c4808501821b9c3eb86fb18da017c2ed8e2b1c221c6e1b39210897f104c06681ad005e130424084be8d8f39748af8df88aef039424a8007024e017c72282f9078232c48b790cd096a01e472080c10d4a1b8c37386e90fce1f5c3e187870ef21e74962871a8783001c72285db1c61003e17f862b001e06ec18e80070cba199c0668495096e12f425d80790d8e15dc71e8eaf1d6a44c40d680871c4614c408185171aea322c1e08c408d8f001c25e80790976125406681bb063a0bfc02f856d010a0bc406086e30fce1b2c3634c41877e47fa2bbc2890aed233628b92768aef001c25e8079096e125406681bb063a0bfc4668e77054a38ec75c82f5010a15da466c007097a01e424a80cd05fe1fac89881ad005a0ac446688ed85e20bd473848cd87ca021c21c81bb063a017c06086e70fae1de498a841c8fd7001c3d9ce310bb2390a31dc08b229a06b4010810f0c760352007c2ff03760c74007862a88ff022c23f431d800e038406c80e51caa37c48af8e3c801f001c25e8079097612dc24a80cd063a0bc404281bb05fe017c06086e30dce1f9c3eb86cb0df61b1c0078e3d1d5e44c40d68e230206043c28b92771c191b1e003805f1c7244c40d68e1f021e38242c2c03902d601ca007c00700be003c71d8eb9226206b47108103021e145c93b8e0a8aef44c40d68e2102060d9c931431d83760bfc003869b0aee0c746588e871c66499c045914d035a043c2c2930f0c7703c407d81e08b0b001c71991311c36022c0d6810f1c0a05ac01c812700be12dc25e84bb054a3a2c2b684710872145c03a8479883a455c36541bb8962) (ReplayFast.packedGroup 6 0x1b84334865d06ee0e6c0498e771c423af41b38bfd0c2a2fda049c39b082619a432e837711da1b1c07b80930aa232642b685f706ce39fa37ac553250e0d9c73e4093873622c44598bf117ee11bc2a9856d0bee11c40858e7f1d9a3b1c118858b0a16496c0a986fd0df61f0c3eb86bb0e621c2c00982a1033e00d404982b3035e028c6fc46e1897e1b8414884bf24e219a432e847906ee1bd238dc65d0cce399237bca9507722aaa37ac39b0aa232645f885f71cfe0d9c70f85db1c551b1e0038dc71b7e4c4c6ec4291897e49c4334865d08f20ddc47680071b9239c470d8e8f00c6042c1b3831d08261b1c25c858b0a16054c37e87c30e4e0a44730822d04f51b1e74592810b0b1a9461e44778cd219741bb80071b8e36fc2ba847688f311e425f858524e11ad61cd92688aff3b3434b857e8c770c7c06a457f8b4e15fc7614585852a15da2bfc39b248a32542ca8e5c88f74b1c2a99251248a11ea2bbc0071b8e373c6ec839b0bee32642ba854fa32e13362ed8dcc897f4304003831b097a001c26684bf052a3752266c007052a373a25fc4bb2352125423c88ed22de13343f486e50eee030414a8553097646a425e84950376001c34b8dd11b9a0e6c1f28c9f097e168464a44bf8ad612fa266c495090512fe266841c89071e0c39687090aa64882211c6e90f861e7424184231d15120e0038dc903163a1474784a31c661a942a9857b0afe29a429b8e8888f3001c14a8dc88847465c18ec7891d050c6e14a8dc0854b0a840068231034a39dc2a98e7c816312f4914400f8f861bd2003c00f000e0a9404780b100d632c431d929b06364b8403c431ba1de023c003831b084638e218dc08f063a0c6c211ce7b03590f7631984d08637001c02f8e351c2645bc72280e3094e030437186e70dd61f9c3eb87a10f0e1de43e2831b25fe0f741f48e370866107428585170b16390218ec00700be44c471a916f1c8a038c25380c10dc61b9c37587e70fae1e8436587870ef21f1418d92ff005e0f741f48e37007a10cc954431b800e39142538e3501c61a5c34c84ab096a38f43258e4125824afa058c2a521de001c02f831b016202f403c84b50b164bfc762850b07ba0fa48988e371c723a9401e847900ed0c6e00792d1054a43bc0478467000e0c6c8c88e391cea038c89881ad021e382218dc2a5063643bc04786690cba199c18e9131035a0ddc0178483097e12ac25a8e231cf23b0c75f853106ce1a9428b8c30863b0c6c23380071d4d0c6e8778007096e4bfc017911b0f6638e2152c007024e0c6c18e8cb10aee44c46f6831b063a32c42bb808b035a043c0078eaf2262001c09383c124720a9402f806f0d361a5c21187cd1c42382c742803902d6021435a80c1092a490488f861b1d6a3ae486383db234e0f2c0cb8a2c88470c6c18e8cb10aee022c0d6810f001e3abc8988007024e0f0491c805f00de1a6c34b80870ada108c06084a1094611bc24b8e111d9a3b0c0b590c707b639740cb83cb144d108e0038127196215b402f86e30fce1b2c21185f70b0a3812211c6e30fce1b2c02f85851c210c76152831b001e001c34b869924aa0c740459131229a06b4087842303e2079c03c8e1d1c56387c7108e150972161c863915f0426192c7118ddd1c4a18cc24489c11495108e007831b054a495418e808b035a043c7579131219a0c6c92a800f054a0c7400381270846153c3ee84a1094611bc24b8e571d85153e8e08087011606b408781031d5e44c402f80c10dce1f5c37d8e270a9e021c02f80c10dc61f9c39e82b3000e049c30583128a9f017c70e8e070e3639ca211c08b035a043c08191311d663a4a18ec0071c8a15dc71a8e3b1c7238c404384a3063a07c403c91971c250c76071808d000e049c02f80c10dc61b9c37487e70fae1f0c36587250f3a0c74709836704f6182c115877c863b038c00391971c821a9418e810d1bfa478c0bc8e3e863b01b4046800700be0c7492180731c5e00d401e823700660f9c71b431d800e465c720806d00be059c0ae815f06c2142c13d857d1c7e00142a08076854b0c6c0078007024e0a94658857722623abc1e08ded0aee022c0d6810f226248e420991b100be108c18e8e851c42382c042803902d6030437187e70d9647d403a431da262104c32e86671cca48e402f808701821b8c3f387110d96001c09391310ada022c0d6810f229a06bc2578c41063a153c2fb922b0d8e0f2c10344238aee022c0d6810f020644c420991b1000e049c02f8423010e030437387d70df615b437b85f7252e49dc70846f780be38144668e8a8adb31b4715442380be3a147108e0b1d7202140b5851724690f0674a8e810bee3a7a152c4130636001c1e09131054a01e476284bf18810a96007831b24aa0f0404581ad021e040c016865d22623abc2098667054a399418d9255001e0f0404591311d5e06b40168103021e0a9420991b100be15b406086e70fae1bec760831b24aa0f042b684132362108a2b6c413010e1b82211c5db1d310a9606982b105490c6e75092db06363a8400780070fd6022c898914d035a06bc010810f197a0c0c21180b703e207d40f380791c3a37ec70d8e150072457c8638e251bba4adc4e082b7089e2f8a211c00f1d420c6c3f5808b2262453475781ad0042043c65e830302064b4402f8ec90b16142c2118e711c32))))) (q (q (q (ReplayFast.packedGroup 6 0xa943f486e50e461d8423480c1078a1bd418580df22651bd61cd88b0878b019c07e90c725a207b432e866707920f140ca8361227e1bd2152c0830e121cb439382a4890703f4863809325a207b404180071b8e11dc2ba8dd500c608c42508483031a1fa439187610e164774602470b80d202241cd81ed01060f241e2836102ba006408181a50e1a1f0c39891a305411b5e1cd809325a207b4041869b0d320b7c36b870b056e037459e8867167e154c2378e7d018208c487246d7800e15d47468dba87ef0e6c07e90c7000e1a6c34c8dcb1d36154c477829305b6398c59e82b9227637a2139c0fd218e4b440f680070d361a646e48e811ce23a2c03184a10aa609cc04489c084e7001c6e4819500ce431c74580fd0106379c06e80c10dc61b9437487e70fd21f0c36b87090f3a0fdc111858d0af23a24285850f0a1a386c741815f005e09ca1fbc0dd010606bc0d082930006437404b401181261a6c34b83db002239c47398e4906570e6c3f540118d2e1a6c04983db009a12c496880830d32018c26685870b16163428587cd01e60fdc1cd823114f22aac19588cd0e560044458830b05421cbc3eb872504f6037e1dc80df16891cae334865d093e11bc3958e50802308c41cd806303da020c060925b0dca1b9c70a87e90fae465c384872d0ef200447284aab800e370c3f5c3cb18c21fac62d4a798126013426692d10d2e1a6c1ed84b10b0e16343e680f30112001c34c8dcb138301248ce472b98c2465c1bb872a80230044150841d056610ac8db91b887ef12c42c3858d0b161a5c34d83db25a2001c6e48e811c960f2c073832b138222c2195c04900ce022433486650cba199c602837702b605648cb90c507ee0a4c19549c183da020c334865d0336082c38b87c30dd2030423792d516ee465c1bb47cd80c607b4041869b0d320b7c0ee87b3073608c43e6856d1382378415b80dd167e0a84237921a93830e6c2b688cd879622c663087eb88da315a3e6c39b000e372c7268de9036629e415c82931cc51ece0f680831d02379c72581b301ba0f2c3c4c20b15962b1438b846f16f51e0e37480c0899b018c34b869b01260f6c96881ed0106068c14884cd07361e0c37e85531cb20f2c0738c6108de030437287e90e121cb415282b5052639aa37ec0490d2e1a6c1ed86690cca197434c8c0518b60ddc1e5818f218a0a4c2e88e4f1c8e1bf472d4783809219a4332865d0d323a6c2a98c0506ee063c86282931d2217447318e9d0dfb16f464b44cd8092024407c80670d2e1a6c1ed84c10cd219747408e4b2526397c1bb818f00fa116c91242918d361a6416f81dd05220e6c266856d0aa6396492f8df48adb316c59e83cb056e3782266ce4d1bd23a6c0d9855315650a467408de71c963a2c0d983cb0aa62b120d1c0071b92372c6e185750736068a026c0930d361a642b6804d1ce20e6c14884cd014f037c05344cd9ce639c473c869b0d320b7c6f28489056e2cea148c04d1ce20e6c0498e730d361a5c1ed8e490796316c2a984cd1cf90136049856d05221ddc37e804c8efb125c8fd40a78092022407a80a681bf0a4c16d404d897a162c28585870b1a159403192d10d361a6416f87830736013474b8df1056e2cfc59e846d1675013603181ed0106125c0268de91be603ac060925b0dce37743eb877d239d013624b839b01ea018c03381ed0106037c24480c124b62cec37182b705721f9c70e8e630f0e062c02684cf085601f23c1c4bd0b16142c96881ed01063a046f38e871d12037424b80c1259e1b9c74187d70efb0f9421a90a48eef1bf43704727856646e489081af1c1e041c0cf46fd8092022407a919e8dc31a6c34c82df0dc20e6c38586fd1d2e3afc15b855316791c2e34d869905be37a46fa85530d8e2cf237ec489167631f415b85531d351b8634d869905be3a046f38e8b1d0e154c2448b5b0d8f0a4c86e4291812615b4968869b0d2e0f6c14884cd0c4f018c0f680830afe0e6c11886270dca1fa439682a105661612313c6271d2e395475f80e722c9189e24b80c101d603a47264585809203b48b5457f8d2e169c7408e4b1d163a1c1e585530b2a337a148c6970d36024c1ed81dd099a1a6c34c82df0d2e169c2bf839b0522154c5598c7d192a316c59e8095040237822bfc6970b4e3a046f38e4b1d163a1c24483cb0b2a33222b6d2d103da020c0038dc71ba237246e5806301d6125c1cd823101821b943f487090e5a0a8415982b7056a36ec6e2808900a615b489080ef1b7a028c08381af033d15b61cd86970136133625e8eac8657091c019431b800e371c6df8dd90aea37541b385848587001c34d8dd90aea37546e192451b920b0c0ee8ebb1b750b062a992450afd0a466fa8e591d7e06cc2448aae81371a5c2d380070aea37546e88dc30b2a3252049c093000e0c6a049c0830522024c04682fb0562008c15682b305860b040f6832b097e0a54003809b1b9d12fe07f84ad01a9026e0038dd90946371c031809a88f303fc25780d486570a4414a80071b8e13346ec4291800e0c6c049832b09760a42195c08d05f60ac4011832b0c4d0a4604182910376024c04682fb055a0acc16182c1053246a496a8295000e373c04dc0071b8e37446e28dbb05ea010424480df1b6a026a049c093052207b4938429183da4ad403c4093a2de11e425f92710522) (ReplayFast.packedGroup 6 0x3d4031911f0aa630140ca829306c20ddc73790d7045a08a40d7827b0b1a1ca43d0870f0f3e06842bc81030a16057a06fc01101be0a8673b91f11d79037e34b8093014e004434c80df05420fdc73e831b8c8e0c6a1fbc2a10d2e1a64323831b078b175c765431d85760374897431b8aa64a9a150c2a107924b440f68083000e199434b86991bb239fc76681950526018c88f8553059237e4024837d0c8e1734767831d06ce0c6c715431d9872178c61a431b800e376407a806700fa023432e866702ba058c01682af0566449c89e8ec2859339bc06e82bb03450a868ca8e9e81bf024c0538011000e0a84164831b1b8e39c473e87770dae037c922431b8126004405382a10592128c18386690cba0f1404480ef07ee0ddc18d80670eee035426084ad08f60c721fbc0a709460f1407780890022024c183806901aa0c742bb839b0bee1ddc06f8c98863b001c6e4831d095a1dda1e2c0630126029c150801125a207b404183c50dae379c06e842301810b26003869b0d3237647478e6d1d9a0a4c2a982db1cde0b0615a8b3c8543001c6e58e8107ee1dda0d1ce7f00c644ba053c6970d36024c1ed801125a207b40418007014e373c73b8e951d7a394c03183cb01ce068c04682a11d720b04164858709861c5c3e186e90e86030430991c6859312542bf42c19d2a394c07380830d3637bc0ee82910366034c5678acb0b0e186c2c6887c8543394c75e81ed0106447c35280c119d2319c371819b0fce1c4410585931d6d068e74a8e530796001c6e780671d7a1a5c34d83db0d320c1c742804d073602240768c6118ce09cc06a860d095e192c63140a78d2e1a6c04983db0022029c15081a305920b04334865d08ee465c1bb8551180911de72e84771c910b0604692d103da020c00383cb01ce133473f8dc724060b042c384c30e2e1f0c37480c10adb01848d491971c310b0673f86970d3212bc32582c11cf1133607383cb011a07b40418063099a128c06086e30fce1c442b6857f0986161a2bfc063011a034c15682b3225d15b60f6808301ce018c25183cb000e15b42c5850b24b6153c6df456d811a001c06984af055a0acc8b944cd80c6039c1e5808d03da020c0038dd90906161c2c5850b09861c5438b87d70f861bec37480c1093e4acc0859122898716340768049250a082a241c063011a034c97a82ad0566449a164c56525a21a6c0ee829101a6161c2c5858d0a160b247248e5d234e378406e925b1c2a465c23bc5db1ca10b260f680830796039c1648de5036621143c442c983da020c0318789036637e4251925b1bba176c8e741a38d2e1a6c04983db00220b2424183cb08ee39fc9018e7d0aa624540d144838d2e1a6472e8e590aa61a9432388fb1cb511de34b869b07b60f2c23b855119c633a4306917919c911de073806325a207b40418ecd223e154c0608e5f0dce0d843eb8725052609ec1168e6e8593001c6ec8dc30aea37541e586a519d10a8634b869b07b64b440f680071b9639cc72687dd1d3e018c0d18e9b054246942c5850b059246348cb8e1d22a6042c8a4815285930234115822d055e0b2473142a19bd2036c14880d30b16142c92d918f1c390a46046869b0d32456415641a3a5a207b404186690cba154c3528c0519d20ddc0c78a69040a080c2bd80c10fda1e72053c6970d36024c1ed801125a207b40418699060e0f0405381a300ce0a4404480ed01aa12bc25c864b235211dc1cd82a10efa1b943f487090e5a120c00685510349120e15385f71cba0f2c63186351d9d11de7478e4b1d0e0f2c160c63319f90a4604980110d2e1a6c1ed83c103ba0a441cd869905be15442b642a1a6123aaa148d2d11ce2392c6f38063079606cc3d985571589068e0038dd91b92370c2fb839b25f5029e04980110d2e1a6c1ed83c1014e068c148839b0582133415042c18522068c9688627058239f21e0c3c119ee4992008c0930d361a64008808d06060ab41588023046e0b8c23b80ef098511de0088303011a0ab4159809325a207b404184771cee3a5472980630796039c3ba912e88ef024c00886990d36023418182ad056208dc171802305664b440f68083000e1dd423b84bd01aa03b42418dca88ef1a5c34d83db25a207b40418477090603b4261ce0d01a9120e0038dc71b8647b403183cb225d11de00386971b96393474d80ed0aa6035425885a71d2e165466f8c95076636421e2c093078a1b5c23b83f70dc10f1634d869905be19a432e8377000e37247408e711d16386c2a983670d8e2cba150ce7d0aa61bf2053c6970d36024c1ed8e71099a15fa008c09325a207b404180070d361a640088dcf1cee3a14031823107360f1405382a0854b12c407a806700fa0a94114446981d6126c06042a19d0a3a540038dcf0d361a6416f8def056e037459e82a1168a1cb43f486e5018215cc75c90c71d6a126459d8ea90986124459c84591d450f16742839b000e373c0338e950c124b440f6869b0d2e0f6c72983cb01ce319c02680ed009209cc2b284bd0b0e16342d484c1054a315403e8167041a1c5c3e18743238e19f42f584ee854b1374310427398b6319c34b8eb90ad2169462e404d9d0a3a5434d869925550046049869b0d32013400890c701fa09cc1fb86d70112270424140df80920fdc1cd80fd218e4b440f680830d361a642a98e7d00c6)) (q (ReplayFast.packedGroup 6 0x27647686990d360b8c04986690cba0ddc0438e731c0e37a47318e8122a6010c15c822d04f62cbc394846d0f421b7c04e40c19c3238747148e171bba37ec86e822d01ba00fc04b86db0db21f5c3f4871f0e7e094c2f1831281631a5c34d83db226219a432e8377010e06640938c0508de11c4898809325a2037c04581ad0206043c0588e491c8e37fc1b3822d008609ec00986bd0e5102c604581ad021e45340d781f125a244c404980b101ce0f2c060912f0dc60acc3f391c10e22081c0b4921d056a3812058c0931ce6381c7319153045a452405840dfa262385470e8e1703ce039c1e5912f05660ad48e08e1a8167001c6e580df05d602ca06fc087229a07140d7915f2262001c6e58dbf241e36ec6de82eb00c207c401f80df012e1b643f486e50efa03046e884a1218e375206fc00705660adc8e08dc8816744c40038dcb23da36fc6e181f10796487c6de810502d2001c8988dbf00c2021c8a681af040e1c5438b87d70f861bec374814d0182142c24a84a10b163752058c10502d2052a026c2890099026e33380a70a05013600882950099024e03080631c3101360cc81270116001c6e38dcf009a37642fb8dc905f602ca026c2ff000e18ac25d8dd70bb23732008c007002201341468dc0809b0044146809b0736024c02680111962037c0588285000e372c34d86991b8a0b6c16041a380d60dbc0ae40b1800e15d486980b081bf001c6e58dcf0d2e1a646ec8423218e192c150409b802232c4003828d1b91024e1448010809b1a5c34d809307b6004465880070d32026c6e78e951ca63a1402683cb0736319c630827301be3af4306864718c5037e0248cb10d361a6425e922901be0a1c16d40df81f245aa04dc01101261a5c34d83db051a32c40038dc91b960cac6e140938022001c04d809300220a2c65880071bb21ad46e4409380220bf404984bd0c55024e00880070126026e1458dce81270044049828b0585024e0088cb103760a2c0038dc90736026a008c093002238ec14881a301be476472240df9c6a431c71e80eb092e38c4031808725a212f42c3858b0b1a142c71f82a50592037c3be42c9a18e38f40758497000e370437187e70f0e0b22152c4bd0b0e38fc2c5850b0b1a38d48638e3d01d6125c0038dc101ea018c04383c904320a4c71782a501bf07c4709919701be38e2152c0071b8244bc18e82b32372377a0d1c291002238ec04380931c82068c72286a5054a391471a80071b82199434b8699032a0a4c0538e2f0c8e390c2e68e370c6216f46d842a59c8a1a9471d8e35024e1a5c34c864b1c7a4afc319846d1ad1068e0d184691c6238d42588e41230a01e40038dc125a206541498e2f06360fdc06e8ddf00920a921fbc063225a0ad41fb862a863718b418d44699c6238d4720918500f2001c6e080f500c6019c96883c9032a0a4c717831d1bbe012403e8e4308b6176471c41a39c82461403c8e3100c64b4471a80071b8238f407584690dc61f9c3c381a305930654721863505910fde1818e32834701e471a80631c8211a437187e70e7a03ac1e481a3062d0a460088e3100c638ec043809325a238d4093869b0d2e0f6c71681e701ce0a441fb8e450946030437187e70e7a182c8e343f79c62049c334865d07ee127c2378e691c710fde04383f70c5a068c18d8e3c87ef039c0f3806324b90f0604690ba8523024c00886970d360f6c71892d11c6a38b40738e3b010e079c0318e41230a030437187e70f0e1cf41e58291238e18b418d8e450c62390a18dc4b10c410a467208e2d01ce38ec09386971c7a169c2ca8cdf08da134c0d1c6351c85037e1f284350eaa1072053c04f218900460418093000e07b49688011014e037c86381a31b9e39dc74a8ebd1d6a018c24e80eb0c66030437187e70e7a1e1c1488195059303d40338221045246d42c683f68523485c74a41a38126004405380df218e068c23b831b09461a5c34c864b25a207b4041800707820a446e391d51cf2019c07a81950c66088411491b50b1a01f421584d50f1a1d9c376877d12020ecc4e2429181264b4400880a701be431c34b86990c96068c23b84a305920c6c1e0869b0cd2197424180f5032a0a4c110918b0d2a0a440e8835f072e0ddc8cb8eb085231a6c34c829105c6034c8c4858b0616142c92d85d708f63ac2241d0c7000e19a432e8dd10c66120c1bb8dbf06ce2fe41d98c508907001c2a743c1a31633f2164c0930022029c06f81a30782431c34b86990c9611dc8c582c888ef4b440f680831d3e39fc7618063092e03ac06086e30fce1e1c07580071bb203d40338195044208a476791b50b1a18d41fbc07d085613520d1c6970d32431c32592d103da020c1e481a309460c6c1fb918b08ee475473c83170e8a1e84375856d0ef911de33282930d3217341c8837d08ee36e46d88c510bca3ac41b3847ba32e38a223bc477077e32ba23bc61523c90fde0038dc722da374403183c5818218cc895431b8d2e1a64863864b03ee4c1c74e862f059315448d542a1800e37246e8839b0bee26fa0d1c3c9218e001c6ec8e9f1cfe3b0c07a8293092e03ac73782c9034637e415982b523723a3c10c84830b0d037e00882a101be029c008809307ee0c6c1e28e7c86371a5c34c831a8847001c6e48575248a37521fbd2d103da020c00386690cba376473f8ecd00ce) (ReplayFast.packedGroup 6 0x772674c4090ef932f62ad88ee848b45140a54243848609143384caf810a0b9c0d44c6da3ae0ea48b144cd80c608b42664c6782162402631c08709421b7a62ec2f503ea46ba626c5910af93106851906b0bb642525fec5ef0b8a2fde85b868e96ef01a45bb4489891212147b44be98f5617f25f1c6390d861f825cec4f70a592dee7b881731eb52dde0368528966303f40778f6e965f403c80885d71fe92aae2fb871694f3113c2229008938b0f9c28149c18b36139a4dfc045025125de2fb861e922b04140858f5c89a7134c366490180c248d20cfc105036e07ac0cf9151029923ee02d803281830b9c18880c116f90a8e173822f056a0a8a476c633062d233608a81648fdf12cc3f742d385a603c48b5433186621da2458c5ad0b8121f608781aa908b19ac2e547ef87de437a3f6c5bf0dca1ef23f5c6a90d451fa6300864e8fcf1a5432f85cc8fbf1b1c1a845558ae215523eec4f70a0d1f5e20485088fa71ac42d047cf8d5a1a8a3e6c6ad09ba16a239ac4f70a090e7e1cf86a28d671acc39a475b8eb60cc40ce47c58d0e056429547c38d421a7c32247c18fb61a423dfc6af0d451ee609e85068f6f16dc2da80328f6b085c06a47b3827e0d7a15ec30d05791ec619c839c8f5b021c04285fe8f570a6c3de45ff8b5e17fa3d2c08709461b7a3d1c08901de035230ec61d0bbd1e86079879f80aa458a3cec1f103da07d47f3476381fa1d8a3ccc03d01c6112c03b479783120a823cac671047200cc2da82748f27057c3c7c38302c91c5e15a822f0e2d1e3636580768f1301548b547818b7219c21f9c3f307e219c23bfc08505e236ba1e9c3d907a61a8a3bec4f70a051de61b082a08eef08b4921914304f51dd6028916a8ee70f3c351476f80ae04341ae876d8312050a3b3c18d0441190e00a91628c83190c32086a28ecb16b42e147638b36089a166c0f100a60b348b547618752180c1704755821a05923a8c03703660b0a3a2d20b04111cf60db81288e7712b4210473980621042377c14d22d21bba398c51702a51cb636f92ae8e5700b413a400f801e15b2394c3e701391c9e285809c8e4b1b3c03b472189761c7e1f390de8e3b12b404e42dd8976035216cc2dd0d420b6238bc2e723ce0a8a387c787099d0b5602980ef05aa0754051470d81de45aa385c6cf00e51c2607984e88637021415a822f06350fae1f683eb0ce10b5e02982d722d51c1606e804105761c12261c16f0985029602880a4812707d4049404d80c60132160c05f05810c6e173831a8e0b02048c046fd8936460a37dc56512ed1bd617591c68de70bd492d44bf80da12fa376c1e524e91bae22790e080ef017c03b407380be01ca03ac05f00e9067e041819e84f7018c13d42a3810a0a8a0d0c0830341069604181a4812f020404b4475810e11d220ec0650839054e0308152829b01840a6414f80c2053a0a8c06102a1052e030814a88e7021c239409981020262153c085054d1ba60c681a28dcf1f7c38246e58fbe1eaa2a7c7d70a9d1b8e3eb87928dc31f5c37946df8fce4982266c7e709991b6e3f387c08db31f9c3c046d78ede1db2363c76f0ea11b063b7873a8d7b1e943ca46bb8f9e1efa35cc7cf0f691ade3e7877e8d6b1f3c3d645738fde15ca359c7ef0f71196e3f787b08c5f1d9c3db46278ece1e8a30dc7670f19184e3b387728b2b1e843e244f58f8613d22bfc7c30f3915de3e187168adf1fa42b744d38fd2134a2bac7e90e3915ce3e9865a8ac71e5c2b1456f8f32158a27ac78f09e9004e36080128adb1aec009454f8d72004a269c6b70025133635980128587038402f82c284a3018c12844c3821601848b04483811a43ca055c089015512060478480850701ac14142b1811a0ac2155c08d05550ab604682ac8553023415442af811a0aba0b1c06902c50596034816480fb019c03e40a38112028a054c08901510586034816082bf01a40af41a78116069a0d5c08b035510960368424884f01b4213442180da108223dc467002101e60f6807888ef001c904447180d6429a237c0071bb111a60038dd28853001c6e84423800e373a1fbc0071b990f1e0038dca8787001c6e3432b800e370218ec0071bad02960e880a486370f0c15142c982f608220aec069031a0572161cc4d00e50616034818522950b062cb844f23ed0a9608682a180d20572148c7cf0e710a2e028916284e7038c8f141bb8d5606b6341869481bf0bac06f412780d2063c0ae40df81ce0f2c18840c1a2fe1cb2059c1ed00c60d9c5ce40a5811203bc0524093816647fc0a985730dfe024c1e340b38ae215bc3b183c6813b01b421440938f421d92026d133053a439a008c04d002244c400380931b9e3a54710828d05264b440308e771cce0d9c116827b0e521e8436f809d22be45346f781af0163020406e82bb0082025a04ec011009a024c0038dcf051a39dc1498e67045a4b448988e2100c20d9c13d87210fce1cf4334865d06ee3a540cc81270d361a5c1ed8e5301ce0f2c5f48311053a0acc8e08e848127066409391310d3619a432e8699010e02cc146829306ee024c058915f032a453417181af038a47041af88ed0182027486e80df0792086404381f1035a44bc24a84a108de161c73e8367165d06b633286990b9a03ac06e8de51be237dc6f18367014e2cc42de8dea81bf197434b8695072d))) (q (q (ReplayFast.packedGroup 6 0x1144227843700da42526fec16f1f7937ee33a86a69bef10dc1c0806d00ce37dc29f85410b2e14cc4be88331e1e37e60c987349bef10dc033806d1e8510de21c8437086a019c7a94df5804a0054300841086ff0dfc2394df38042446a6f8c74b06a137b62d685be9bd737ac76a81b71e0537ae0de81b11da537a630085ca9bcb18143514de380da019c2314de18fbe22c26eec06d00ce3d542ed8f42870337641c04dcf80d601a40338f1f1fee05bc81a43938726373c4ba85411265373e29b853b12710e4e41188150a66206a1c3c06d00d22e721c0c39100d6373c8348069202a0e041c380c5072a08a4822816f070a0e4a6e7cdcf00d201b4806806b1ff2176480c4dcf870214441c38173072a0e14036806b20c20e4e1b38806870f01b403480671ea23bfc2888f44870301a4036852912ea0e4c6ee83811226378440d83871b9d3786062806702ce08141148f1287030e046e7cdcf117937761c8806900da14a44bf8975122637846f1881b070e37726f1c0c500d2059c10282291fd93786034806d0a52244c4ba80c5072a08a440d820502e641121c9c06900da14a44bf806b00ce41a47908ff902e6206c1c983871bbf244c6eec3b9117913be33e861109dd376606885869baf031411483a30445374e06880c509cd373e034806706ce3bfa6e6c3df085e10726e5caf50a6a2c22392c7250f15012602480ed00f9372600e8025005600c43c2d0ab0a0d1dc624b848508e610043b887849b8f08ec86f4dc38976437a6ddc0c9018e18aa6dac3e925fd36c62a981a48c9b07ac08581528c93192434e864c997b06bc0cd914d1e1128760f881529373073443e49b18b422ddc85a49a5943a07724c6c4b707ea4bfa10ec06900ce08740cb495d80d2057c01380d4920b1f6c3d485be91ef19dc34648f189ee1a1c33848eb8d62438a38ec4610e3a119246bc50909f21042469c5af0b7d233e343852a91930ffc2f885be918b1a8434e8b90917719d434647758d4207743ba81da91531a1c29347ed8b5e1fb42fd4347868e04c41af440d8c1616cc2fd4405880a103401947cb8dca1f2a453c5af0b821f7e3ef87ae90f71d2c1aa487381120234302826f05c121962048460908732f442148638c2a23fa42cc4c90c6d1d460f1875090732214402c8550ab22142400c6010d45170e6d8839111ae200442c85c310ca21dc402883f0aae21ea402c8770712218c1c78805011620e445d812503363ed40a4873510e5170e19185c2910b15842ad894e8b8723141d08089011a0b7c16c86050492221446989b1137219ec19e85af071222a4916874f0e921ad42b985c3114b13c48e6488584920e24442886b0fb61ea43a5922d114e36d445248858ca219ec44288c9245a17bc2e088898d6a1d3a435c5e90d1d2166400839111ae022404688b310d619ec462890510b21f6c34785ef064623dc13282d890b32004435839111ae22cc42c88430e962222462c3a1011202341948dbe91130e3c1c4880f1112230619b812506a522ee013801710c30e3c1c4814290b320fc6e188f10492216408f835d11120cdc1aa86c70fca430c1c7880e90b30e84404c0890116077a400c39111ae36c44008809116520fe1d180890116373a404c67b011e009c00b808d071e0e244078889066e20240a18843024a0d4c3a4879111de1cd4475853d029213cc28d8fb91f76154c6ee480991120cdc407808901160e8c67b821911e2430c3ed874b1b920d4a400c39111ae36c440083a319ee086440488c50aae2302404c38f07120e8c67b83d5043220240658089011a00a441f828310b20aec7bd83671f3d21667fe836720b120fe1c78389074633dc1ea82191012032c0468029107e0a0c6e5483f907e2164363922d0aba226a42cc7e52186157440c483f850a0e8c67b82191b9a254a404c39b053a374c46788a710562694916910d218520061c4838f1b620224045880107aa20fc404829d10b20e6c6e98dbd050a376404a895c90b30a74467480987aa009c00b81430112023442c8885101204947b2809511752166013801702860224046808b10b2066c6eb898d1eca0aec430498d9042049444f48619b8e3f341b382851f9d21667c28fe3205a0d9c15d902b050a409a41fc83f077e2182400c38f071236c44c68801053a2162400c801004e005c0a1808d1b763f247dc81711fa936ee400808d1b763fa40b6903c9b7705a40bb9000931b009c1c780170712050c6d88089011636ec14e898d1bba377c7bc8f7f02d220aa4c6c38f0712009c00b81431b760a744c64ddf856e0ae40de9021051e40726eec08901163d7415b82b91f860a3c7df4dd99ef20d9c7c14dd7811202347d181b71fa137563ed874b2459374e044808b05720ad47c34dd18b5e17026ddc08d1b7637440d981b71f9137466dd8089011a3d940d88f94931b263442c4dcf843207726e6c08f011a23144c38dc51349372e7f883672095372608f81de9b8f3ee41cd8fb491af235c4834dc5853a11b47ff836720b536f6044808d01163e0481382b72051235e6de88d69b870e8c044808d01160b641ea81dc9b831b0c31b4dbf8c060b7a6dec3bf139936ee044808d01163e1480f81bd1f8124be1df892e931b066c4c64db58b5e17bc2e04db1804e059439a80270f2d36be044808b0426077267ec9190ab2244267bc0890116) (ReplayFast.packedGroup 6 0x166476b80451e0e06ac0e383f6808b019c03680691df605b42cc8ed7018a00548b1806700da01a477d816d020a07ac0a686f90de2456c2cc8ed7023e03440d78129034201140218f371e2e36d479f85531e8a0b5c1fbc1970e6a206a16bc0c505ae019c03683f701a20754351859d0e6a160a2ccc06700da01a477d81051be63c1c0f586ef0e7910be033806d0b3210ba39ec03f0e7916663b9806700da01a477d80b3023e388478781691c42019c03680691df63d0c0cb850f0a723d1441985990d2a388e33085049c43019c03680691df6166c7a2850f1e85382633585068ee7019c03680691df63d0c28785330a720e044d4474582de1d1403943d787ae1dca6ffc1c722c526e630885dc8aeb154c4b8447b8cf21a42059c0b3036510be8748f46816701a42178e09087e10f480b842b016626e421780071bfe3824219843f087a38842b28b77210e3f8483e8df508f615d42cf816f208d3886035906a9c1310bc036806b1c12417c22990629c1310bc03680691c1238568058453201d38264dc842f00da3824708d07908a641ea704c0b3085e37fc0038565085601b4704817302de3f6481f847b12f6167a704c2e9085e038c05981f325ad25ee6fa84368aeb129402e81f30a2e1fe407182e90dbe2404365800300e510be6ff806d00ce10bc7a1806b1e3e17647a9442f81661594704847b16ee10ac033842f1bea15d421d831d0d46167c355897a8aeb01b4034806707ee3bec7a386a30a1e1aac3568574885f01b4033842f0876111c79b447b8d3e11ec2d24e0980da019c7044dd38d621a8c1e885a4937301b403389b91ba638267738eeb08763bba6e9c9b91ba610fc21e8fe09ba701b470849b9816626e40d9869f0aca10ac06880c508f6169427349b9937206ca633c06d00ce38ac63349b9884610ac06880c50c8213a24bdc0b300d2019c286843b12fa25fc78a8f0108d638243ed838b07061d2c44e90fb117915d64bd85f312f910de21b907f08a6420221bc44908964252168c433087e10f484341b380da019c0d986eb05a2388c7a042d1887610f47a741b3836638a471141b380da019c8748f52816710dc6e98e15016615d421c843f087a38b484f842b086610f421f8e21000e421c6fa86a308f6033c062806b00d20f3c1479057208e41ac80b803b01c205bc0f280730da215dc10481b3066618fc2ed90a283670b444dc8fb3036640ca716cdd31c2a02cc2ba843d1c5a11ec21f806b00d2411c835901720fa1b36070816f03ca1b32717c24d06ae22242e24e2d9c4238ac21e843f0866001c21586a31bea421a715c43d1c5310fc21c909e8aeb02cc0368e131c2a02cc7148e21000e10ac036806b00d2166c715900b20be40fc070816f03ca4254225907f1bea1a8c2ba90790d9b0ba496b457580da0f3c1479055007601b4035905f019e031403986cd0aea38b4199863f0bae425a716c22d0566179c1294e2b8166114c70a8e290b3601b4821806900da403c0f2816f01c201ac70590629beb03440628df509d138a60368e289c4301b47108e230b3238a684984532131388e0368e129c4310e421f843d2142166484f40b380da019c05990e91e8e01b40338c67a1d23d4c036806721d210d47a7447b8326008400a835b03a6050a059ce151ba611ec2cd85990e3610dc21580d1018a01b4034806709d2388c633843b088e3bec7878f371c4205c46fa8ed70e36019c03690cf0b363c3c01080b31e0e07340d540b381b6019c03680691df607940358f1d0366082438a917b0165319e21585990e36319c06280d109d2019c7108ede98cf01ac0338f231c4601b4033842f18ce3d1a39fc5750e7d319e38d842b018a03442748df5219e019c633863f0bb63d62633c0671e6a019c2cd8f1501b601a47808171137211f4633442f80da019c7a3842f1e79389e79d84311ea5388e0338f5300d6019c78f806d0bb23d0a710c0c5002a31b48eb86030d45319e035806900ce10ec7808f231e2a3d2c786851105d20794043849f18cd1c6e068806d00d21c6a70fc38f0285387633d91e921f5386615c8f2488f7019c0368f451ea210ec7ab442381a2019c01292ff08f6108a70ace151c32381621c843f1c09386621b83811352019c2f68f53086e0e044d48dd30a8a14e4411897502760e1c45089ab0d0e11ac4618e178fb61d2c87d4e1588560344062806d00ce139c70b8e151c263d0270bc42b01a20314273806d00ce384c7a14e1580da019c3754e139c26113c22890949c27423c22990909ba7374c033806d1dce38467ed84531fb1374e6e9843d0e6a3f7c6ebc0d10b15374e39a80671dda10ac6e98dd707263baa6ebc06700d23b846eb8ee51c123baa707c5730fb138260b885111035375e2cd8eeb086a3ba26e9c0671dda01a477084371ba63b9477584350a223ba42cd89749ba7019c03481f7032d10de21580d1018a019c2c684371bae374c2738ee89ba716346eb8381086e382421580671ba63d32706c66b0cbe14b2705c2f525ad382629f8541106604dc703c55f10b9381621580d1018a10f47024dd7886e10ac0368e071bae114c6e9908e9baf10ac06880c500da139c84847bf9bae1efc1144e07887a10ac21f80d1018a10dc702c4e7213d380e3a583569bff10ac6e94643818a190a6fbcdf7204606dc7cb4df7837a06c47c444379bee)) (q (ReplayFast.packedGroup 6 0x9642e64b0f9cd22bbc2ae8b0e9cd315842af8d569ccf39942ae855f15d12b1e7338cc90ac22b1a733c55d0abe2b02732cd510ac22c22731ce631ab215845884e638aba157c5784e619b5615746b04a8f9cc22efc2b08a8e9cc315742af8a8895232f042b08a909c0b18047024e478c02391a5fbcbf711a5397e72191351cb538f671e91be9cbb155c5804e5b8c2a19f435347c1866e1f543e04b6b966a2dac0a489f49cb313743244e038fb604947014e57882e17b429c8e570d21196e32d87d89caf1f8435c85dc9cab0934729c5ad0cee48ca728c5b30c2a37aa725c6091c95222644483569c9f43043274e2d9c5a42b231dc32f0c752eae30a8baa9c6f19dc71b4e4d80a602aa725c3090c91392619b83509c8f1aa43224e45849a0d5a721c5b30c2a17ea720c4dd0c8938fe02991629c7b12ac2d04e31864e38c271dc4ab096e192a71cc4ab25fd38de2f2868e9c6b137470a4e33864e193a718c26505b538b619b92308d931b242944a6b833a0d4c19b8bf4840308040fe8a6a8907120c3484e2ba21a1a4a4bdc97b159138a610089e49aef14fc29c8d769c4f001c4a0490d800e243239dc02d005e1cec1584e21866e0d5270bc6ab0d4523e647c86909c2b1ab42d04e13864e0b8a022c5b30cee0112708c19d221a11aa702c3f5224918fe33b863f081937de2f48df318cf319c3f948f78bd223da3dec5f30d191bae33a86eb0f7937ce33e86110d4d120e70187da88d311a4241433186620f32396c0eb0e5937ae20b85dc9a6718446994de1819e00ca6d8c6c706a532f670b90ac98db09c42e84c67853611aa62ec24906ad31362ec84149123001c44849c184ca174a4dcc26505c525ee0ff8a2892c30c0c323495b80f6065a482c5e31bc11dfe0f6877e8583039416048ed896e4bfa0d8c5e5036121ce33e89b88ee30f843b8486f81d623b239ec06318b90b2607082c8886f126c6264107820e1cf2168c2d1086d1fe60f78db08aab13cc2aa47f78d5a44e237ec0e90df91bee0a286fa8deb039c37a47dd8bc622c23dfc0f318d91e5e04180871c7643bc71c80851c6632c471892a10bb639123b9c3a510e51d162ab855d12991ace300862d0d66255a39dc0d325fd1c6e04180850f611c2e34e85a08df312f4378c30301a90afe12682be8dd70a6c34746b38dd60204042886f049a256c15f86b30f591bae30189608d9322a40c246438a06198434a463f8f561a42311c0f30151188615a80de8a5f12dc181862489db18443058d3488d311a4874448388d23d3c3758f5288d338ac70944338a42446220ac67521661a9a1c9c3e70e7509ce11e84828237046c88d421d821a0db43cb41eb846a0a0a0dbc62101a6188a0d9c6350a5d06c633b85ad120a1a3a0cfc5ad0bca0116707868e800f01a40038045033e10f421f9016833f01a40338efd08763c02059c6c90d4d024e5be8733195d017606780c5071e0cca003c04518ce067c022843f086610f484380450166067c02e842b087a10fc0038273208e05ac6f98067023e01a40cb81d90ffe06f40d88f8c80bb06cc022819f016605ac2cd8b7700ba206c28b839280bb02cc08f81b3043a166c5bb81f70b1a01140cf843d02d610fc082805d072607cc252851703d606dc3fc89130e02189c34985790afa1f9436b83cd07720eec1d980e301250e4e022843f087a42820dbc51708d106ce0228e05033f0114059811f036614440cf873512ea14fc21584690725067e02281b3086a06dc059816d0a22047c39a811f018a01a40338021002a206c4b881970426214c0d58cbd1e12067c8b18eda836f02cc0d9816d008a144408f81b7082a13b42cd821316ee214c2ad897089db1cd44ba853f08d30e544be441580da01a440d85290aca166c23441b782da144408f842b00da01a40338197103614a438d81b704e637cc20a446990460e0429f8832882b047c0338deb03b21ffa0dbc81b023e1f720d9c045082a13b403380b3023e01a40db81971e2201ac78f804506ce1fdc0f2806708d20414215805d100e06cc8ba80e901b63d3476e82731c4d06ce03580671e3e0ba417b8f331eaa06cc31f8f53105e0e142f98832836f0114633842b01a20314059804509da139c0628067004200542cd8b771ea2145c40d821310a606ac78581b722c63b72276c0b3023e13b42844575823e1422276c045085602cc0b3806702d23c44633806708d2031423e8df51e9213b42cd859f16ee3d446e98517044207242ba8f0a89db37d406880c50f7e13b2139cdf501a2031400a84e709d231b43e741eb83e6145c0a64045808a02cc03686431c221bc40f580b3008a1be40b580e308560344062806d00d60174709847d0e8a114c831908b05d209cc36589c10e1642623a2c16b01c60344062806d00d6017482f908905d209cc36589c121261c2e0f98c628df301b40348e148de3011403684368ddf0c341e646438c8610ac036897b1c25190e036811f0856009400a843708221666282866b085f0a3c2e641d583aa1a8a0f5c04500da07ac821806d08a640fa0f5c1eb03650fde070874483d7079c21580d1018a139c02280b302ea038401c81eb05af1c2c38a41eb8b1a0114059817501c201b40108209035e07ac0d58df683d706bc321404580da019c059842f008a3d0a0d0c68706ed0116033806d00d23bec0b6811f0042) (q (ReplayFast.packedGroup 6 0x141c315812f01963782273c2ad048e1804356864f09b6191c18f8e69080e18ac06580cf1e950ab612386011cd20ab434f8fba855b180412382ad1fb23ad47dd8697063e42ac27385d30b96141c336865f025e1e52273c601048e0ab47ec8eb5063e101c7a5431f8c02103c75e42ad87461abc5c88bfa848f0ab44b6831f0b6e096413f8349048d0c7e1978601065a25b42738789063e1ab47e4840f080e166408f812f0a0208ec6e38e051816074c2d285650f8600cc034858b0d0e14b23e1c7c31056273441b8545128920ae4158969132e397c4dd482b9056185472d8c670fe217b43a588e5033a224a415c82b0a8a24f23e1c7c3139a241c1d989288f8724d405987c30766218a3e1c675111a266c88845998c021662273c28f0ba50c7e4b682ad063e0cbc1968407081e3ff486f84e70f863f647f3812f026e01f42348eb318ca3fc40194ffd881e101c06680d118ca3fc40688407081e03347a547c38c56139c3e14fe7881e0cbc19683831fcd3fc62db825904fe091a7f4c66b0a053f8e4b48559132d25b61478fe2926b25b42ac899e9043206429e85451269206640c855910413f9e8b5822903c13f8e19686010b9a19ac87e83969fbf0e8c10c81e0940b0ecc5024fdb8d0e05642964bfb87461abc5fd864f042a03cc4d24fd9901204dc5294cff8b6e09742e64c5398a633fa7e8d1bf00213f2609b821303b2046c282412d874e07840ee812d1f913f3e1b98670825345040944fcd880e37227e5cfcb192a156463f4fcb8aae157463e4fc9811600ca7cdcf9b20a20adc8264fc39b7619227d1c08f1f453f0634f8646964b0ee41d98b24855b0bec1564fbf840a41127ddcbfb1b76191a11bc237055d3ee608a82a09f470fa40194f9f890216d41f485d09bfb3e347e58dfd1dd53e5e0a680090dbd3e5619482e29f1b3c4477e81751fd53c460b4816b1e213e0697f80109eff1fbc86c85269ef312e486f4c53996e0eb46294c61847600cc27380cf18c110c62188f429c7738ec8df4bfb8c9e3de43234ba797f62e9a51ac3b317d528c65188a3498cb0d246324f7ba1461a948504f798962139a632c34b006531863158648981700443e74baba0ee0e6c81940b38cea02ca5d3cc65077e302a4cdc99b06722e9a1a2c34706be0d140194ba78c2a31824cdcbab174d159e4d5899b0ace25fa7abc68709fe0d2c3384f5589e615c48854f4ba15600cc097850497df0ecc1dc8bee9e8b132422a4a1f875a287a5fdc3b907662fea088c111022619c27a0cdd508d53cfe04f81dc98cf319c6fd4f3784261f326c2cd850a7234da79accc30a723372792c4c103ee16a24f6c9ed16a615144f849ed8a7214f44f64f23919a065a790c5591a193c76150852c98133024515814919b1348668485591a413c5e5d8855917593c3e2d788c89e1335a4783c5591b413c0e33a86791b09314633a867b18a12f4e5ea855917892f0e5e1855917a5299e5ec8559178d2936533855914993bfe1f384248bf716bc2fd49378ab224da777c4dd08c537c62b88eee97c709346f848bb8c1a2f8c45d4eef89e643d2776c3f9036137ae3058dea97cb2e041268be49dd3475c2d44edd8192162a767c5571d9d14c697185308fbf1f7c2e04edb8bde319c7514ed585d603ac897426787f2142212bc25704ce00ca6afc5591abd024e17380928f8319ec3e04ed38292405a2bfc68d216e37422bcc7830afe15e20ccc19903b51cae02b872a9d9f15745ad45fd8b5e17f2766ce930fa9229e19b824d114d3b2e3a5870285bb01b416e4ec987d61042482c33712093b1e1f9809c9d7319e475c4e998c1a3a72375ce990dd53b163868ec380aa077a31cc30d0c711cbe30886388a9f08bc2a7872f16f93b0630085d28e1b076c38681de834305640d04ebf8c1a18da75ec26b0ba52fa65f4868e9c1f19dc2d98e0f11ed3aee8778526830b06148654eb98b66182c72b4eb7800e205275ac0071d6724c42ae89389b6b12d46da4eb1825e141a757c5b30c1617f25c5c67b0cf22e2a756c13f0a112116281869d1089344614783da977f34445df44158c1a1052688c55d0aae2ef2518c5430a6a14fc5184a53818608a467b4a35946a14f42a28d10946b28d429c8a528a6343bc15085309d57076c0ef80ef04513aa62ae8557183d3a9e17d82aa9b1b15646c64ea594be15645224ea38c1a37ea702ce0525fd3a8610a83da9d2713c432c8e929cbf11b472f4e9f8c021faa6e0c7e1099217cc6e04e9d97c611aa62ec11f18b93a6e30885e90c6d3a662f6846b0fb242c42a68e5a9d2f047c8884e958ae21a9a749d1090a0d3a4612491ea9d1f04dc3eb4e8d96da3a262ac8b5c9d0f30cc2ac8c2087eb0fd42e54e83882e21ca740c24d0bde37c633a8df09cff0fa42404e2b9c560d5a6f8c46b1b1742e43ed86571be11f7e32987de9aa7354c2ae85571a91354e6c585591aa539f609b85089cbb18243234da99b52157c72e4da99aa615845854d158a6a14fc68a4d8f8aba155c6a34d579b1e15642ab8d569b1f363c2ae8d4c979f365c2ab8da8977f2efc2ac8bce99bf337c2ab8e7b8aba353a73ccc3f1cef155c61a4cdf9ab215646c84cc99cee33242ac8cde9cef155c2ae8cc69ceb35442ac8d889ce742ac2814e7187f22fda737d0b70d1939b602c84108dd717b43758e429cd7047c87d4e698b6e) (ReplayFast.packedGroup 6 0x1ca24cdc97916c6266c4d1c5ed16a126862f48b6089a3125c268499b92f22d8c2f28ce916bd260e02d827492fb047c39a497996ca0e14595839107722d1a4bac40916bd25c64b8838d16c525c62f285ed0bd22d7c5a88b6104d2180420485d288cb1374232496d8cee185435347cb8c6e1f2c2df491f99420efc61f491b8c1a2fdc2fd84850c6d236624d81f51da9230e35c87f4915b132474d48a1865a1abc32786470ba612c43158dbb060a0a5c1c7804f08ba01f243dcae70ab22bf243cc4ff0a59215e30683db06123a72419d0d91d75207e02d8fa28f47071c0d580210f450f7607583dc9017017c93f47fd893214446e647fb811a0c0406a478d893e0f9420e473183e61cc2381c78903c119ce0b78ff28b07038c03b456b8cf2444a2b4c6d100e9159e2b585690b0603442c4856700da01ac849887b20d1160e461856b8ad215ac4be83818ace0e022b5c19f0ad60e0438145699142067a0a3c14704830e043418566828f067c0a382410a6a160c48d441982861cd2120c19f1c0e215c12081470cc2272c20c897d0d0e0ee446a4419833e14dc87e8832828f215c0a384190ad2034428585890702067c1208661018a157c42e90fd106608a47df456990ae051c1208419070225f434388d50772272a20cc857028e09040cf8565083215a434286830f1a0ee44bf456996ee25f220cc147033e142c3fd8857028e09041ca8685033e15ac46c850b018a01a41148879040a05247f54241833e249c1c08683122615ac4954147833e155c0a3819f0832202c2b487fd0ce6215c330806900ce090445f4569903e15a441a480b828e1ff4345885702ce0e5a3fec6870acd10660a388ad0aca067c03680690ad614a444e4147828e0e0c20c45df8aba243a20cc19f0abe051c330841921fa20ea13cc2790bbd10660cf86730abe051c42b866100d2019c87e90d1107a065c19b8e9684830cdc87e90d1222a44420a3c19f10ae0344062806d00d608a40a382410ffa25b434389130b1210623fec1470482215c0628229033e02cc068850b0b1201b403584190c2a247a20cc205206e21ec8204241828e215c40883b31015051e3458857028e0e5c343897e828f215c0628229033e19cc068806d00d601a4033850b1256162445687fd106a08140038fed206e410478988f9028e176420c816b01c60904715496d90ae25ae34583969187067c29a88c2909f157c2ae884e928f034406786030c4924e609b81969237001c499806d00ce1184003893307f210240d88978918715744a348a18aba25aa43dc5db1899081e0708207241601d22b3c19f0ace15ac2b4897090f320d42b5881a90af0e442c1882386fa1a223fdc9cb0ad625f23c6c8bd0ad6236239ec19f0e0715744b2458381a2161c5bb419f972226a40cf89750b06269c2f489ab0c22319c2b28b768b07160c461819f12ea1a1c1c3458380da01ac03380071272118438182970b0609240038939172226a433b838911420cdc20489a10bca47aa381c32d0b0725b448d419f972226a438188c30e7a067c45083370b0601144d1419f833e1c0c46181490716208a39ecb91135217b449c85e51342142c033802508121c72381cb91135201ac034800712721cf438185e5134224f4336865f06ed1c0e39e8b9113520e0c41190af0fb61d2c1be837b114214f40038939018a08a40cf806b00d2019c3818e2b06a6092419a829706ee0c9c32f8879127a09344d0473d972226a41c1882306fa246c1bd88a10a7a0314114819f0cf20344067806b00ce269c2f487031c56092414b8309135618a447c861102de3d62381c16b02d23c5232cc3390ae5146e3a583391d2615ca120c03b099a1e320cfcb91135201b40348241201614f441185390cf20e0c1c588c311420cdc28d811f033e160e27989828a37208c036838b11420e0c4618337172224e403389a906a61b1c3f28461081238dc4d0424184820e3c1c1899a833f2e44003893913521f5c0cf89a086c7176480b424184822e444d4850b00d2019c411853d06c63fac6fe851b0712246c0fe813f10ad146e0348067172226a4411853d1dfa142c12083631fd603847c680070cf21fec45090af2222120c3ec865900761e4403b851b0d9e1cf21b1c06900ce3bf441180070ff60344062822904460f241c4837d07aa2284461900706c60bd407187031f7a00e403b86cf0b06405439ec4a50e791c0e0d781f7023e07440bf8f7d0e061c1443d424197f601a4036806b1fea2e444d486790a1603441c1838b1186228419b836904821f94348850d0b063fe25fdc06900d62e444d488230a7a3fda269c4d300ed2e461c283911337246c461896d877226aa4a2d16305c524f62048de89253181470485d0920f0c0c472c243056121be176886e912718144e042c78c0a33fa14fc06122e9013614f804c846f0b1c11b433186620672431c5cb1cd2101241bc0fd244d20ae30085cc8f87049488847958ac23092265c2ff099516de72786448863180412383a704d2173433687b285a30b4479d84311ea516660ad852d1ef214aa280d0a1212610fc7a8411d8cc2198c08e42478c0239a412383a904ca0c9c71885d30b9a0b8c04686650b6a015404f87cf18c200847a544e78b6a101c2e542ad874608644d24247863e091c3008e69055a1ab4323864f09b6139c2e5866b0b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb4485487d87660ee445948778c02228241bc47b0ab221da417c8df0b8624bc45a45bd9ec216f47b4482d9b7a15447cd48258376162a3f5c37d0b851f1606680cb0c551ec634f86a11c651db630187ea8eaf234c5fb87af0ca636c22f8c5f10cf21d4673788d28e731ce464a855f15651ce62ad855715691c7e583855f1b211c66302840f18d91c4e17080f122c51b8e1d2826105b5048e19d812306a50d462f285e917bd08ce20f852c845b08b411983508dbb19ec8f48e488caf195c1a84673843216922bbc5811361152601682828a8f247c6d5439f873e191218dc0eb063513be19c829d073913362d9860b0bd22fa2265c5af0d1e1f6c3ec8bf707f2146a247c24d0fbd0fde00d8738879f29142b089e0873f12f426543938c02191203dc29700f60e5a1aac5eb1bd50b5e02f806100ca3bea167cb63248508de27b8fda841f156457141e389ee1cd428180590ed9070627b87c4834f1cd4087c0590a0504162f184ee81b70234181883681b307643df81da8177036403b40b186060ac204cc4ad084d025e1ff85be8123168407e85a480830104832908b0bb64272020c04120ba175483340418bb2175c846403f81b625e404c8091038200fc0fb87570d620e8c35185a5016202ec02085a9095e0f242c683db079e190420486070566025c08286dc816307dc35883a31a2100fe06d8979007e026404881f70eae059c35885a900b207041e4858d01620acc47581a701760b3c1ae8547041e050c0138021021e42d44d482e503c60c44105c20b0aee1d0a0d3c0db0082025c36e85770416078c43e89a8816302c404880990d6207dc2d285a912f2069c4bc81f701320244058875708121f340bac60707ad04160f383548163024404c81c112f20f242c6820f016204140fb8979007e0264048875702ce01640e086b106ba050c016898306fa0a1420485c915322b440ba8a7b0d4608dc5568ad51b8a2b6a082c1f712f200fc04c80910d6216a42d284af03820b5c082842b0e3d083e107817b02de401a107c20f1df10b5e21581a783ee1d5c25783ce820b0b5c21586b1079216340d38547016302c405dc10502f619ca058c0db01621c1436e80bb06ab15dc10541a783ee1d5c0b3805901b60f241cf887d028626a401681e304161c6435f82af16d6069a16bc54902de083e0b88f32834f1b8c01b817b07ee4002082cf1902e23bd2048c175002207dc06d8979038200fc04c83c90b1a083c38a871323be05d40d382d70726024424786b10b52169425787110d9e21f4082811f073e23ac266838f13aa273c4e8833906aa1d244f291f9053a1ec43a886e39e563c9c21d8f2c899b123c47586b1073e00fc0488059071e050c01682ae820f00b40a14105820a03fc4cd41058082025c15980b10102152408381051e0a3cc4797827302160f942668f1a891f069c0fb848e8a93401c77c843d2009151e02c835d0b922d82247c6b10b4a1a842d484af0d322d641ed42078ab22a02048c1f70122081a1c9c6b103ee43242d442d78382069c0fb8091071e2764103c3a31349069e0ba83c90b1a070406d820f0e2a1b3c04c81f70d6216a44bc80810856102422b89ab071e16341e4820f0e2a1b8c21581a703ee1f3438886b10b52081c41f8393105e20b453a90b505ca0b5c2f28548872720fc2c6842b034e07dc35885a90bc6209c41290b505ca0b5c2f4854885af3bf47a18f4903ca127c36f420793c6279c2f7839113d1069e7808f530a8e3d1a0bac6b103ee11f42d44107808201ca04cc1f7007e02440868059031202641504105808202c470c8096813344c404c8379028502661d181dc807f25e40fb838f013200fc0bb8bfb1bf900fe06d8979038202447ef80990b1a0f24082803f071e083c38a86e1020e069c5fd8ef0807f16341e480db013200fc0e0817505ae083a04cc1f70d6216a44bc838f01223f7c0e08099072600dc1e4848f17f6069c7de8fb502f6078c103448f83ca05bc10343938e6a2fec7758c4d1dc205c4773845713b102660488fdf034e1cd4215839301b625e40e083c90b1a2e440f1820b0e26477c6308ee7006e026423e848f1fad31860e089790e6a0e3c0488fdf18c22fec6264c6192f21cd45c881e30382163401b843d071e2fec1fb8fbc989b3bac77081710a2227725fdc7350a0a13ec0af4b9188560e4c7718fc5087a3f1a5b5c2b705ce0c425b1d249062126a64d48f0b02de3f920d3c1a70a092d86208802f1c3d2d7e5af843d08763c325afcf0b087e40ca1e7c3cf16b3190407f84e88a8f14442a34b2b88ae0e4a3b6c10d0ed926ae01b8074935305ec0b88ef0934704640b243c5819a162a18dc2ed078906f611782b5018105a67b38f6106363d92094cb6b012a30a452781491a8504160828128806300c401789a2825307940b481bd007e04a410649a3869a0faa4d0ca9f0ab22a6a4bcc1f70d620e3c4bc499b865a13a24bcc0a70b5125d635585a892e312cc1f7809c86d3018403183688bc317942f047df92e219443ef49719b161a3a23dc97916c626844bc8b63134625c458f897916c625d44d4899b16b22cac5af86010ba6092423d87db0e9626aa595c9790bca2d8a4f7c30503d526ae9168b3a92eb25e45b185e512e926a64cd8b5912f22d8c29a8b5d0a7a27bc29c8b511342269e03d86ad09ba11942d084630972) (ReplayFast.packedGroup 6 0xbc31286d1022a3d740f6808302320bbc7b180630ec21e0c0138021092a03543bd8f730e863dbc59884791ebe3d9c1e583170c5a18a23bdc49b094a3dac4978dc28ec3008401380d701ca03542588f6e8c4b3ddc17785499ec60dd62eb8f74822f045c08a84a9094e128c7b98f6b1eda43c44b842ef86de1522167c2b11ec9046617781191eee0bb4167415386ea054a08cc2ef05ca040c0168625096212ec25e84b71ede3dac7b98f6d05060d8421a81191eb6145c39883758ef61e3208cc02d05de0b941418ddb02320dd448387608c4b0b940108027005a03541588f6505ce3d9c197c32f0c490bbe7b182ef1eca0b9401682b082ab0bdc7bb84b102a9023e24e84a709463dbc7b58f6d011e12fa161c16f03ca040c001891503560b0a3b0c2f11ec90be624e82f9235d131e7008f690b2e03946ed90ef1ed6019424c87610ffa373431686331eb6142c7bb898d0a5e3d9404281e70796131c388820d02ce057c0b1834b02323f3a4d5c4d51ee9133e07284c11eda121424b84ce935312ec17f887d1221266e17f922681c303840bd80749323021415a912c930f0f9c6e449798e6a1082378c04f0de23d7a4bbc44f1ee125ce00e807c8de305c47b840e581ca03a43784963a28a491a39fcb7b1da116f622885bc81c7039c07186f19ebe013c768425385da094a2dec49b1015143e1468ed0859f0a247b342a99da20f2c17580e1050a3d8416782b3056a0aa47b242538c620c5a0cac50f1ee1062e25d809c809f0a347b88f631eea013c07ac5d91ed5013e0278f6f08b60652027c04f12ba3dd409680f500ce062c7b584bb0de23d9406a895d1ec63dd417f8f6701d618d4149823105de3da47b085bd008e0ad444d873f04a506564ae80f5032a01f400e8dc2809f06547b8804f1eea03d403e80a708b23dbc0c58f6a92bb3dd47b185d71eed1bc625d80f500ce0234378472d8c661cb24accddb092e126424d8f6d1ed63dcc290897092a7059c0b782a11eb515f62858f5f1ee2065c2cb85251ee6126c0f4857c929314947b9492f8856035c7b78b3101f23d7c7688f71124705ec923491f850a3d8248cc78b0f0e45ec7cb491180ce03dc06a41ab835e06aa263c1e705d61b7a123c08505e246ba05fc18d017d055617482ef1ece131c7b240bf82b212546ed837306da02fc7b78499110902fe0ac8155017e03e412340bf82b201a40b38361092a3dc46ed818f1da20dbc1b9836d1ec6221405a80bf092a10f424f84a71eda3ddc04780d506063d94118827b2286491a485c36f1ec523ee1f588fa91ff01ac6ed924300e63d8401a8235007a00cc1f58f6891df0dbc7ad48e78bb23dd246fc49d1eed236e2888f709143039403b418b825a03d4033818b07ca3db445a84b71141062e0c588b58baa3dda0c5c0f5086a126445a841d0bb2142c288850d1ec63d6c7b98305031612f44ae48b5825a03d403388a1235a1e2c21a8499097a3dcc2c884d511670a547b344d581d618d426a48a181aa0c142ec8f62913f17547ba4435886a3dc244dc2b5062522167638f6a90fb04b47ba486d892e43bc7b6484b9eb62dec96b43dd8bb63d8c1428f67087218cc24c80eb1ec200ec03b86d50c360f742ae84d484173b4421e8f7081bf037c1e581e7041520de2ad8d468dc72c5c2ad8d988cb7180c19386e2892338dc32d8490905f312467983ad195920264048c07105b0efc62f4809877220161d98bf48a47148c5938b37077e2d3a291cb25166a0eb45a245218a42148c11f478f8c5e287c516462f8c5e28422f0cba718a512462d685e082f305cc0bc817b1f6d12360709204890b12147ee848d1edd121624884851ed90fc61f885028e4b039439284d08ed329842ac8a468ec312642cb843509a9134624284d08e1b0bcc4bb462f940a281a2b5c3b914690de66498c31075a3372198cc1d0ac22a7214dcd2d0aba343a0cdcc0d0ac22a62096c12d0112022c41c81370335091e3c781968337066c0ec401f803e21b20cdc213066104b614d8247002d007e42589231232244446f829d011e0224046808b012a3e947c2846d033623fa00bc01f011200ac00b8029110a20dc0968804848f0a6c1bc82470f9a0cc2123c379069e0a6c417868b0056009c00b862f023e050c12388210e1a1564477856b12e51c36473856b1291091e27b8503048e1042317c0890116076441c437986f220ba2fac9910ab2258a1bcc3790c5e20ba14dc29b105e17d4317c5e9132117d614d882f06f315642f4896285370a6c198c33112a6155c4a743318ab215744c3429b83ee20bc06187eb044220b4184833103a633f41e6876905362022198c08b01861fac110801706f218bc41685f50ec21c3408f830903ee20dc450855912220cc44734837913e156444d4761811202343b045f5802e00a42fa482d81861fac110862f06f2005c014882d04ea0ea443e482d8fd618bc1bc808d01120b640478837114215644ac889b049a20b2450c91911de0ecc4cf48198cde1412317c62f065a180435680cd019618ac323480990321cd44048559215e2522404d0af12e518be30080c304421ab41bc882f0d16033412384dd0b6d0de606183790442170e1d3813f10110de61bc85c28beb0c9c13a40bb8d3e294a01bc0370bea02ec31786d4905f20bc7f1487d811202346df482f8fd60e14417887d11b6)) (q (ReplayFast.packedGroup 6 0x6ca05cc04f1ebe0794174806301c63dd404380b91eda0fbc2598f71089a05c426a87271231062e0278f5f0b2e3dc2072cf77096e3db425e8f73086a0f94043822b00ca039424a8277046a08f47b08f6505ce0ad40fa8991035246bc04986350e6646b4151841d0bf2145428983990c3905567b3863501c612ec2598f771eda055411a823d1ec22aac7b2415589663db425c8f7309763ddc071808f03ea143c228805f010e0bb424a872d1016122401a83e70475022e1448f71089e12e4035805f1bb63d9c105809d0a4a14847ad8b7b053e1b2c3679169041a062c7ae808b02aa0352106c0e506020c147b28f7703e2021417c420b87ce3da401e83ef1eda3dc422787250c6a3dd20f9c1f303ce0d847b380e3011e0f2c105836f06e20dac7ad88ff05860912105cf6501163d741cd8383101d07ce0b788ee82ab07cc0478f6702a2059c0d18b7a82a30a147b086d30d7e023c0a88f5b06de1ba40aa81e71ebd054636582851ec21b4c35f91690192376c0f8815506c20dc41b581510a161444442415581ae031c0aa828308e225647b28b310c423d7a0f9c91f0076035c03b41eb85d2038c04786cf242a491c25f81670ef22dea0d2cf5b03e2212a0aac05f08e207ac7b28f61010a0bc401d9128820701ac3fd8f650da61afc36586db00be04b406a930f060a3d9c7bb80e30c62128c3d28253077a1c3206dcf75025a115c7b48ed100da023c7b1815521de3db42a48f7702063d9c3cc86cb22ba06947af80db1eca09441b0836702ba3d6a0d2c0e300be023c0f381a510963dcc2928792834b07a4631414f8bae3d8a08cc59307960832081c0ff133502d67af8ed102de040c05a80bd00d604567058f62820721f408182ff08f1040e7af8ed11ece1b347b18ed1029e0c143668f62811f00bc0478f6b0206125424b41038206116c7b14103834a3dcc0f983011eca021408c82fd1ece038c08a8f5b00c207c48d7917b01a6040c1058f5f11961bb4287420b822a3d6c0478f6b11b6013c76881f305fa3d9c07181151eb607c41808f65010a046415441f3834a3dcc08a8f5b0232040c01681f304160b3c141836103e247fa105c08f1ed6045446d8f5a83e7008401380d701ca03542578f6e834b023c7b58021004e06940478f6b020604547ad820b0e6245ec22d8f6303e6145c030811923fe091c7b28301059d082e22d8f63022a3d6c0f9808f1ed60d841448f6701c60a34142820b1da23d8401d831684170a3410542cf805a0214167445b811e0cbe4738f6a8553040c5bd8900834b035c07280e31ede3d9c4cd889f1eed053e0b782a8829b0a347b1408f822a3d6c081802f029e027486f850b098e3dbc22d8ed116f6023c05e80b5029a45140d2408f898e3dbc0a7808f022a3d6c013832f1ece03fc98783671ec50cbe017814f21be131c7b7845b1da204547ad80e303e20cba263c1151eb607c4017814f013a04542638ed116f6039486f842b0a163d6c08189630299131e017814f013a3dc486f842b0a1604547ad8103009e11643788f5f1ed207942cb814d0e02186c87784ce865f00bc0a790df0856027428581151eb60464081832f029a240486d80010ad10cbe08a8b7a862f04642388f65010a202a0a7c1151eb604640818495097212cc2568f731eda3dbc0f9808701ca053c4808195862e3d6a0a7c1151eb612e40ca8f72811f04547ad81190206023c24a84b9096612b47b98f6d1ede07cc04380e5032a47fa047c02f12f20454215814f21b61b442638ed1065e3d8c0478f6716f60a7e0719246834b115c5bd8f7524763da2047c027053e0bf4987808f03490cbe2638ed1029e436c36886ff226e10ac08c84bf065e3d9c05a829e898f053c380861b0856013c22d84591ebe3dbc7b48f710b2e133c2638f67053e26a446f432f885604641978076897f160c197c00504f5053e08a8f5b005e0cbc0f28f5f009e3b4404e81151eb6040c2858b7b029d0cbe08a8f5b0206052c18bc6f10e7d0a7e14f82ff05fa257214fc1151eb604640818021004e035425f891101ae03ec7b78ed11ebe05bc0f2814b053e436c00086d112ee01d2177c2891ec506961978f7683170a0c04e83610a16193208bc36704f5045608c8103005e04547ae8083034a0bbc08b8f7705fe0c0c1828f671eca3d8c071839b00c60c5c7b5818b1ee623b47b686258ff212848aa4317834a045c7bb8305050f239c7b14117834a045c7b382fd0a91045e3128f6b06ea3d8c1438ed100be04547ae81a506023d9407182ef01a6031c0418119020600bc08b809d21be06a48d7877f02ae10ac35f86cf035e3dc4923831702f60f241108f5e8c4b0dd47b182871da2017c08a8f5d034a0c047b280e305de031c04181190206129c0d4877f0d7e06bc18b83c907961d9c7af431781c6094c7ba4287822a3d740d283751ec60c047b2839b009e3d7c1e580e3037a0a1c7b042ef822a07b47ae41a5822a3d74081802d0c4a0bbc8b381a5097a12dc18b8f72892f127c97f8f6c834b00bc24b81a521b23db20d2c1151eba07b41779167020600b41588f65073615440d24497822a3d7401782ef22ce040c0168f7325fe0c5e7b687f907360b3a0c5c52503150bbe3128761022a3d740f682ef1ec6018c0418119005e008401386d10f06125406a877b1ee60c5c24c84971ed63db42928970862f) (ReplayFast.packedGroup 6 0xd4064803d1ed200ec7b183671c1612fc08b805b00e200340b48a1d1ed6142c394403b806a0134768807300763d8411a8003018e0a0a039c035000a3d6c0f8804d1da2017c00180d700ea1b7c365808f2252254c7af8077166100f60268ed1007a000c06b804d1da2023c05f80731662049a03ac0050006035c0268ed100ea022e0d28f6280eb00d404284711ec900d60058f63006a01d47b4808f010a3d9411e80871eda000c062881f1ec200241b080051eb607c406b804d1da22dec0454077809a3b4400180d712ee01da045c14b228a490a03ac035001200041b080051eb607c400180d7009a3b440458f6701fe03ec7b78f5f088a05bc1228074811700d40418f5d010a3d940048361000a3d6c001804d1da2023c0458b311ebe0f2c0d589208117000c06b808b0da61afc7ba8635031e0c4a045c04d017e3b4201ac361000a3d6c0f8800301ae0134768805f0dbe46bc365871122f6016c01a80bf1ed1016e0028f5b03e2000c0268ed1011e3dbc59880ff1ebe3d9c26183cb1eba06ac2464035800a3d6c0f8804d1da2000c06b80c50186023c6ed836b06e200d47b0803b12ee202a01ac23511f5002e0028f5b03e2000c06b804d1da2382c0ca800580060134768800b01f63d7c002817b1ee1001600582ef006a1e6c001800b01f63d7c07f8f6f000a142c06b804d1da2239c7b585251ee23dcc0f48437051e0b047b083bb07721dda01ac6cb0006002c07d8f5f01fe3dbc06b804d1da23dc4227892280173dc40268ed10016114c7ba400b800a00d47b585251ee63dc40268ed11ece002c7b181eb0e2a1e2c02d8f6f093616444d5405b800a00d47b585251ee63dc47b3804d1da2000c06b80fd1ebe05ec0f48118806b0a1c005c08f0346059c7b3800301ae013476882851ee23d840a89242800b023c0b2890b065e023c0b280030192376c1b9836d1d8d000e01a8f6b0016000c25c81f51ee5000e005800303e23d6a001c0b901163dbc02d80351ed601b407a80031ec60ba40268ed1011e05940af836102ce038c365915d04a209ec7b28005011a25c439480d51eda3da4181814d1eed038e05c808b1ede00d47b5804d1da203d407180bf248e3da421583e7084102e600580351ed607c40fa80b88017022c7b7805b006a3dac03680f500063d8c174804d1da2038c047814f1eca02340728f69007a111405f880b0d961b4c043800b22ba1e6c35f8f6d12e209ec259836101aa0c0c1b38f771eb621bc150815d077215f2072c14f1eca023402d80351ed601b407a80031ec60ba40268ed101c6017c1f38103235e021c7b684b301aa0c0c0724103806a3dac0818979020600d47b584250a1603d40018f6305d2038c0268ed100be016c01a8f6b09663db404392890c4e12e47b9808b1ede12ec7bb86a5086e3dc20a7c08b1ede016c01a8f6b01ea000c7b182e9009a3b44071805f010a08c465791af0e66165436780bf1ed20f9c08187ef1b863db47bb85f70c660c6c15383b30c3d040e0268ed101ea000c7b1842b03d502fe01e84451141022e02d80351ed601b407a80031ec60ba40268ed101c6017c25680e51eea04b406a83031eca021405f91af0d9e022a05fc035017e3daa072cf751eee000c0a740bf895a07c40fa81e71eb63dcc7af85250b36162202dc0f500063d8c17480e3009a3b440d280351ed601b40268ed101ea000c7b1808f00b60a840af83610a4a3dcc24d84a909423dbc7bb8f6d1eea45f41818f6504a24574365808b8f3243247b4405b817a00d47b5804d1da203d40018f6301c6023c0b380bf02ca14947b88f731eea114c0f58715031a04647af4035850e000e07a8309009a3b4400183051eee03947b7803507ba3daa01ac03500060c147bb80f501ca3dbc1808f6505ca038c0268ed11eea11440818f610fde016a01ac003060a3ddc07a80e51ede18cc24e83011eca021417280cb00d6038c0268ed10856040c7b08235113e3dac7ba8035009f022c7b94035809a3b4402f808f03ea16f436f80350f0e013a081c08500be00ec15a822f00ee1b2c369920d0d7e0a8c5be818b06220ec430786de81cb000c1808f65060a3ddc07a80e3009a3b447ba8631050a3d8438b818b0bee1d047b686cf08fa1e647b4405b846a03d40268ed100060c147bb82e501a6032c035808f1eda040c3cc8f6900b600cc1f385d51ed5000e00180e51ed5000e0018f6f00d612b443e80d481cb000c7b7806b1eea04b406a84b11169000e03580f5061201347688f75025a114406a81551ed617547bb80e5097a12dc1418f731eda0d840fa88ef0a2e054c3c680031c021b540b4418f856609ca0c5c2e7113503d607a8f6682d310e445040f581ea3dd20a6c4c1088a121439283e11142182c36586d908e9049e4a98f5e81eb0bbc09685d70bb23ddc7b582ff05b902e64a48f5a809f00cc1f383ef1ed23db422184d0809b22cc0268f7706ea0532026cf75025a019c05c8f6f01f203d425680d501c60c240278f5f011e0c141818f631eca0f2c1498f6102d206f4026836106ce049c7ad40f581723dbc7b580f91eea04b403385d90baa3d8c7bb8305244d02e60a68f750c6a013c7af808f01723d6c2ec8f6b01ea1d1c30d8f71089a1bf47b98525031e057a07ac04f0dea3d7a05ccf7501ea062c7b880b9009e3d7c0f28f7501c6113443682e900c6))) (q (q (ReplayFast.packedGroup 6 0x24941c3890d09ba0ada1c3c5df033d0ade03382b686eb085479f437380b23b0a1b5c6790cf622f21b3c55d18d10cbe20488450d290ca665882da863702040438f8a846319e41184317810a02040438fa48627180c3fb4311a092410c2ed90388607137422f43018cee133217fc55d0ac221ea17ec5450a72296217cccb519f60ecc6dc42f189c6192a129c25315da157c6aa42a3811a1be2128c2a304a22af2177c8f70f563aba176cd070ac22b620c7c50b146234ac29b8a3c831b063c0c642578cde13e427d825700990b9e5188a5b1a3215046bc42dd896a11fa154c2492459025e2f385ad012d091e2ac8b04846f13ec0a141898d3e1a8419381890c8d0706341816483130ea434f86a104ca06244e0410d829e0434123414f821a0e841d4814f158d056627b8503046e0b740e0414f82b20b9c0a7855f075a043415485450766310c1c18a70855325f415481590cee444a0a7c2a912fa0564173810d0752053c2f68e111621053e154897d02b2067436387e505ce04341d4814f0aae1c7a173c3a905ce062e2af818a85cf0b9c08683a905da156c6748ad685db0b9c0868ce91a390b9e08683a91cca0aa40ac833912fa179433b910e85bb0f9c7bc42cf89ee1cd411b89c502710b062b58c78855304341d483a5151d062e2ab855d15c905661d48739021b043416083ad02b1062616387e90f42062a0acc10d05820ea41dc82e6821b0b0408683a905520ecc153410d87520e94086815902b6062439a410d8d0e1df45ce90c902190b0e0b88ee0821b1ec408642b98d3e12b488b41a18736400a086c10d05820ea41d2838507660682143c9d10ab627f20d0c1a1050e2a4a0d0c735023e06740d08b070437156457841a18d8e1f942ad8da31b4219dc435410d870a04320c4c1a7028504361d488430d3e04342d4868707520e943be81e321922e72086c3a90742043406281a104410436167821b07420b0c1d487630aca1a1c1d2869b0d3e1a8427b81a70e6a1df40f1852d003a0fe415c8413030a04340c482dd1bee0b9e64f855b15790b760d88ca8831332dc65a818919550b3e1d483a107060882161c3a907421a7c1c1809085733d5c478814305723192160c3a107520aee15d8ac50ab22b0215dc55b0ac2331a086c65f070e13dc67487b7021a14ac7bc8e0c85730f9c11b42b780da118c48641a182b21a1c035806d0a5a19bc0d042a997e2156c54a42a7987a156c55442a384a21bda14fc0830aa612842bc428984aa098c019425184a22b3c1df8a96850f156c5ec4091812208842d242778cee1242123c24707522c3a129c55d0ac22c32128c3b3075a2aa2123c69f0359091630a80b2828f051c1c341e583ca33b458581fd14d908f6404882e8477198c334866f11c908d627985710a3108c633d8675186108be33c86751ae904e60958139006506262f1818884570e8c75042278d6219ca0f9c60303e5069e27b81a6843b19e472b420d8d362692105c67f1be107fe0b68f1083e70e847ca41f18812190a0f5c0ef1bfd07a602b910281b7197c336866501b5079e812903302f63c320f2c1e503fe081456541e59c5228aa0ecc13b0e6906f630190be811f052404741b387521db20d5c1390816141a0d4c9a30eaa14120d2c4030a05066608f8198834710b40d141838e6a13dc0c18502834716b42f385dc832b19dc0d883f91c6e1f6c28d87d8831f184430a8db2831b36e43058db6831702c416c41898b5a37cc461887280e718440394185873e193a0c1c5a1030a169207dc0fb045105fe296810d1e3905a644487dc82cb13dc39a850300b2104401783ed07d20f9c29681890542087400888f082bf0cf43ea415d849a05563d4874b0cae1702030c06100be060a0a9c24d02a33754882414f8a7e44120a6c11b03b1052e19086af0015049e5198559145d04660bb89be822f1ac43558396822b031c11040a981de02a2081c60d0bf904061d683bf198503f6061822681eb16042d184ad0a5103ce3db826f009d03961d2826f0689038e092817f1d9643ea06dc3f30849035e5f78c02817f180c1318e12817b218c73487b7080a3af205cc6af0c060ca432740b5874a0d12051c3a903b5023e349817f0d8a1f8a045cafd0ac2351203bc4f70a4d01d626085a2803b00bc00e8142800b00147d58f9d056a3e9a039c5e30b5a1f2a038c3370f85016e30585eb0c6d013e30285d0809b0e9c3d9403d8cc2447201dc0f3014500d624d81f50dbd0036317878f07720efc509400b87460f6a002c00520de0ae4829400585760adc827400380163d8c1448f6705d6001400180d7009a3b440068035166200f40454035801a013402d8003020200d47b68f5f00763dac02780db0fdd00d60028f5b009a128c2508034809f247c0028f5b009a3b440b7805b1ece000c06b92430da61afc02786211ec9013e027847080b7003405e80051eb6000c06b804d1da203fc07d8f6f1ebe00f40b78114809f00341b0804f1ec602f40028f5b0006035c0268ed116f6451a027c003009a3b4401e8f6f166203fc7af8cb103e500f601d8f6b009a3b4424d804e807700147ad8003009a126425384a51ede2cc401acf77016a3dca006c0051eb6000c06b804d1da207c40068f6701f63d7c0b7803b0229003600180d7009a3b4402f80051eb607c403a91af242a45ec36f87110d96) (ReplayFast.packedGroup 6 0x19ec638842318e9002e35882190015108e09f81930a12092421142c185822ffc160810182023152160c2c1075a15ac60d44358ac2340220ec069083906562d68194885b14f46354405880a2b72211c3f917f910860688504883b2b542ac8ad084db09b42b0855f1a0909b656b855d15a1096e1d2850700e613ec27c826d04b600ca209caad0ac231a2192c319064a0352202c5611a150fce686856115bd0fbe55f83e18ac232e21eec0c90441077e28284fb2236077a1ebcbb713f214f45d743cb9a5e28dc29e8d12877b34342ac8d248777348c2ac8d0a870f0fe474987c086d714f4680406d80da341a1b3cc130aba30321b1c36718dd0d562ba819c868b2ecc2ae8bac864313e428142578b8604fc12b850481b33f2487e8137042614242d4805502360362003c0070f090a8e00382a2859f001c16741e9800e07a212bc00704ad0a2600382888273001c09c4185800e0612188c0070c75039600380e4816b001c05a40f3800e03ca0a5c00702950b9e00387b685a7001c73940bd800e02f212fc0071e950906003834483e3001c632419f800e1ed20c7c00708f105d6003832082db001c86a4147800e097a06ac00701a9038e00390b48067001c01940d1800e42aa047c21312e901c623687ec80db156468f40698ac2156c681405d831e0b9a020c1c5044100963568e40804737043de400780ba0e4400340218b660d52003c02107ba001a010c00700ba008c191832d0812108c0ba40158d6243e2003c05d0042001c10c86b10746008c21180d116b216a2003c0211c4e01741d18023004a108c00a819f07120f541be83d7000e3adc44888b70a8619ec19b9111023e0b4c0f0402180ba0e2400a8021004a050c39a804080cf17bc2474041804a0ef41f7805d06fa0dac01183d5002a008401283110286019c02088bc80cf01a4033804110a62274038812502d9010629e804080d714f4047404180ba01a403383d51bf9008e0118025871e0172011c05d06fa008c46a83bb00da019c071806b052e0924230840913660c4420281f11385008e071831100da019c230806b052e0924011840913060d8c01289471ca601044aa898908da26b2071c31101c60174211806b00ce008400a829704920df40038e27112222dc7168241028e2ddc39a877d028637d41d190ce87031abc3f4436380ba108c47583ba86bf047c278850481c7378c07141f1920a22aa071ceb503e2389c39a805d071e0c44120805d000e3adc448893301c60df445b40e38cf2001c02e86b100e2052442680e300150c461c4805c83e33ad402e86b10b5208640f842418482151429c881a8483205429e893283e30174010801510c101ce039835e832704fc40c804c804b034401292fe81c701740fb821901c621320b6c179058605b2082c5c90d45033e71187c6818b182c31c40738cde141a02ec00700e6017435486950d0603144a1840507010316039805d0d521a543428007020a090420283e080bb01cc0f8810500ba26dc1c283b9118d017603983850796064c03980cf01a218a41b1805d018a01b4035806906220e1c11481bb07e6104c7fd85db2035104e2888ddf12fd0fce036806b00d2019c7a38173165d0d8e08285e3138e0ee4468419380e6033c068862900da01ac0348067070a0f2c0c98363165e05ec78085d91ded0f2e02e8105106a0ee4403419382e205bc1e5407383e2064c4d9806700da001c4a08463098211841fc83f300e6272a1f9c9c3080a1cf20b6c06900ce05e4779816d1dc907c6036806710ca07c21b1c06d00d601a47fb836320150906120910687c30ee445b4193832607c6003810511c20ecc4a141938cee0f840f883f30bd21a3c3f086c300da019c23184c103263a6c4db41f187c2001c0f883dd12763fa46f441f187c201740f88eb70812209a0f8c05d020a031403681f1080a067c1148543040a104c6e741f1800e07c2209d03f0bb2411a202c06d00ce3bba1f9c00700da019c49f8865135d0fb629e81fd011d0f8671b87db0f5216b42f2800707c216fc1fc83dd126d0f86776800712620f76036806708c10f2e03580671bba3c7a02ec38300b909d61d482da80bb001c02e81f1926e24c202ec27503e201740c9839507160924036806708c20fe41e5867b07da2ff42f486dd11450f2e45589c3120a26ca13ac01507160174011819304ea0a3c18983ba832701b4033886480bb01ac03383dd03260a5c02e839f8c0a10244e0419383260f741e581f107160e540348067032e047c1cf83e107df21742b0896487c319ec34787db0e9643ec41d8561112d0e7e1cf885b0ac2257a1cfc5e30bd226ca0c9c1f103261f5c28483f9072a0e7c08283ad07c10fb60d889ae87c306c447943dd879601b4033846309ba213c0cf43cb87963cdc1dd43cb81a20314036806900ce04dc0cb821309d6118a1ddc06d00d2159c6ec852883e30eec1e5806700d207c21e5c19f0aae22fa1dec8170ac21ffa1ddc83d0ac222e21cfc9650ab2264a1c3c06d00d6310215bc60b0c6d04164958387020a0adc31680d1019e01b403586290c22425c83685d92145041615b839f122604144238561121d0e7e5bb85651bee06ec4934105856e24340348067073e0414493853d102207c61098938820b1aac2d084c103e224740828571122d0e7e2858dd6873316b42f185be856f)) (q (ReplayFast.packedGroup 6 0xa0c00d87be829702f42cb84e1064e180c037868b025a12fc0ba814b04c6097a23fc40b00ae142212fc0d1034a0e5a11ec23d04bd11ee06881a5028600cc2018006834b0694282432984aa0344282812f051208f620182d2834b069409c417580f611c416d40bf8752028405f415386520a5a0a5c01b04aa25120a2c12d02e902f62cb8025017a1804096893d081205143358eb105cd02f6012859700de1a2c05e8f37086e108a05ec0bd0bca398205ec0250b2e02f426e8f370d5a43e412b856a817b02f411e411b82363b1205ec153004a04b41d1814b0bbe17e408f813f0bca01bc23f80bd17b5054e0a984bd0bca0ee4416415382a617941df852882a701bc25d83890aba11ec5c48bed02a6308a25ec06f0bca159a25dc06f0c3508f603785e5047900962cb85510d5a137428887e90c0200942db84bb0c3a36ec25e832d0442168a30ec4dd0e0d144628885e50dc5144630e85510b2e1f342888df9134d18761c485970aa21ab426e806f065a192430485a10aca12f46fd87f10e96162c39a811f0bca29ac54845518b2e12b42a8461b8bca30fa2a8c5e51ccd05d6357822302e902f67e58d53033a1d3c3a486bb23f202f41df829d09de3aa473c85ff0aa230ca2fcc5090f12077a2fbcbf30aba2fb22f1cb650aba2dd22efc3a31cfa04dc10887028bab334c1d68c88842b0a4c230414b819208540a545cd8af217322e7c3bf18ad173654d855d154117061d286030cb60984193847105c60a5c1c580488b2f165c2dec5ed0bd20eea2cbc5c10b2e18042738145025a16f22cbc5ed0b2d17062f6841c8b7b39a412f42ed8c060c9c0c489c104ca0bb417141e983d20b6a077c0ef05bd166660685591821064e1df8cde828f04fc7e681930a0a13ec0a3459780de1652208c735003a10422cac68b0535164e2c98aed0ab22c0a2c9c5610ab6352a2c8cccf0ac22b32078c78901e2002a2c4cc270ac22a9a2c1ca890ab22a322bec5610ab6307a2bcc55f0af10f3e2a2853f079d15e62b08c208ad701bc4b545699846156461a4567980e20146244553877235822a4c561106d14de2ac8bd08a5313cc6504527954615846114521880e097a28ac05300ae0782259c40f080e08d60f888f109ee0a0417340bd88f615742ac8b6c80df01bc2568235017a0dec2f485ed176912b6204812d096508d62f480bd095a145411a853d0a1735042ac8d72846b02f4285806f081214547818f090d221f642908d81046a366a290c7db0fb242c43dd85b31c86396c28d854d193514560378ce90a1702f42f683ba895b01bc09684ad09ab1024259c503048a13e427d848486430c8438e44ad817a0e0c2f68a3a89231ac485e448584d6096401942459fd2173a0a8c1511f9502f60378601017a091423cc4dd004a1ab424285b6848b02f4356806f0c020914719806f0c0202f40a282450d1610c42719163064e06244dc40e582620392122c06f017a1ab430084790c8a0914242c4bd0b41091635686010b6d051600c840f048a051223cc06f017a1a2c218860106f6139c1be84db1f020e061d587ce848b139c09685cb0cd6199432f8484817b0914037812d0c0202f401784090efa0e02176c7a105d90e0676082930e390bb63cf80f11f850a063438598848b01bc34584310bda09b20f4ce3f05bd05d60ba83da828b04b42e985cd081e0b9a059c32d070101be2f2849106fa17941c1806f08f212b40a284dd0d5a16842b287cd03d207dc33b80b30766323429e8a1a83d333cc5148cd719de14f4122417da366302a0a2c37d0bca135428585ed076631c2037c3830bca0df41768479095a1ab4096868709ee1cd43be811f025e145426e85a10f9a100c2b2858103ee067c2598f8103d20c441408649052e18240378377028a14642488dfb07661fcc0be8a1a8a33332c2ac8ce08a2b1a1c0b242ed8706179423c84ad06fa14442f682ec816702cc72588f882fb1b9c0be45138d5a0362288c12d0f9a0f7418884dd0f9a192408a862a8a1f278c523809513e5142e2f68cbe88f30df42f284791b5633ac1d98ca088f3179473084790bca142a23fc54308fd142e1d984f38aba320223cc5e506fa11e226ac5ed1a61134627b877d0e6a432436444cf9a2a34a2266c05503c1131e5e384c38aba2f7225fc6a11f8104c60a08130897304e4282410f821e141225ac5451a350c4e1938312895b179425644b38cde07c4258c40b0f7112b634585e921d615646ca4411834e10443be42358ae219e485887911bf6175411a4131826200ca254cb150ab63652253caff0ab22ba2252caf50ab635ba250cac9093b156c670449993c6156c53044979ade156469e44919b3212362ac8d6089131574875448583d2141a23fc55d148d11e62ae8cca80eb159403a44759a12158456d446d866e3a4222dc8a50ae5115e7358734885b0924026429b80d20a6a209c42d14290a6e14d841308ae0efc5564457853610e2209c29b03350d9e35685a48537104c14d8367077e0d8a209c2c1082610de196800a8847095c1cb44138826349479084138846104c22b819a8847108c160843708b611b41df8d0f0ab2349a236cc1b18322e1c7408b290646002c1b3445b9a620efc60a443798e231d45ca8c791d022ce4191800b06c5108e21b82570846115e1df843995c2156c693443784ae066a211c41317d6) (q (ReplayFast.packedGroup 6 0x1f8c36287d90f220524035851d0302080c1ef805e836b30b42478b2c80b71a2c1cb825700b5052e5e58f0f177503ce4c3842481b72e8c0108ba8815718041c04061837e1bba02dc96b00c2016c05580db0ac2300206dc677004a1a343f286d70fc21ae43ca8561181a282460e855f03fa00842d98c21079a162410e86ad0612180472e40ab80b62a745528a990b66087430a8aa880b703cc030805b0cee0094346814b01560f841348677004a06d4300882b1cd2036c2b08c57055e2d1c662829d082e41ca0dac0250d1a1f8435c85610b22008466240ab8fca1b5c3f086c3004a158405581b516a2031468540ab84d20094300831f015639a415781e5075a285a0f2c3ad03fa2cec1e68309000906d62b087e10d720eb4642802118f5052e0da8abf075a2ab2079c1e501e6052c66041e581e62b6a0dac0f30cee06d456185b304c106d602d806101e609a433b80250d1a06d4300831f1056174c06d80ab07f21f8435b83ad155e2ac420b845509263eba0dac0250d1a08143f040f38cee009434687d90f2203cc66c8c09082e147c28e86551cae1a9467c40f381e6052e2b083ad190503ce56583b91635018603080f30af216541128a9d15462a5c25e81b1082e0fc481f40f38b2a0184563806101e6089433b80250d1a1f6c3d4814b036a080482341b5895a157c08f855b1ada0fb452f414b8cee0094733868d0fb61ea4787814182962b92079c225004a0794823406180c20a0c2ca406180b605042ca806101e6127433b80250d1a1f6c3d48f0f14461a343ed87a911a60fe478785af0eb2315c0af84f10a0e047c19e8b47198a0a740da806a80c3165407985610aa6009433b868d0fb61f8c36287e50dae03cc2b087bb0f5237441fd855b075a285c3d681fd079a01841db83b504aa148a079c67701e62afc5648ac30b5e098672b8615159d03ce33b8595004a1a343ed87a901e6278c78789da81e7009434687d90f221f6c3d48261012e03ca130c5b30b1a2b8c20b8149043a147c28e86150c2e0edc2a5857b0f36158a12ac30b056a17fc2fe84a306fd081612a86c30d72182c010863914fd050633b80250d1a1f6c3d481411982144467741418cee009434681410fb61ea41028677004a1a343ec87910d160eb40fe829b194e323c0d88417029201ac1fc851d023e13c428342059472142c53941418fb61ea456d8b13012e2baa02dc68b00b617041cb40f395920eb455b405b8d160e5c02d80e584ca0392039c3a5068e03cc0a0807281cb1dcc30284e7058e174c20780e480b71a2c1cb85950cee009434687e10d72098402d8c47188a0084616405b8b2a19dc012868d0fc21b0c35c87db0f5208144698f0f00b6309a102cc4b185e16b47418c4e84030814100897b19d5098613083a5068e05842ca8677004a1a343ed87a9094a405c25485af11a60fe428184f109f21f54212836505a20a3483544a9804a165433b868d09a6105c0d8909507e30fe41f88424894b00940d186770d1a1f8435c84a5004212a20d1c4e119dd016e30581a300b5144604b8ccc8a17025c52444d38fb61ea404b8d3e85e31ab4178437587420dd20a3c5c3028d0c6e041831a81cf1a6c34c840a80bf017c26940df81ce037a079c77301e50086340802089c30eb465343fb87f616c42df44d98ab2367225fc55914c5081656489e3040a2c2225ecaa1040a274a25dc4c921510e1e34987db0e961ea42d7838711a512b613388d2894f0fe41a84489951211ee2ad8bbc854f151415344718a8a14e452b440b85c60b8418c82b0873b313c67c83ad19650d466a988d3029d06960d28aea865333342b08aca854f14e451242838a4e0a9c194856105063002194ca9d154a2a6c1ff85f0850715841d98bec84a30a0c12885610b9d0a0e567856119a5005e0618229002d06d60da839c84c705ac80b421b8ab6086a12fcab90ac2320a098c1310e6906a60d28b010ab22baa0d2c55b0ac235220bac02507f21734733867b17ee36a2051c1370145053e6c78e74817f084c0ba40258bd202fc0d480250d1612240d240bf8b2e053c74780be84831a7434f82da8353053c12090ff0b2e053c0378241042604dc0bac1a912b5053e012814f0aae15746a5414f829e05d401281a482eb00940a78175004a053c34580bf04ae097c39a811f06a243ac19b855906a61d24858828304c60ee46d04283844e15946d08e5b1b35097e012825f14961564532425f80de1a2c05f8257072e009403780bf029e058c141853d04bd0a0e28586b10292389485e860706462312131c5e519e1097e2f28d7c84ab2a9c56683ad157509062cb84ad017e17bc11bc549094d06962f28da682eb01bc2f28c46829f12b42cb414b8aae2b9a0a2c537178102fe0128592817b047c65e40b181a2069203dc503046e1422012c597025a02f403d83a5004a04fc12d840b08060984120407b8b2e02f4096868b00de180c193807b01721ec4324817504c6095411e8dbb016101ee2cb80bd0626180c27084d900f61abc8d980bf002242f205fc38f0742051203dc0bd064e180c2cb806f0d1604b403d83a9017e0ca40ba407b8b2e02f4193860300de1a2c09682ed029601ec131825501a2097c34d814f08f6141487b86890221097e05e868b00de165c3018327029601ec12a84e1016302c40f4407b82ea01ec238830505b2) (ReplayFast.packedGroup 6 0x13c4707419180422b3200fc4090fae224c281812b048a13e400f8484826304c40c0c38b002504c60218025020219ec34787db0e96042433584f909f620ac12484851c922232084c74b0a0a042408f856121f62a12084c505023e43ec5d041018212010c009813b0a1219ec1fc8025020104260218108824f16bc22d85be82471f340c884648213009433d8073023e14241fc810197ee1282039c67b0d1e1f6c3a590fb150a156c5d240439992004c0218017802e016e34f80d88087004c1c580250026332409b80bf008a010c02d85390b29016e33d81370d1a1f6c3d4850907f2234c28c404584260ea40f080a111ae43f200bcdaf042643f409b81e103b61424466840f032e034416385848027005c0098045141e14f42a28c2f182e1df467483f903623112022c013008a12fc524404580b6005c2a2801300e601141dc8d34808b1df41fc8ce9008901ce0098cc10efa33a4098405b802e14f40098cd90772360a009c05b002628242ac8a0a80b7016c00b8545002604040398ce90335040602d801700260094039877d07f219dc5fb852680e714f4198405b804a005c009853d0a8a095c039805b19d21cd45c38c1b023e38445f54073802e095c012801300e61cd408f877d07f203945c78c491c222fd2072cbf70eae19d45c940738a7a016e60e85591855004e02d820100e6016c009867b002e0094345814701ca1a3c3ed87e10e961b0c08081090e6a047c21890fb13fe27ac4fd84bb13f104260938539148215645284101828e1f5c08f90fb050503960a3867b13ee0cdc0728a2104be0a9a072c2550fad01ce02d820100b6005c12b80250ed2003c141405b8cf6005c012854500b601cc1d6868f0fb61d2c072873519d2047c87d841d19d2095c5ca40e5802e004c29e854500b601cc012867b0d1e1f9436b87db0e961a2c0728b53020210d4569410184ae2ebc21890fb1a2e05dc37740e5802e004c29e805b00e6009433d868f0fca1b5c3ed874b0fae102408f850321f619ac6f480e5020207940fe85610dde3502080cb670ab629fa072c25704d101ce02d80170a8a14f4012807319d20402039c67b19761f5c08f8cd50d1e1f6c3a590fb1746095c2ad8ac280b719ec012868f0fb61ea402d82570386005c02d82570a7a07e202dc67b004a01cc34787db0e961ea402d877d0e6a0fe408f88d321f60ee45f0405b802e14f4130404397462d244538cd68027004c072804300b6158452380430cf60094128833d0ab6286202dc04300b619ec01289e304a20cf44ea4043802e15140098109075a048c02183b918f1048e33d802502121a3c3ed87a9024615841dc81810efa0fe44698d608303048c0848017075a14f42ad8c8a824719ec01281090d1e1f6c3d48017075a14f402d81c31561042600b85450026016c039804307dd01ce012867b00b6005c29e80730d1e1f6c3d4856102121df41fc88d31995042600b853d0cf6009466b8251067a3162039cac304362b22021c26f081201ca009c05b002e04240c0400f8cf61a3c3ed874b21f61b7402187d90ea60cdc1b487bb0b5e1eb45fb824b001e1f5409185610ab60f8c2b6801309ea184c29c840083030a1c33d80250d1e1f6c3d48337221e047c39a850907f2234c24c87d7030215840fdca410a7228ba0c0c9dd0a722762084c0170a8a14f402d867b004a1a2c34787db0e9604240c08ce9083906061cf83d711822b4a084c67b004a1a3c3ed874b0f5204243be873507f2047c46990fb1521042633d868f0fb61d2c0c08bf707f2142408f90fb03f5003e021868f0fb61eec2d787ad17ee092c3ea810907c6003c4df428393fa15644fd4279942e156450c4261804a0984134cbbb0ab22f22130c67b066e094424b425f8e6a095608f910e84a31a3c3ed85af17ee22943ea421b9ce21df2107c13d025e0b9a102c74b066e3b3200bc01700b6057a101cea91d0d06fe30688bb1d46236431b40458362138200bc017008a0ee41ce4045802e0ca40228017028e3ab4098ceed19dd0116012867b002e1a343ed874b008a115c5e140178262009433d80170d1a1f843618203037e164c1dc821b040906fe1018250826306fc072896a802f06fc4b5804504d220ac33286011cd2005c39a835b0f9d005e2da834f002e04c2102c0c516e5080e0df814712d506fe4b58045004a42b43ed87a9037e070e3be83f911a608da0dfd101008906e68e688d283473bb4756404580b601140afc57d13410456305840d090e18da02fcb9b0aba2e5a022c04500b71a2c211404580b60114204832105260912022c05b0cee00940d1804500d6128434687db0f52234c1fc8dd1008e1eec3d687e10d72017c0df842b0fc61b142848163023e04540af855b144d045676989d680d72b0c2b08cc4808b009402d81a303f201140b182030ac2291c0b1814903fa01ac7f581c3037204541ee8f7d0f463f92101ced313c5080610085610ab6290a100c9df0ab2276a0fdca8b0ab62f220fcc1e50ac2156c69c41e5841e2bca0c0cbcb15ea230452a415f829201ac0c081f903f6202a022c6770089017e2d9861708361772022c68d0fb61ea46e888d3008e0fe43dd87ad0b6610ac281850909e2047c0af804506820cfc02f8a190ab627520dfc5b30c3209e20d1c1a30b5a19dc012868d0fb606c41fc850309e2057c12f405f8d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f41998b9d06de0a5a0a0c40700220502051c21321fe04dc87e84fb0a12103c0a681312236028a0fecd411ad2358c7288d0a826704cc266419180461a2c3008479086104d66488c751eaa326a072c545054e14e419e40ab832216a2028cf35066232ec0728cc0809f0144145402382460c2c05580250cee1a3c3f087e50d861b5c02780ab0046095c05e81fd004a04d433b868f0fc21b0c35c87db0f76094c2b082b91b0a10e40108afa857304541a3425388ea158429c8af683fb33a40ac402386161a2c05580250d261f8436182b9004610241af8da904a62b1c73181fd082a183418686370b1e224c5ae435f857202ac01286930fb61eec3f086c31b52045412942b9861602ac01286930fca1b5c3f086c30046013e20485030cd6013c2e8869d008a164c15c82ba86b7350c0108d0e8047095c05e81590cee02ac0114347963210147288af8868335dc26740ab85da095c185882b02461994055433f9a923d5469f415982b20c7a198c53906610cf652c89f109762902198ccdb115a3312194c3290a7a14e451f4329896a2972071c83f01c60052192c40f080e0502181c3030a6a14fc68d4303860634b2190c6b10b51008e0118592863f1cd40d384f7003a0a040a1430b86fa02f2181c5391af507ee1e886a2832707ec2a2836a817b064c05e820285ff2e242ae8b8c832702f40c98fca85cf3b3c74640bd817a003c173869904321ac41d1824501fe002a17ecb570a8a27d2179c4d91ac9083e027820f12510bc642b8bb885cf069424840f781ee0b8a12fcbb909922f1a0d2cf9f002102f6007887704ae02f41228025034a007c0af81350cf60cdc12f41a5803e057c2b085590cf60cdc12f81a4826b04d429c841c834b2b5429c8af2817b164c12282570cee008c39a815f017a007a011c41d0046069475c8134804715842ac80230c162c02170c3cf04d90b4617e8d170a7a28ea15cc6ef1e4a42a2145c21b0516031c15840c596ca334c0628d64856b0fac14342a5805200ac2dc429d8c021fda146c0a90c4616a2143c2390f01091e1fe810081f3117c23084ab01f109162048244840b08142b0824684df1a2c05f83ca84af0dec12b42699b760bc212bc389071a095a131c325052d09866af8d9684af003c2f042518572109a111c223077e0ee462b422397da0ecc60040f981f213aa06bc37901ae0efc5f78c5884371c4c16d4207957a322404a8b44840b2bbc2ad8d4c840314f42a18d3a83fb36a41298b0f1176398a0f2cf7903870a9429540ff8b52169407f8641095e13a20dacfe104c63d4a0cdc531005e12020bac19b02ea114c223844d1e71066e0ba819b089211047a7419b9e7a113c8424181a02629e477e4175833605d422184451ea505d67a6844b213d00fe01f904680bb060402e414b82ea052a0c0ca31030105be8238f5302de405a0cdd0872106114479d4197818e088a0bac4ed02e9064625785a4830306042a0853314b50606537853b1af105d630a8d36829734cc69a414185ce07c447841359a72156c57141318f12475c76e85a282470bfc0a0855f0ab63512072c5b30c2a396c28685dc81b7140c71a8433060502fe2a2853914a901160228561040d011653e855b16b5005e00b856101b5005e63e855b155d004e2b186d908e5003e009800f184a156461b4013808a003c009812302be43fc00b404580260e2c022800f0ad10116012800f008a1cd43be811f07f20392022c123001e004c0128045017e1f6c3d488d307f2142409b815e808b01140af4123801e080a05fc68f0cf206d45c5400f829604c405f800f002606a409a81228297003c5e18337004a19ec887811f026202fc00981a902471cd400b40bf8302003c0a580bf17861384012848f075a2cfa05fc00f19de003c66681910246003c666814b0026076405f81748323003c0a58b4d004a123c5e1414b801e06a40098131029643fc00b80128297052c00980450263003c6a941238aba33b2039c08d01120b82007c00f002607640078123004a003c0988735023e01ca091c67b004a1a3c3ed874b0e6a047c87d812282eb15842ac8ac4829743fc0094131802643fc0074109883a14e40fc40bf842604d41d381e1017e076a080c7ad0bf617fc179854e817f1614791400f80260e2c007401f8202160a007c00f003e004c05f8017021215842ad83ad18f904261dc83ad15e2036e2ac8ab2817f007c035c3ad1f95003e00f80250026036c098806b017e08dc0128013003e036c098806b017e19ec34787db0f521f640b3800f024e0cf408441018ac211ea05fc67b0d1e1f843618137017e0114284859507f214e45fb8d7d16d218e43068d7e80d700940b381010cf601aa098c131003e0ee44174045826e02fc02241318cf6007c012868f0fb61d2c2d7813102470ee453341099506156c5cc40db8026036c0848175046e19ec012868f0fb61ea40b38bf7001e0fe428481231e2e14e40a54175846e19ec012868f0fb61ea43a8838707f214240918f171e1e1222098d0fb06be1f02084c0db0cf6009434787db02ea399c54785af04090406080800f151d04066e585611aa214d469e40db8cf6004c289806b804a1a3c3ed87a9094e39f200fc181003d010e3068858803f00940098043020204c400f867b0d1e1f6c3f083ef0d72036c03583370a7206442b08109199e) (ReplayFast.packedGroup 6 0x3c102403780ae050a006c6ad0b42137400680dd06b20f440c4820e801b18040be81ef01ba1ab434a809b05aa136c11081bb09ba166c32e8dd3085e191c94e868513de0a4c2e58b2b0d1616ec316858d072a02440b181d303921e7400680d7058206fc0b58417006e0e6c818417d8c021ab40be8e46830b061470a42218d5a197c34a40dd8c021ab43f380dc834b19f43408d8681bb037400982130409037630080dd07aa095c193882b0cca069426e859f041f10c41d541a58c021ab41c9817d9c2a1f140c240dd81ba180435683d1034a2002085c60102f9037614e8601086209a411040a381463ebc21e8ede814710ec2298ed6806f0c6c10782ab014600dc7a840a385ae028c06e85170bb23fda06ed0792016422481882eb01ba042c31240a3843e028c83c9089057240c2051cb5f087e3c7c7a48f3305ea028a15cc2eb0147037405140378a0200da155cfad0bb23e82107d03320fa426c7d9906b202e425485080dd093e083c37942a785563a9c4b0429f97860a660128bf68517101c2424281804a11ac3ed87d90f7642c45e18e5b1c8615344fe403980720386070920b0591096e1fb84208227050c0898502806b00d4387413f827e096a0c0cfd10d45058633f860d1d29032612b8bc2813310ac0648eff084a02640178161030109d63018274820f006c08342719ace37cc6b541e589ee1a0c3be8505080e07940bf4253843a1b7210fcd1b043e303c1df8c6a843f087c1298d1a84ab09940094253876631aa11ec06f17c5087e1be8cba843b0924009421b804a3a62107c50d0a2e405a106c1d3075507fe3be832883fb19dc34741f384e2097401941ef9c7211f41fa411b8a0a046c284417380be003a0b8c17102e63c52084c1091be507a6126876482f337f40bc81e903fe05dc77941e982f20b0c772416b9faa3cac0b59000837f14ec06b40c9884e10940648972826b04d4212419186961d320c1c06f1aad054e281840702710536335871901a103be07781e882970a2416c41418aee035209ec66f06920d2c0878505047a050a09ac01d130d04a609e83730a0d0456087823c80a72d5c1268bb88077014c01d4109a3a60e62078c2430435039602d8dae811b023404482de819713f4019405f84ae009402f40c18d5e06f2057c7710bf5026e32e86a280bf017c04d8bc71852322433d84cb1ac9026e2ae809b00be130c6528c430cf6132c6d6405f8182017c2a1838f0aba27ec0ca8a1680bf0f2406582b300be039405780c10aba03c2057c675099602ba078c195190503961e480cb056611ac3f086c30182017c3ec90b10aba225444c81bf1785017e02f80e5178a065464240e58aba030604d80e50182065463f40c180be026c07280f10182065465140f19b1a3552072c09b171a0efc5cd40c188d61f8436187db0f7619d448d40af88d61f6485887e10d861f6c3dd86751d3215fc3d68103049606fc05780c08197026c5df848f05cd026e061809b01730c8c005409b81860864358805f0b76181c85e86670a0603c4106405f81861abc1c7805f037a02e404d831c80bf042402f80cb0cf6131c072848f09962d12065c0cb1725017e0848115077e11ac3ec87db0f5219d402f8be3066e049c59f41158cea0bfc5f185f709962cca084c437018504062d6821c81cb123c5bf40cb891e2cd2061c2570185031633d846d0009030e0128043004a030c0028249018a1f6c3d48dd1178503162358bc6818715840128043152619d40028249004a11ac85c87db0b5e1ea43a58bc3154a171471083f90ae900160028013046d02f608683aa809f013c205400584ae0012054c33b0201001600f800500de010e00b8043035219dc5fb404387f20ce433b82550a110016007812306fa00140098043046e17bc2c9405184ae007a021c257002619dc00f868f0fb61f643d4823702be06a419b8126800b009419680050c060e840f98313071e01240a9400580a20cb402180450782001201ec03d065d028e0f7829e80a30e3c02882570026398c733804517c62a3a028c32d01460144863864880a3028c02186af03061f4c0b1821f065a39643f583c909b60354172805102123dea028c3291f66415c028901681470cb472c86af04ae004c1ed86a10c96136c05184110b15028e35785a480a341f409487048087188c05483208027004c1858cc919be008e1d98fca8027091405e80230322028c1858025002618141d48073041e0fe406186770d1e1f6c3f087d90f761adc35c86c30f220314021832900a204541ad40519b0634d47a28d648087009418586770d1e1f8435c87d921621e4406286c30196064c02881350086039209ac47101cb0ecc20940cb804a19dc01183a90c0a032c45d830905b60a6417740cb8d1e1f643c887e10d86052a062c67705a207f47838135018a15646918e511ae503161d98cf48187101c20784f70d0e3dfc14081408027008c0c880a3061616340d78025018619dc34787db0fc21f643dd86b90d8642c406580e5018a19dc34787d90f221f8436186b90fb61eec0a584150c1a18dc24d81150b6618fc2ee83e50a9a004a062c2f3022a03120a5cd21067e184442c40e59e1207f42ac8d231ae639446cd40cb8cee039416889ed00a2052c31c40c3817a008c0c880a306161a1c3be8735034e101c73f812f028200a406180cb1b8e)) (q (ReplayFast.packedGroup 6 0xd32016c04f0efa100c0168481002100b60248073005a1df434384f705690226149831c805b0e0c03980490d0e13dc01680778052022415280e70ce100b6027802d0efa100c27b84b10e6a04bc019827f09ee013c3be80771152107c046c45904c501de024868706ee013c29280770632063c14a846280ef13dc027802d00920e14039873522021df420184b1025e00cc3438db50022090c08f88f10b5615941fc814b04ea090404f81b7060e05040c1810900ee06c46c7402d8e6a13dc087802c80b31f6c3d48350809f1cd403980490d0e13dc3be8059009e3b22016c2570059013e00883e91065006e00d804e80e70e7c0d3804900f623c42da810d0c0a0994039823480f713dc2818e7f002101de5df8fcb033a1d3c3a486b5216216fc6d58e5b1b4900b601681428037006c07840498efa1a1c27b81a706920d2c024803307ce0db4296404986860d2c0d38049021a0e0c67b84188093069c1a58349068619a434380490efa0b3c09e832502c9012602480cd09ee161c03b40498cd20434024877d07f21a8c6f28603011a159409683850bea01ec084408d89a21c2a03dcdf71269012627b80490b3a01de1b688ce80931a74086807703e202341ec804880ef1a741a48669021a00ac167807b07a601dc0cb823b01dd01de27b85050d3a19a403d83d30d0e043427b81d105be239406980bd0b0e01da05ec4f7138901ee1a4802b059e1a740868225017a074403d40bd869200ac16782250d3a043475581eb00f708a407d80c7017901267ec80fc805f012407b807c805b056c34380cb004e0064016807b0d0e009c26a84ff005e3e040c840cb8196095c18f407582de05c403a40cb805a009c0178138817b08ec16f407b883e21e4065852c80eb3c040bd8fee80d305fc00e8f7909ee070a01fc4691dfe05d201bc00f0d62016c0128069006e004c03a8389007e09ac14983d100f60c74082403f80ea1ac4135828d007e01ea03ac219107e0e8c28a825903c500de0078037002a4b94113403784ae01a40b1817300b600940028e4d052600dc7d981b50a1d00de395803680d30e3c007403f807e3eca02ec0d70d25016e02d81730706016c03a855900d2009402e853d1a7e02f41fc82990cea350a05ec5091d5a047c5dd8c7b1c22350a02ec0251492290433c868f17ee1f6c1fc874b0a123ab408f80bd033a09e202dc0750ab201a402e8147032639f41098fc900b6039487e81370266034412d801304ba01520a3c0750ab201a4012816d0026051c74787d70492047c0f983570d8e1f94235868f0cf2350a0f9c201177505b603a855900ba01a40128d3d1ab614f433c8a470d1e144c3ec8d5d216205846b0407580ba01a401286770d1e1f648588075001e05cc41f838f03e605b426a826e82db089c2b2838f02da3a8c194407580ea01a401286770d1e1f6c3d487d9070607cc09382991ba20cd4216868f0fb61ea46e8804707f21f6409385af0f7607fc29e8bc91a7225bc24781f883ff1ea46e8804707f216bc3dd81ff0506207452181f98a360cec245824683e735c429e8a6280eb0174034802503f239f41098fc901ca43f427c84fb00ea004c0f9805480eb0174034802503f2144c10986770d1e1f6485887e10d86364c6ca8d990c1a3a8c03a863683f307e4137cd6f0a7a29820fcc6770d1e1f6c3a58013028e09240fc87d7023e0d5c5e482018a7a0a0a0fcc0131042096413581e38a420b4a034c069004a07e433c868f03531f6c3d481e3035101a60fc85390402156c2b080690a92253c26a42018402215456a84d515fd08062ac841d046e214426a416d85a20034137405d824601740b682711d4a14f46b68559040109c67478e7d1aa619dc1fc82991ce909b60ce8fca82db15742ab85351a710176091868b00ba0d0418181370a1209b429f816c84db19d41fc8299004a39d4009814704d309245df82219e823f2a107c257177d05fe27b817e840f2f0c0128dd0827f170c09f410984c237b43d390b104e215646cf81091b4507fe6e88257049a0a0a0f7c257072d079e0068fca83cb01bc34741e382d6374201ac02508d6183410d87e10abe319c17585610d8600d431b403786ba00da0e9c03d0efa074c0f241a58bde18da098c6770349015602a813083a7102425941bf8bd63d120b6c535043d03ae0368599070a0ef412a837d00de03ac1dd81fd0fb61d2c0d08c7918aa2ce4186816c834308749164189843a3d02075c38508620034136403581d6126c01a418180de11aa08ac4f7022905f627b80130e6a140c095828a82db18442f48e9c82d709240024031806239b205ec68b017a280a06ac37d00bd02f61408a00814710243eb809b80ae044a006c09b001a0d9a04dc09b001a1f3204dc09b0c021ab41e2816a8137180412b86ad03761604218818101360df405e409b837610c410286010d5a05f432387e909c6160404d80d5060a18240dd843105da188c73482a704ae4b8c2b2800d00260094007826b071e01f48a68c6702da07fc39081e301460bf40c48a77149e29a46e28a108313079c0b881a0813706ec04d417d837610c42c08839062105b67d98bab040d05ae76e92e502d9028e1038c7901463eca085c9cd0c2a26ea06ec46b01af1f6c3a58357003d003606e86010d5a00342cd828f0c9d026e2188838801b3854006810a8123) (ReplayFast.packedGroup 6 0x546cc86770d1e1f6c3a5801318ba1f5a00ac0151caa2dca00ac025008200cc69387df002a08bc34787db0f761ea43ec824f056626646a78d9d00b61d4409383fd09160ce405440338072368c1ca803280730094019838304ae2f643458c3d00721b7410e8d98808309546cc403f82d6120a019c0331b46095c01f86770d221f6c3a58bd9008236640098249245a327a020c0331b4600fc33b86910fb61ea404b8d4e806701041c28d75082e29a401f8c3d029200ca020c1bb1cf6364201fc03f14d215142a0853b1b4636440dd8d74807f00fc1ca8da2807f00fc6cc899f0a7205f46ba403f885616ec01f8a690a8a14ec6d181c11ae900fe1c18395007305cc6d1402984ae2f6200ec009071e0e0c048400982460d7400680a3052600a42e4801d001200e2014c35d0135007600e835d01460a4c00685bb0b92002401f8dd303de0d8403780290bd60be201fc35d01460a4c02092e5007d01061ae800d014600742de83f2803b015c1ae81430146022408985c702221724149876f049200e441181ef06e2099400e403986ba0a4c3b7824902b207bc4758285003b041c00e811f0902081401280dd008200e403a82af04f229a450889f5149e371453b4041804a0c7c02d805c807307bc08b81fa80130c740db8025031a11ba000c0010012010400086750072012c00086751211012e00086750cf2013c4be89808083009434780008013002402587db04ae01044c5855912ad012e02581e71205012e12b87db0eb21c6c5e9800d0fb61d6438d8bbe80831eec3d6875900822f0a004c25700122f0c3ed875900831c6c47e4009800202141804001800200244ce855b10bd0026004855b0ac2253201cc257115d0026000806b10820ecc42440018002265402c800180021d140254001835e02b400480b70106021c042858d0d5600041d480730366385c03882cb00ee40bc0e581c71fa640ec02090750b5210ac0bb803904123ca438a845d0dc20464838407180e20c5c03bc6ab00ed01c6040808700e20c6c1d480731c2e0b147d482b30b1a06bc06f8f99038a077a038c3a901060204877807103ba3e2410b8cb11f0601ec15185db1f2501ee3558e3c80ef4b8c71e4073810e0204042879700e6379c0388dee80e71e5c8e1915f00e60ac48f7801080e71e5c8988087010a386c74286fb05ba3a2a000c6ab010e020404280010f2e47046f38e8522be468416e85a6800301ac12b800080831aac0e3897501561c2200cc0a51dd100063558077000225d404785a1042e006402080a525c60c6a00cc6a10235000603b807309be13740008213019e0104052807c8003137c355858d035e16943ba80190396000422e8642800310ac00090ef1b6a1182000c001016e021c0408fb11f32038476c401989be1dd435081e123ae006488d407780e61aac03d84d700ee20942d2407d810602040428f85063609cc2978f831f26175c7c8407789ae01fc03b8e170d56020c04080850b3607540e4819f1f1e3e1418d82fb0a5e3e1c7c986a511022724186892c80f7385c3558083010202144ba85a1042e07540e48f8506360a8c1398f931f06176c8778f8880ef1aac3e684dd030901ce039888b110e0e141d6888280e706ec039807d1c2e01dc47188dd00f61cdc36082910dca1f443b5808d12063a7c359809711e90236355830d0dde07dc2d484c10bd618f203dc081010a0afc47a82bd001a240a039c6ab01b201cc35587350efa08340eb81cd0b5211f418d407380e601dc03d88e90a76238a03ec083010e21c4434871b0ebe1af443a8555110101ee03b88e311d2020c0408251082e3eb40e7903080ef013c08f80ce80e7020404288131006203438d875d05220afc15e8829001a20c2035c39100d501c639d911a80d7265402cc55912cd013e3ad871a809726142ac89508093012473181a30092395426340498bca095c5f18bbe8067058c04c900a806309b45df402981d62eda013c01b005a024200dc4f70a0a43fc00d802d03de00a427b8503021a005487f8027025200c4097801b005a0dd4019840707ce0a6c23484e909ca0a8410c80f4806713dc0868027025204bc3f580330a06005416383f6805343fc014801b005a03040f74031809601f407681dc805343fc01684f70cba066c008401b80361a5c0d6401b8efa43fc39a802d0d060e44880801500361aac05d81d30061009e39a812f2235006e08680151bca070200ac015005a009c014801b00be081200ac027005a00a400d805f002a355a00dc01b004e1df42048bcf0efa102433b802500360fe402c868e80371df42048237002b00a439a877d0806006c071883f002a04bc1918289022a029c13e82968053009c00d802d03dd009e016839103763324035820280371df4013840309ee06ac0248029003604ec05a401ba1fe048c024802721fe01c4027873521fe009c27b81ab21da061c014807b021a006c11f869d0156098a038d0ff009200a4013807b09ee013c119852d047e0232027c0050d060812024d0ff004e0014201840907f200b427b873509720764095834d009e01da013c02d00f6009c27b81ab009208e40584049a1fe01240ab812b229a0472024c02d00f6009c2018288804f100c20483f90052009c024804f0fd6003a024c4f70091013e0968683021625a44da899700e226ea024c28704ae))) (q (q (ReplayFast.packedGroup 6 0x2ef4787800101b62efa021c03f007200a43ed87a900de234c1fc85af0fb219d428d4041807e00e401487db0f5201bc46983f9007a31f4787800101b63f2a01fc03f0766326201fc02119c500f601c803d04aa00fc020825717a1010601c80150cea008401f800f00521f8436187db0f760094020825717aa246c5de4041819200fe01e82b30072008400780290fb61eec3a587a90fb2009400a8675007e33944c78d9b1b2a1f7c2d788d3049e0fe46a58e9307660ff424580a90ae500fe01f8c99004200e400a803f18b6009474c830f192e00f401c8025002a3a6433a8021001e00a43ec90b10fc21b0c75f8ea303ea126c15987db0f761f7c125891b0206252c049403f8072005433a8021001e00a43f086c30fb61eec01283b319c2338c48d8cc6807b008401f8043007a01045a5801507662cf2020c0390042019c67080411b2500f60228015007e00e4010800f00521f6c3a58043245a32640128e990072008400780290fb61d2c021922d069e00fc59e830d0079011610e8038808700fc01c802104ae2e945e18b2100830c3410d8014807f00fc12b8bd4807f00e4012834f008208740108039001e00a43ed874b245a326a01ec021174a48b462d4021807a00fc0a780430646002c0104043807a00fc64b825717a200e400a802107462dbc0228d890432010a022c03d007e363a021c0250086364a01fc0d5007100f601f8039004a008412a85bb04ae00541d1803d001a08645ea8b711b3600d4021c46b0fb61d64708819909dd00fe01c8015004a095c01f8269002500fe01c8025002a008412b83a30d62086442b8bc30312326201ec039004a005400982490442083a01ccc9d002a0efc1d98c3b06fa339a010c03f04ae0084019c0c3005201bc3ed80050492055400f402184ae007c023867700422bfc009800d04922c0c012868f0fb61f843a586b706ae047c39a87d70a122bcc00083f90a7206fc57240218a9200cc002825d0ac20084521894f009500ce023800d00660014124803900521f6c3f2874b0dae0d5c01e8561008a01846634039804a094c2be402184ae059c0108001007e010c0028249014600e457f8bd11c0600a2021c051008600fe1028015006600fc56283b3156500fe01982bb002a0ee41c2857c8043014c102802100a2049433b8545007d00860298b050a8a01a45798b050bda013c1b08417008e163433b86910fc21ae43ed874b0f52095c546802115fe16b4464810104ee0bdc116827b0ade1c8a010c047001a2c0c0108b00809f095c546804f007101a60298b050cee095c2a286910fb61d2c546842b02ce1cd418f811f21f62a7a029c04700a601a439a842b01e601b2034c053008e10ac12b816700d204d4036c385002a0ee4615853b082e42542f585e71872003461a40698d060e14034405380660aea01ec5611a9500d664d800d192d00ce0198391040a005401a806f000a09247a0803c8067095c01940478316022a01ac391040a00e412b8047006a0002027c253153d011e3eb8409002611fc1c78112806b057c01a85f30072095c129801e8073030c01c4035806a013c02380c3186a0094062404f872230ec00a83bf1939011e0388592806b095c1c88bd517ae030c5e88257001a2a3a000c035070a000201ac2c1072200061de825700f60094000806d02e600a43ed87a9006a081c5dc8bc311a6011c01487db0f52234c1fc87d921621f8436187bb0efa087c03e804f077500d61de800100da05cc01487d921621f8436187db0f761ea403d80250fbe093c0298043006a006c10f804f06fa0eec03e8cc1076631ca03ec8d30c1a3afc0b080ae806b0ef4000806d00a619d40b98025091e00a43ed87a90fb22d5446985af07f2146c01a4043804a010a029c06d004a1f7c124800500da05cc01487db0f52009469a88d307f216bc12b87df00a61d2c3ec801b1d26087c33c865918f100061de807b000216ec012825301d5000600683bb04ae223c5e1807d150e00045dc407d84ae2f0c00683bb004a01f435883a304320bc203ec25704aa2c745e1800d07762e7c186821b177101ee03d806d077a01f401487db0e9601fc00982a906c501fe12b834480fb01ec03683bd004a003c1c4859904a62efa03dc3bd04ae0d140ca836280ef007c716815e80eb1cd405f4073a1de03e2038c00d024501ae1868e99178500b60068bbe805301ac3be83f90e6a047c016806f03ca194c328846b00e200a45bc85bf0f5e1b1c12b802d06a62c8a014c06f08d601c4014825714ce123c246407180de11ac674802900e21564687407180de1a4c23585450ab6156457890ff149d01ae037805b0d2500d659c825718ee01b463c823d17290006000803480bb00048a7405980020c5202bc001225d013e03781fd0fb242c43ed87a904ae013c5dc8bc311a6396c1fc877d043e15c45d8404f809e015c356824d000a01640ca8b3880b3180c0de83271c760042027c06f0fbe01bc12b8bb90302013c3ed405780de095c124804f0fb607f2027c7a90e96081c6e8922d18e5012e0a681530a0901065ea8b71091e365201ecab30ac231f201ccaff0ac2351a019cbbd0ac22a3200accdf002a368c0198d27007a366412b8bd9005230f43e380cf0cc2047c28190fb07f21d3c35a839903d236841898b72805300541c28da2802b00a401280331a4e) (ReplayFast.packedGroup 5 0xce0ca800504ae2f1a002c02508d61f643ed87a9004600cc01a85af11a637441fc8249000a04fc7e586750a362efa019c033006b0ecc6414033804a11ac3ed87a911a60fe401980db002a1bac000403387663212017cc83199a0ecc6b2402d8bf6153400a402381aa008c72a80348047008c0108b46804700d40b980290fca1b5c3f086c300de00bc0198b8300460c3c1e680e90c79008e017817300521f6c0198b450762008c018874b033a00b403787a900721f7c127824b10fe2e0c1d787e10d86017401d81a5098a2d9201dc02f1706183c5bf4039823e16c413385be805b048401689f4806700bc0b9806f0fbe092c01487e10d861f6c3dd83b31682219c59f8e991db63afc081830f03ea126c04940238046178a017c033005e0052019c17300de00ec024815d006500be017855900722d941d98b3a80771f6c71b4039806605cc037848f032a2cda019c25714ce00cc01c803b1dda036a01dc67500020ffc14f403987662e5a01ac25714ce00cc1d98021172d00ce0108ba08063095c019402f8aae3a22016d0ff042639f402a8fc8803b0d8411185d480230e8c34b8323002208441ed4011805a1a641d1832305c6028405c801d005e1a5c34c80111cfe38ec039401d805a1a641d1832305b632c417180a10d2e0acc1e383c300c60ba41ed83c903d6004419591bf23e607b400e402d85260f24008832308ce11dc03282b3078e0bac8f991b3237e4b8c2148495096e01e402c863308dd007624a8056801b09340b44009823e00c2001c009005a000c345800d003a1cd2006c0090006095c124805b00ed000e0168255001e0e3c0008257004a003c001800d17860a0c2a286930fc21b0c01a825f056d00d612b88bb0612002c5df400d805a009412980010012003c0128249006a047c0068202806b0d5c71586c70a8a1f942358a10801b0e8c10c85150d623f7c8b582cd0455000e0018257001200941248bd318a21a3c3ed874b245a00345fc40218ab20052006c00304ae2f4c012825300590026009802c800700b412a800f005a00343458431071e0b8412b802110ee0924059803b001a1a2c5df887b02a229c46ac8b75024a02540048002805b003c1c7802d00be000401a854500ea283408f80251c3900d602f8015091a00b41c7805f220a00d465e811f002a1f643c887350ab234f41058a46806b017c2b4402d8712017c0a240218aae005600a8391180a0e1400ac015004200e4007803d0c5a00fc01680351f9500b601f803900521f6c3a58021005a48b4124801307663382016c03f04ae00f40168bd0807f095c01f803900521f6c3d4806f007a234c1fc80410086)) (q (ReplayFast.packedGroup 4 0x2932011c00117c9007e0008204803700046ab401980022f3200bc00119a1004e0008b80802300045c2400f800236e2004c0011ad5001e0008c86800b00045a1400397ce0006003800f000a00a43ed874b0002095c00f81a1002d0006004868b000210c40024001802a001412a8009000600a43ed874b00de00042ac80110342320c3758c888023001c12b8bd317422c7c0358bc680130024002c015000e00142ac8ccb19020ecc6b040098026102467484d50056033404e8214800f0df400187eb000e13543588011000a002439a81a7046e00641564009800e004401b40078fd6000c12b801b00261024012825904d633a4118805b0d1a1f6c003874b0011006e002814e802300141be8255003602e401180111cc20efc73b4023800a151a00dc00504aa08da008c4f3000b008406a80050bde004406181a9005100460b980050bde00a43ed87a9002219bc19a8343003606e45e1401b80521f6c3a589bc8023004401487db0f76008c3458027000a17bc02d801b0c1a00b420a401b806a3332008c02f00521f6c3d480050bde3744124804d178e00142f780290fb61ea446983f9191200a43ed874b06a9001600280230062006c0198011004a334c662846b0fb242c466680150ae225b2008c011018100ce00280d5199d001601980051911) (q (ReplayFast.packedGroup 3 0xe1c880018002002400a40018002000c1d98021000d000e01080168003006c1c880010016007a000c00100061a8434c86b1051e0f5412280fe80070e440018491003d000e332842e80030e44191832d0612095c0128001004e004c1fc877d026200140018bd30032003c30887f500521a9a002c323065a0c2412b8391004a0034007874f1c8a0674002400f8d6a1b0c458872f00450036008800d001d004e0008ded0f521f240158e2f00221cbc009402b80061cbc5e940258722007c1be838f023e08641d181db01723f7c7dc8391004a16140bc40098ab20022014c5710029009e01090ea8003000413040258002) (ReplayFast.packedGroup 0 0x80150ab2000c0028c288007000c00e40058006088a000c3850001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32344 : (runProg 6 (evenMask 217) (s32344,get4 s32344 0) p32344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h51 h64 h79 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u115 := (R u51 Z2613 51)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32344 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3976,(R Z7234 u108 108),(R u1 Z4 1)⟩,⟨Z774,Z4797,Z774,Z774⟩,⟨(R Z1734 u42 42),(R Z5432 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2809 126),Z6116,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4251 u127 127),(R Z7801 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z4929 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5536 u93 93) u102 102),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 (R u51 Z3032 51) 57),Z6452,(R u57 (R u51 Z3032 51) 57),(R u57 (R u51 Z3032 51) 57)⟩⟩,⟨⟨Z386,(R Z4409 u93 93),Z386,Z386⟩,⟨(R u71 Z1167 71),(R (R Z5032 u109 109) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 Z2171 106),(R Z5654 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3430,(R Z6762 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z570 u28 28),(R Z4619 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u92 Z1427 92),Z5310,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2432,(R Z5811 u117 117),Z2432,Z2432⟩,⟨Z3661,Z6918,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4020 u109 109),Z7296,(R u65 Z25 65)⟩,⟨(R Z805 u79 79),Z4826,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1813,(R Z5457 u102 102),Z1813,Z1813⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),Z6212,(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z290,Z4286,(R (R Z7849 u108 108) u116 116),Z290⟩,⟨Z1044,Z4959,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5566 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3208 126),Z6604,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z443,(R Z4455 u117 117),Z443,Z443⟩,⟨Z1217,(R Z5200 u109 109),Z1217,Z1217⟩,⟨Z2226,(R (R Z5683 u109 109) u117 117),Z2226,Z2226⟩,⟨Z3498,Z6815,Z3498,Z3498⟩⟩,⟨⟨Z621,Z4650,Z621,Z621⟩,⟨(R u126 Z1541 126),(R Z5341 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5836 u109 109) u127 127),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3756,(R Z6967 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4067 u93 93),Z7471,(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z4850 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,(R Z5490 u117 117),Z1829,Z1829⟩,⟨Z2920,Z6284,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z317 7),(R Z4340 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z4980 u102 102),Z1103,Z1103⟩,⟨Z2030,(R Z5594 u117 117),Z2030,Z2030⟩,⟨Z3327,(R Z6684 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z486 106),Z4506,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1251 57),(R Z5232 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2260,(R Z5722 u102 102),Z2260,Z2260⟩,⟨Z3547,Z6864,Z3547,Z3547⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4720 u117 117) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u31 Z1568 31),(R Z5367 u102 102),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5968,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3818,Z7056,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4120 u127 127),Z7615,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),(R Z4877 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5517 u93 93) u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2956 121),Z6356,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4374 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1127,(R Z5001 u127 127),Z1127,Z1127⟩,⟨Z2075,(R Z5626 u109 109),Z2075,Z2075⟩,⟨Z3380,Z6731,Z3380,Z3380⟩⟩,⟨⟨Z543,(R Z4543 u102 102),Z543,Z543⟩,⟨Z1341,(R Z5265 u102 102),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5742 u102 102) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3608,Z6887,Z3608,Z3608⟩⟩,⟨⟨(R Z704 u110 110),Z4744,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1666 1),(R Z5407 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u51 Z2637 51),Z6044,(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3862,(R (R Z7168 u108 108) u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3992,(R Z7268 u108 108),(R u1 Z12 1)⟩,⟨Z780,(R Z4802 u102 102),Z780,Z780⟩,⟨(R u106 Z1752 106),(R Z5439 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2825,Z6144,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4260 u93 93),(R Z7819 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4941 u102 102),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1928,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1928,Z1928⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z6480 u108 108),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4419 u93 93) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,Z5036,Z1182,Z1182⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5659 u102 102) u117 117),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3443,Z6774,Z3443,Z3443⟩⟩,⟨⟨(R u92 Z575 92),(R Z4626 u109 109),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5316 u102 102),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5817 u109 109),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3690,Z6925,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4027,Z7309,(R u65 Z29 65)⟩,⟨(R Z809 u79 79),Z4832,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1817 u115 115),(R (R Z5463 u102 102) u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z6228 u116 116),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4304,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1070 u93 93),(R Z4965 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1997 7),(R Z5574 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3301 126),Z6632,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z462 u42 42),Z4464,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1223,Z5210,Z1223,Z1223⟩,⟨(R Z2237 u108 108),(R Z5689 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3505,Z6823,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4666,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u126 Z1546 126),Z5349,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2506 u108 108) u110 110),Z5841,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3776,Z6986,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4071,(R Z7488 u116 116),(R u65 Z62 65)⟩,⟨Z864,(R (R Z4855 u102 102) u117 117),Z864,Z864⟩,⟨Z1833,(R Z5498 u127 127),Z1833,Z1833⟩,⟨(R Z2927 u116 116),Z6300,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4348,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,Z4985,Z1108,Z1108⟩,⟨Z2042,(R Z5601 u102 102),Z2042,Z2042⟩,⟨Z3341,(R Z6700 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z503,(R Z4520 u102 102),Z503,Z503⟩,⟨(R u121 Z1276 121),Z5238,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u42 42),(R (R (R Z5728 u102 102) u109 109) u117 117),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3563,(R Z6870 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z681,(R Z4727 u127 127),Z681,Z681⟩,⟨Z1606,(R Z5382 u109 109),Z1606,Z1606⟩,⟨Z2605,Z5984,Z2605,Z2605⟩,⟨Z3827,Z7070,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4199 u93 93),(R Z7627 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),(R (R Z4882 u109 109) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1873,(R (R Z5521 u93 93) u102 102),Z1873,Z1873⟩,⟨(R u121 Z2960 121),Z6384,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4387 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z5006 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u102 102),(R (R Z5631 u109 109) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3386,Z6743,Z3386,Z3386⟩⟩,⟨⟨Z547,(R Z4548 u102 102),Z547,Z547⟩,⟨(R Z1365 u28 28),Z5279,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R (R Z5751 u102 102) u127 127),Z2404,Z2404⟩,⟨Z3616,Z6893,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z714 7),Z4749,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5418 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u51 Z2671 51),Z6060,(R u51 Z2671 51),(R u51 Z2671 51)⟩,⟨Z3868,Z7190,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3998,Z7277,(R u1 Z17 1)⟩,⟨Z796,(R Z4812 u127 127),Z796,Z796⟩,⟨(R Z1761 u102 102),(R Z5446 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u51 Z2830 51),Z6168,(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨Z247,Z4266,(R Z7825 u116 116),Z247⟩,⟨(R u84 Z1008 84),Z4946,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,(R Z5556 u93 93),Z1937,Z1937⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6504,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4428 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R Z5041 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2198,Z5673,Z2198,Z2198⟩,⟨Z3469,(R Z6789 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z583,(R Z4640 u109 109),Z583,Z583⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5323 u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2459,(R (R Z5822 u109 109) u127 127),Z2459,Z2459⟩,⟨Z3716,(R Z6930 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4039,(R Z7379 u108 108),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4840,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R Z5480 u127 127),Z1821,Z1821⟩,⟨Z2885,Z6244,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z304 7),(R Z4313 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4970 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),(R Z6648 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4470 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1228,Z5216,Z1228,Z1228⟩,⟨Z2241,(R Z5697 u127 127),Z2241,Z2241⟩,⟨Z3522,Z6833,Z3522,Z3522⟩⟩,⟨⟨Z653,Z4684,Z653,Z653⟩,⟨(R u31 Z1556 31),(R Z5355 u109 109),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R u57 Z2515 57),(R Z5861 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3784,(R Z7023 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4080 u102 102),Z7516,(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z4868 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1837,(R Z5507 u127 127),Z1837,Z1837⟩,⟨(R u57 Z2939 57),Z6324,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4358,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1116,(R Z4991 u102 102),Z1116,Z1116⟩,⟨Z2053,(R Z5606 u102 102),Z2053,Z2053⟩,⟨Z3355,Z6713,Z3355,Z3355⟩⟩,⟨⟨Z518,(R Z4527 u102 102),Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5247 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),(R Z5732 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3570,(R Z6878 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z689,Z4735,Z689,Z689⟩,⟨(R u92 Z1644 92),(R Z5391 u109 109),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2611 u122 122),Z6012,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3832,Z7107,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z156,Z4219,Z7661,Z156⟩,⟨Z909,(R Z4888 u127 127),Z909,Z909⟩,⟨Z1888,(R Z5526 u93 93),Z1888,Z1888⟩,⟨(R (R u121 Z2964 121) u122 122),Z6404,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4396 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5011 u102 102) u127 127),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2083,Z5640,Z2083,Z2083⟩,⟨Z3413,Z6748,Z3413,Z3413⟩⟩,⟨⟨Z553,(R Z4590 u109 109),Z553,Z553⟩,⟨(R u92 Z1376 92),(R Z5289 u109 109),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2413,(R (R Z5792 u109 109) u117 117),Z2413,Z2413⟩,⟨Z3635,(R Z6897 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4775,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u65 Z1700 65),(R (R Z5423 u93 93) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z6084,Z2680,Z2680⟩,⟨Z3882,Z7203,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u102 102),(R Z7290 u116 116),(R u65 Z21 65)⟩,⟨Z800,(R (R Z4818 u93 93) u109 109),Z800,Z800⟩,⟨(R u51 Z1779 51),Z5451,(R u51 Z1779 51),(R u51 Z1779 51)⟩,⟨(R u51 Z2838 51),Z6184,(R u51 Z2838 51),(R u51 Z2838 51)⟩⟩,⟨⟨Z269,(R Z4271 u102 102),(R Z7830 u116 116),Z269⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),(R Z6520 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4440 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z5051 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2210,Z5678,Z2210,Z2210⟩,⟨Z3473,(R Z6802 u108 108),Z3473,Z3473⟩⟩,⟨⟨Z599,(R (R Z4645 u109 109) u127 127),Z599,Z599⟩,⟨(R u31 Z1458 31),(R (R Z5332 u93 93) u109 109),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2488,(R (R Z5827 u109 109) u127 127),Z2488,Z2488⟩,⟨Z3743,Z6940,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4056,(R Z7421 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z4845 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5485 u109 109),Z1825,Z1825⟩,⟨(R (R Z2900 u54 54) u64 64),Z6268,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4326 u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,(R (R Z4975 u93 93) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5587 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,Z6664,Z3321,Z3321⟩⟩,⟨⟨(R u106 Z481 106),Z4486,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u57 Z1242 57),(R Z5223 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,(R (R Z5717 u102 102) u109 109),Z2250,Z2250⟩,⟨Z3531,Z6858,Z3531,Z3531⟩⟩,⟨⟨(R u46 Z659 46),(R Z4712 u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u31 Z1560 31),(R Z5362 u127 127),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R (R Z2556 u115 115) u117 117),(R Z5872 u127 127),(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3801,Z7041,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4108 u117 117),Z7567,(R u65 Z70 65)⟩,⟨(R u84 Z894 84),Z4873,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1848,(R Z5512 u93 93),Z1848,Z1848⟩,⟨(R u57 Z2947 57),Z6340,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4366 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1123,Z4996,Z1123,Z1123⟩,⟨Z2062,(R Z5621 u117 117),Z2062,Z2062⟩,⟨Z3373,Z6725,Z3373,Z3373⟩⟩,⟨⟨Z529,(R Z4532 u102 102),Z529,Z529⟩,⟨(R u92 Z1325 92),(R Z5259 u102 102),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5737 u102 102) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3591,(R Z6883 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z700 u110 110),Z4739,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1652,(R (R Z5396 u109 109) u127 127),Z1652,Z1652⟩,⟨(R u51 Z2623 51),Z6028,(R u51 Z2623 51),(R u51 Z2623 51)⟩,⟨Z3858,(R Z7154 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4226,(R Z7714 u108 108),(R Z166 u20 20)⟩,⟨(R u51 Z935 51),(R Z4923 u93 93),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1897,(R (R Z5531 u93 93) u127 127),Z1897,Z1897⟩,⟨(R u57 Z3021 57),Z6432,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4405 u93 93) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5026,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5649 u117 117) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3424,Z6753,Z3424,Z3424⟩⟩,⟨⟨Z561,Z4598,Z561,Z561⟩,⟨(R u92 Z1421 92),(R Z5302 u127 127),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2423,Z5800,Z2423,Z2423⟩,⟨Z3645,Z6901,Z3645,Z3645⟩⟩,⟨⟨Z759,Z4787,Z759,Z759⟩,⟨Z1712,(R Z5428 u93 93),Z1712,Z1712⟩,⟨Z2738,Z6100,Z2738,Z2738⟩,⟨Z3939,Z7224,Z3939,Z3939⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R Z7236 u116 116),(R u1 Z5 1)⟩,⟨Z775,(R Z4798 u127 127),Z775,Z775⟩,⟨(R u106 Z1740 106),Z5434,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2813 126),Z6120,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4255,(R Z7808 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u115 115),(R Z4938 u93 93),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3047 121),Z6468,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R Z4411 u93 93),Z387,Z387⟩,⟨(R u71 Z1171 71),(R Z5033 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5655 u102 102) u109 109),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3433,Z6764,Z3433,Z3433⟩⟩,⟨⟨(R Z571 u28 28),(R Z4622 u109 109),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5311 u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5813 u117 117) u127 127),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3663,Z6919,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4022,Z7300,(R u65 Z26 65)⟩,⟨(R Z806 u79 79),(R Z4827 u102 102),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1814 u115 115),(R Z5458 u102 102),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),Z6216,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z294,Z4290,(R (R Z7851 u108 108) u116 116),Z294⟩,⟨Z1046,Z4960,Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6608,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z446,(R Z4456 u117 117),Z446,Z446⟩,⟨(R u84 Z1219 84),(R Z5207 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2232,(R Z5684 u109 109),Z2232,Z2232⟩,⟨Z3500,(R Z6816 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z623,(R Z4658 u117 117),Z623,Z623⟩,⟨(R u126 Z1542 126),Z5343,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z5837 u109 109) u127 127),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3757,Z6971,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4068 u93 93),(R Z7472 u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R (R Z4851 u102 102) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z5493 u127 127),Z1830,Z1830⟩,⟨Z2924,(R Z6288 u116 116),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z318 71),Z4342,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z4982,Z1105,Z1105⟩,⟨Z2031,(R Z5597 u127 127),Z2031,Z2031⟩,⟨Z3335,Z6688,Z3335,Z3335⟩⟩,⟨⟨Z487,(R Z4510 u127 127),Z487,Z487⟩,⟨(R u121 Z1265 121),(R Z5233 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,(R (R Z5724 u102 102) u127 127),Z2261,Z2261⟩,⟨Z3548,(R Z6865 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u46 Z670 46),Z4722,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u31 Z1569 31),(R (R Z5369 u102 102) u117 117),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5972,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3823,Z7057,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4192,(R Z7616 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z4879 u109 109) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5518 u93 93),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2957 121),Z6360,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4375 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1128,(R Z5003 u102 102),Z1128,Z1128⟩,⟨Z2076,(R (R Z5628 u109 109) u117 117),Z2076,Z2076⟩,⟨Z3382,Z6732,Z3382,Z3382⟩⟩,⟨⟨(R Z544 u79 79),(R Z4544 u102 102),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u31 Z1352 31),(R Z5266 u102 102),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z5747 u102 102) u117 117),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3610,Z6888,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),Z4745,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1668 1),(R (R Z5414 u117 117) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u51 Z2667 51),Z6048,(R u51 Z2667 51),(R u51 Z2667 51)⟩,⟨Z3863,Z7176,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3994 u93 93),(R Z7274 u108 108),(R u1 Z13 1)⟩,⟨Z782,(R Z4805 u109 109),Z782,Z782⟩,⟨(R u106 Z1753 106),Z5441,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u51 Z2826 51),Z6148,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4263,(R Z7821 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),Z4943,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1929 46),(R (R Z5551 u93 93) u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3071,Z6484,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4420 u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,(R Z5038 u117 117),Z1196,Z1196⟩,⟨Z2189,(R Z5660 u102 102),Z2189,Z2189⟩,⟨Z3445,(R Z6775 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z577,(R Z4627 u109 109),Z577,Z577⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5318,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5819 u109 109) u117 117),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3691,Z6926,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4036 u117 117),Z7320,(R u65 Z30 65)⟩,⟨Z811,(R Z4834 u117 117),Z811,Z811⟩,⟨Z1818,(R Z5473 u109 109),Z1818,Z1818⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6232,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4306,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1072 u117 117),(R Z4966 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5575 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3302 126),Z6636,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4466 u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1224,(R Z5211 u102 102),Z1224,Z1224⟩,⟨(R Z2238 u108 108),Z5691,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3517,(R Z6825 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4670 u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1547 u93 93),(R Z5351 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2507,(R Z5842 u127 127),Z2507,Z2507⟩,⟨Z3778,(R Z6990 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,Z7489,(R u65 Z63 65)⟩,⟨Z873,(R Z4856 u102 102),Z873,Z873⟩,⟨Z1834,(R Z5503 u117 117),Z1834,Z1834⟩,⟨Z2928,Z6304,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z325 71),(R Z4354 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,(R Z4987 u117 117),Z1112,Z1112⟩,⟨Z2044,(R Z5602 u102 102),Z2044,Z2044⟩,⟨Z3351,(R Z6704 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z514,(R (R Z4521 u102 102) u109 109),Z514,Z514⟩,⟨(R u121 Z1277 121),(R Z5239 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2296 46),(R (R Z5729 u102 102) u109 109),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3564,(R Z6872 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z683,(R Z4730 u127 127),Z683,Z683⟩,⟨(R u31 Z1614 31),Z5384,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5988,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3828,(R Z7078 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4200 u93 93),(R (R Z7628 u108 108) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z4883,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1876,(R Z5523 u93 93),Z1876,Z1876⟩,⟨(R u121 Z2961 121),Z6392,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4388 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5008 u102 102) u117 117),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2080 u102 102),Z5632,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3388,(R Z6744 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z548,(R (R Z4550 u102 102) u127 127),Z548,Z548⟩,⟨(R u92 Z1369 92),(R Z5284 u127 127),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2407,(R (R Z5752 u102 102) u127 127),Z2407,Z2407⟩,⟨Z3617,Z6894,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z716 7),Z4768,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5419 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u51 Z2672 51),Z6072,(R u51 Z2672 51),(R u51 Z2672 51)⟩,⟨Z3875,(R Z7198 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3999,(R Z7283 u108 108),(R u1 Z18 1)⟩,⟨Z797,(R Z4813 u93 93),Z797,Z797⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨Z2833,Z6172,Z2833,Z2833⟩⟩,⟨⟨Z259,Z4268,(R Z7827 u108 108),Z259⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4951 u127 127),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u46 Z1939 46),(R (R Z5558 u93 93) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6508,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4434,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R Z5043 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2200,Z5674,Z2200,Z2200⟩,⟨Z3470,Z6790,Z3470,Z3470⟩⟩,⟨⟨(R u92 Z584 92),(R Z4642 u109 109),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1439 92),(R Z5326 u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2461,(R (R Z5824 u109 109) u117 117),Z2461,Z2461⟩,⟨Z3727,Z6931,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4042,(R (R Z7393 u108 108) u116 116),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R Z4841 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,(R Z5481 u109 109),Z1822,Z1822⟩,⟨Z2888,Z6248,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),(R Z4316 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z4971 u93 93) u109 109),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z6652,Z3317,Z3317⟩⟩,⟨⟨Z477,Z4478,Z477,Z477⟩,⟨Z1232,(R Z5218 u117 117),Z1232,Z1232⟩,⟨Z2247,(R Z5702 u117 117),Z2247,Z2247⟩,⟨Z3524,(R Z6835 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z654,Z4686,Z654,Z654⟩,⟨(R u31 Z1557 31),Z5356,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R u57 (R u51 Z2518 51) 57),(R Z5869 u117 117),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨Z3786,(R (R Z7032 u108 108) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R Z7520 u116 116),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),Z4869,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1838,(R Z5508 u127 127),Z1838,Z1838⟩,⟨(R u57 Z2941 57),Z6328,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4360,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,Z4993,Z1118,Z1118⟩,⟨Z2054,(R (R Z5607 u102 102) u127 127),Z2054,Z2054⟩,⟨Z3357,Z6715,Z3357,Z3357⟩⟩,⟨⟨Z519,(R Z4528 u102 102),Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5249,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R (R Z5734 u102 102) u117 117),Z2310,Z2310⟩,⟨Z3572,(R (R Z6879 u108 108) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z690,Z4736,Z690,Z690⟩,⟨Z1646,(R (R Z5393 u109 109) u117 117),Z1646,Z1646⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6016 u108 108),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3833,Z7112,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4220,(R Z7671 u116 116),(R Z162 u20 20)⟩,⟨Z910,(R Z4890 u117 117),Z910,Z910⟩,⟨Z1893,(R (R Z5528 u93 93) u117 117),Z1893,Z1893⟩,⟨Z3018,Z6408,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),(R Z4398 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5021 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5642 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3415,Z6749,Z3415,Z3415⟩⟩,⟨⟨Z555,(R Z4592 u109 109),Z555,Z555⟩,⟨(R u92 Z1377 92),(R (R Z5291 u109 109) u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2415,(R Z5793 u109 109),Z2415,Z2415⟩,⟨Z3641,Z6898,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z723 7),Z4778,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5424 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2683,(R Z6088 u108 108),Z2683,Z2683⟩,⟨Z3883,(R Z7211 u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4014,(R Z7292 u116 116),(R u65 Z22 65)⟩,⟨Z802,(R Z4820 u93 93),Z802,Z802⟩,⟨(R u51 Z1782 51),(R Z5453 u127 127),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2839,Z6188,Z2839,Z2839⟩⟩,⟨⟨Z270,(R Z4272 u102 102),(R (R Z7838 u108 108) u116 116),Z270⟩,⟨Z1025,(R Z4955 u102 102),Z1025,Z1025⟩,⟨(R u7 Z1986 7),(R (R Z5563 u93 93) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3199 126),Z6524,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4442,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,(R (R Z5053 u117 117) u127 127),Z1212,Z1212⟩,⟨Z2212,(R Z5679 u127 127),Z2212,Z2212⟩,⟨Z3488,Z6807,Z3488,Z3488⟩⟩,⟨⟨Z609,(R (R Z4646 u109 109) u127 127),Z609,Z609⟩,⟨(R u31 Z1461 31),(R Z5333 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2489,(R (R Z5832 u109 109) u117 117),Z2489,Z2489⟩,⟨Z3750,Z6953,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4058,Z7428,(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z4846,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R Z5486 u109 109),Z1826,Z1826⟩,⟨(R (R Z2902 u54 54) u64 64),Z6272,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4328 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z4976 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z5589,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R Z6668 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u106 Z482 106),Z4490,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1245 57),(R (R Z5224 u93 93) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2251,(R Z5718 u102 102),Z2251,Z2251⟩,⟨Z3534,(R Z6859 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u46 Z661 46),(R Z4716 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u31 Z1562 31),(R Z5364 u102 102),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2560,Z5956,Z2560,Z2560⟩,⟨Z3803,Z7047,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4110,Z7572,(R u65 Z71 65)⟩,⟨Z895,Z4874,Z895,Z895⟩,⟨Z1851,(R (R Z5513 u93 93) u109 109),Z1851,Z1851⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6344 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4368 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1124,(R Z4998 u117 117),Z1124,Z1124⟩,⟨Z2064,Z5622,Z2064,Z2064⟩,⟨Z3375,Z6726,Z3375,Z3375⟩⟩,⟨⟨Z535,(R (R Z4539 u102 102) u117 117),Z535,Z535⟩,⟨(R u92 Z1326 92),(R (R Z5260 u102 102) u109 109),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5739 u102 102) u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3593,Z6884,Z3593,Z3593⟩⟩,⟨⟨(R Z701 u110 110),(R Z4740 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1656 u95 95),Z5397,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u51 Z2632 51),Z6032,(R u51 Z2632 51),(R u51 Z2632 51)⟩,⟨Z3859,(R Z7156 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4228,(R Z7716 u116 116),(R u84 Z187 84)⟩,⟨(R Z938 u20 20),Z4925,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R Z5533 u93 93) u102 102),(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3022 57),(R Z6436 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4406 u93 93) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R Z5028 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5650,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3425,Z6757,Z3425,Z3425⟩⟩,⟨⟨Z564,Z4610,Z564,Z564⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5307 u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2425,(R Z5801 u127 127),Z2425,Z2425⟩,⟨Z3647,Z6905,Z3647,Z3647⟩⟩,⟨⟨Z769,(R Z4788 u102 102),Z769,Z769⟩,⟨Z1715,(R Z5429 u93 93),Z1715,Z1715⟩,⟨(R (R Z2740 u54 54) u61 61),Z6104,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3947,(R Z7225 u116 116),Z3947,Z3947⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,Z7241,(R u1 Z6 1)⟩,⟨Z777,(R Z4799 u93 93),Z777,Z777⟩,⟨Z1741,(R Z5435 u109 109),Z1741,Z1741⟩,⟨(R u126 Z2816 126),Z6124,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4256,(R Z7810 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4939,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1925,(R (R Z5539 u93 93) u102 102),Z1925,Z1925⟩,⟨(R u121 Z3048 121),Z6472,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4412 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5034 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5656 u102 102),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3434,Z6768,Z3434,Z3434⟩⟩,⟨⟨Z573,(R Z4623 u109 109),Z573,Z573⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5312 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5815 u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3665,Z6920,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4025,(R Z7305 u116 116),(R u65 Z27 65)⟩,⟨(R Z807 u79 79),Z4829,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1815 u115 115),(R (R Z5460 u102 102) u117 117),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R (R Z2874 u115 115) u117 117),(R Z6220 u108 108),(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩⟩,⟨⟨(R Z295 u102 102),Z4292,(R Z7852 u116 116),(R Z295 u102 102)⟩,⟨Z1047,(R Z4962 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u31 Z3231 31),(R Z6616 u108 108),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z452,Z4458,Z452,Z452⟩,⟨(R u84 Z1220 84),(R Z5208 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2233,(R Z5685 u109 109),Z2233,Z2233⟩,⟨Z3501,Z6818,Z3501,Z3501⟩⟩,⟨⟨Z625,(R Z4660 u117 117),Z625,Z625⟩,⟨(R u126 Z1544 126),(R Z5344 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5839 u117 117),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3763,Z6976,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4069,(R Z7483 u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z4852 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z5495 u117 117),Z1831,Z1831⟩,⟨(R Z2925 u116 116),Z6292,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4344,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R Z4983 u109 109),Z1106,Z1106⟩,⟨Z2033,(R Z5599 u102 102),Z2033,Z2033⟩,⟨Z3337,(R Z6692 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4512 u127 127),Z493,Z493⟩,⟨(R u121 Z1270 121),(R (R Z5234 u93 93) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2262,(R (R Z5725 u102 102) u109 109),Z2262,Z2262⟩,⟨Z3550,Z6866,Z3550,Z3550⟩⟩,⟨⟨Z679,(R Z4725 u127 127),Z679,Z679⟩,⟨(R u31 Z1574 31),(R Z5370 u102 102),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5976,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3824,Z7061,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,(R Z7621 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),(R Z4880 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5519 u93 93),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2958 121),Z6376,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4376 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R (R Z5004 u102 102) u109 109),Z1129,Z1129⟩,⟨(R Z2077 u102 102),(R Z5629 u109 109),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3384,Z6733,Z3384,Z3384⟩⟩,⟨⟨(R Z545 u79 79),(R Z4546 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1355,(R (R Z5267 u102 102) u127 127),Z1355,Z1355⟩,⟨Z2401,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2401,Z2401⟩,⟨Z3611,Z6889,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z710 7),(R Z4747 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5415,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u51 Z2668 51),Z6052,(R u51 Z2668 51),(R u51 Z2668 51)⟩,⟨Z3864,(R Z7184 u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3995 u93 93),Z7275,(R u1 Z15 1)⟩,⟨Z783,Z4807,Z783,Z783⟩,⟨Z1754,(R Z5443 u102 102),Z1754,Z1754⟩,⟨Z2827,Z6152,Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4264,Z7822,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4944 u109 109),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1931,(R Z5553 u93 93),Z1931,Z1931⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6488 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4422,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,Z5039,Z1197,Z1197⟩,⟨Z2194,(R Z5661 u102 102),Z2194,Z2194⟩,⟨Z3446,(R Z6777 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4636 u109 109) u117 117),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5320,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2454,(R Z5820 u109 109),Z2454,Z2454⟩,⟨Z3696,(R Z6928 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4037,Z7332,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4837 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,Z5475,Z1819,Z1819⟩,⟨Z2878,Z6236,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z302 7),(R Z4310 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4967 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3304 126),(R Z6640 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z472,(R Z4467 u127 127),Z472,Z472⟩,⟨(R u84 Z1226 84),Z5213,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2239 u108 108),(R Z5692 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3519,(R Z6827 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4678 u117 117),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u31 Z1554 31),(R Z5352 u102 102),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u57 (R u51 Z2509 51) 57),(R (R Z5849 u117 117) u127 127),(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨Z3780,(R Z7018 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,Z7506,(R u65 Z64 65)⟩,⟨Z882,(R Z4857 u102 102),Z882,Z882⟩,⟨Z1835,(R Z5504 u117 117),Z1835,Z1835⟩,⟨(R Z2929 u116 116),Z6308,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4355 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,Z4988,Z1114,Z1114⟩,⟨Z2048,(R (R Z5604 u102 102) u117 117),Z2048,Z2048⟩,⟨Z3352,Z6708,Z3352,Z3352⟩⟩,⟨⟨Z515,(R (R Z4523 u102 102) u109 109),Z515,Z515⟩,⟨(R Z1282 u93 93),(R Z5243 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2297 46),(R (R Z5730 u102 102) u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3566,(R Z6874 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z684,(R Z4732 u127 127),Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5388,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6004,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3829,Z7083,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4204,(R Z7629 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,(R Z4885 u117 117),Z907,Z907⟩,⟨Z1879,(R (R Z5524 u93 93) u109 109),Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z6396 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4390 u93 93) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5009 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2081,(R Z5634 u117 117),Z2081,Z2081⟩,⟨Z3390,Z6745,Z3390,Z3390⟩⟩,⟨⟨Z550,(R (R Z4552 u102 102) u127 127),Z550,Z550⟩,⟨(R u92 Z1370 92),(R Z5285 u109 109),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2409,(R Z5789 u109 109),Z2409,Z2409⟩,⟨Z3619,Z6895,Z3619,Z3619⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4772,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u65 Z1695 65),(R (R Z5420 u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u51 Z2674 51),Z6076,(R u51 Z2674 51),(R u51 Z2674 51)⟩,⟨Z3880,Z7199,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R Z7287 u108 108),(R u65 Z19 65)⟩,⟨Z798,(R Z4814 u93 93),Z798,Z798⟩,⟨(R u51 Z1771 51),Z5448,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 Z2836 51),Z6176,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨Z267,(R Z4269 u102 102),(R (R Z7828 u108 108) u116 116),Z267⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4952 u93 93),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1977,(R (R Z5559 u93 93) u109 109),Z1977,Z1977⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6512,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4437 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,Z5044,Z1206,Z1206⟩,⟨Z2206,(R Z5676 u117 117),Z2206,Z2206⟩,⟨Z3471,(R Z6791 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u92 Z589 92),(R Z4643 u109 109),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5328 u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2463,(R Z5825 u109 109),Z2463,Z2463⟩,⟨Z3739,Z6934,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4046 u127 127),(R Z7419 u108 108),Z35⟩,⟨(R u65 Z840 65),Z4842,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,(R Z5482 u109 109),Z1823,Z1823⟩,⟨Z2897,Z6252,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z306 7),Z4320,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z4972 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5584 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,Z6656,Z3318,Z3318⟩⟩,⟨⟨Z478,Z4480,Z478,Z478⟩,⟨Z1235,(R Z5221 u127 127),Z1235,Z1235⟩,⟨Z2248,(R (R Z5704 u117 117) u127 127),Z2248,Z2248⟩,⟨Z3527,(R Z6837 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u46 Z656 46),Z4688,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u31 Z1558 31),Z5360,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u121 Z2541 121),(R (R Z5870 u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,Z7037,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u109 109),(R Z7548 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),Z4870,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1839,(R Z5509 u93 93),Z1839,Z1839⟩,⟨(R u57 Z2945 57),Z6332,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4362,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1119,(R Z4994 u109 109),Z1119,Z1119⟩,⟨Z2055,(R Z5617 u109 109),Z2055,Z2055⟩,⟨Z3359,Z6716,Z3359,Z3359⟩⟩,⟨⟨Z522,(R Z4530 u102 102),Z522,Z522⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5254 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2321 u61 61),(R Z5735 u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3579,(R Z6880 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z692,(R Z4737 u93 93),Z692,Z692⟩,⟨(R u92 Z1649 92),(R Z5394 u109 109),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u51 Z2619 51),Z6020,(R u51 Z2619 51),(R u51 Z2619 51)⟩,⟨Z3835,(R Z7114 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z163,(R Z4223 u109 109),(R Z7674 u108 108),Z163⟩,⟨Z915,Z4891,Z915,Z915⟩,⟨Z1894,(R Z5529 u93 93),Z1894,Z1894⟩,⟨(R u57 Z3019 57),Z6424,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4399 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5023,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2105 u42 42),(R Z5647 u117 117),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3417,Z6750,Z3417,Z3417⟩⟩,⟨⟨Z557,Z4594,Z557,Z557⟩,⟨Z1387,(R Z5297 u127 127),Z1387,Z1387⟩,⟨Z2417,(R (R Z5795 u109 109) u127 127),Z2417,Z2417⟩,⟨Z3642,(R Z6899 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4783 u127 127),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u65 Z1704 65),(R Z5425 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2692 u20 20),Z6092,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3884,Z7220,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4017 u109 109),Z7293,(R u65 Z23 65)⟩,⟨Z803,(R (R Z4822 u93 93) u117 117),Z803,Z803⟩,⟨Z1787,(R Z5455 u102 102),Z1787,Z1787⟩,⟨(R u51 Z2842 51),Z6192,(R u51 Z2842 51),(R u51 Z2842 51)⟩⟩,⟨⟨Z272,Z4278,(R Z7842 u116 116),Z272⟩,⟨Z1032,Z4957,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z5564 u93 93) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),(R Z6528 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z436,Z4446,Z436,Z436⟩,⟨(R u84 Z1213 84),Z5196,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2213,(R Z5680 u109 109),Z2213,Z2213⟩,⟨Z3489,Z6811,Z3489,Z3489⟩⟩,⟨⟨Z615,(R (R Z4647 u109 109) u127 127),Z615,Z615⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5336 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2490,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2490,Z2490⟩,⟨Z3754,(R Z6957 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4062,(R Z7430 u108 108),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4847,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R (R Z5487 u109 109) u127 127),Z1827,Z1827⟩,⟨(R (R Z2904 u54 54) u64 64),Z6276,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4334,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4978 u93 93) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5590 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,Z6672,Z3325,Z3325⟩⟩,⟨⟨(R u106 Z484 106),(R Z4500 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1248 57),(R (R Z5227 u93 93) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R Z5719 u102 102),Z2252,Z2252⟩,⟨Z3545,(R Z6861 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z663,(R (R Z4718 u117 117) u127 127),Z663,Z663⟩,⟨(R u31 Z1563 31),(R (R Z5365 u102 102) u109 109),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2576,Z5960,Z2576,Z2576⟩,⟨Z3805,(R Z7049 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z88,Z4114,Z7612,Z88⟩,⟨Z897,(R Z4875 u127 127),Z897,Z897⟩,⟨Z1857,(R Z5514 u93 93),Z1857,Z1857⟩,⟨(R u121 Z2954 121),Z6348,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4371 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1125,Z4999,Z1125,Z1125⟩,⟨Z2073,(R Z5624 u127 127),Z2073,Z2073⟩,⟨Z3376,(R Z6727 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4540 u102 102) u117 117),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u92 Z1328 92),(R Z5261 u102 102),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5740 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3594,Z6885,Z3594,Z3594⟩⟩,⟨⟨(R Z702 u110 110),Z4742,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1659,(R Z5402 u127 127),Z1659,Z1659⟩,⟨(R u51 Z2634 51),Z6036,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3860,Z7158,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z189,(R Z4240 u117 117),(R (R Z7728 u108 108) u116 116),Z189⟩,⟨(R u84 Z944 84),(R Z4926 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R (R Z5534 u93 93) u102 102) u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 (R u51 Z3029 51) 57),Z6440,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4407 u93 93) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R Z5029 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R Z5651 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3427,(R Z6760 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z567 u28 28),Z4614,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5308 u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2426,Z5804,Z2426,Z2426⟩,⟨Z3651,(R Z6913 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z770,(R Z4791 u109 109),Z770,Z770⟩,⟨Z1718,(R (R Z5430 u93 93) u127 127),Z1718,Z1718⟩,⟨(R (R Z2741 u54 54) u61 61),Z6108,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3971 u127 127),Z7227,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R Z7244 u108 108),(R u1 Z7 1)⟩,⟨Z779,Z4800,Z779,Z779⟩,⟨(R u106 Z1746 106),Z5437,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6128,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4259 u93 93),(R (R Z7813 u108 108) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),Z4940,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z1926 46),(R (R Z5540 u93 93) u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3060 121),Z6476,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4416 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1177 u95 95),(R (R Z5035 u109 109) u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5657 u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3437,Z6772,Z3437,Z3437⟩⟩,⟨⟨Z574,(R Z4624 u109 109),Z574,Z574⟩,⟨(R u92 Z1430 92),Z5315,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5816 u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3689,Z6921,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4026,Z7308,(R u65 Z28 65)⟩,⟨(R Z808 u79 79),(R Z4830 u109 109),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1816 u115 115),(R Z5461 u102 102),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6224,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4300 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1049,Z4963,Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6628,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z454,Z4462,Z454,Z454⟩,⟨(R u84 Z1221 84),Z5209,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2236 u108 108),(R (R Z5686 u109 109) u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3503,Z6822,Z3503,Z3503⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4662,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u126 Z1545 126),(R Z5348 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2504 u110 110),Z5840,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3775,(R Z6980 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,(R (R Z7484 u108 108) u116 116),(R u1 Z45 1)⟩,⟨Z859,(R Z4853 u102 102),Z859,Z859⟩,⟨Z1832,Z5496,Z1832,Z1832⟩,⟨(R Z2926 u116 116),Z6296,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4346,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,Z4984,Z1107,Z1107⟩,⟨Z2041,(R (R Z5600 u102 102) u109 109),Z2041,Z2041⟩,⟨Z3339,(R (R Z6696 u108 108) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z497,(R Z4518 u102 102),Z497,Z497⟩,⟨(R u121 Z1271 121),(R Z5236 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),(R (R Z5726 u102 102) u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3551,(R Z6867 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z680,(R Z4726 u127 127),Z680,Z680⟩,⟨(R u31 Z1579 31),(R (R Z5372 u102 102) u127 127),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨Z2596,Z5980,Z2596,Z2596⟩,⟨Z3826,(R Z7064 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4197 u93 93),Z7622,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z4881 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,(R (R Z5520 u93 93) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z6380,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4380 u93 93) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5005 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u102 102),(R Z5630 u109 109),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3385,Z6741,Z3385,Z3385⟩⟩,⟨⟨Z546,(R Z4547 u102 102),Z546,Z546⟩,⟨(R u31 Z1358 31),(R Z5277 u109 109),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2402,(R Z5750 u102 102),Z2402,Z2402⟩,⟨Z3613,Z6890,Z3613,Z3613⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4748,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u65 Z1689 65),(R Z5417 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u51 Z2669 51),Z6056,(R u51 Z2669 51),(R u51 Z2669 51)⟩,⟨Z3866,Z7185,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3996 u93 93),(R Z7276 u116 116),(R u1 Z16 1)⟩,⟨Z784,(R Z4809 u117 117),Z784,Z784⟩,⟨(R u106 Z1758 106),Z5445,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2828,Z6160,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4265,(R Z7823 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4945,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u46 Z1933 46),(R (R Z5555 u93 93) u117 117),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6492,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4426 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,Z5040,Z1202,Z1202⟩,⟨Z2196,(R (R Z5662 u102 102) u127 127),Z2196,Z2196⟩,⟨Z3447,Z6786,Z3447,Z3447⟩⟩,⟨⟨(R u92 Z580 92),(R Z4637 u109 109),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5321,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u46 Z2456 46),(R Z5821 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3703,Z6929,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4038,Z7337,(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z4838 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,(R Z5477 u117 117),Z1820,Z1820⟩,⟨Z2884,Z6240,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z303 7),(R Z4311 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4968 u93 93) u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),(R (R Z5581 u93 93) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3305 126),Z6644,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4468 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1227 84),(R Z5214 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2240 u108 108),Z5696,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3521,Z6832,Z3521,Z3521⟩⟩,⟨⟨Z652,Z4682,Z652,Z652⟩,⟨(R u31 Z1555 31),Z5354,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u57 Z2512 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3783,(R Z7020 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4078 u102 102),(R Z7510 u116 116),(R u65 Z65 65)⟩,⟨Z884,(R (R Z4858 u102 102) u127 127),Z884,Z884⟩,⟨Z1836,(R (R Z5505 u117 117) u127 127),Z1836,Z1836⟩,⟨(R Z2930 u116 116),Z6320,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4356 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1115,(R Z4990 u127 127),Z1115,Z1115⟩,⟨Z2052,(R Z5605 u102 102),Z2052,Z2052⟩,⟨Z3353,(R Z6712 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z517,(R (R Z4524 u102 102) u109 109),Z517,Z517⟩,⟨Z1288,(R Z5246 u127 127),Z1288,Z1288⟩,⟨(R u46 Z2299 46),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3568,(R Z6876 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z686,Z4734,Z686,Z686⟩,⟨(R u92 Z1643 92),(R Z5390 u109 109),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6008,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3830,Z7095,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R Z4211 u102 102),(R Z7641 u116 116),Z141⟩,⟨Z908,Z4887,Z908,Z908⟩,⟨Z1885,(R Z5525 u93 93),Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z6400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4392 u93 93) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5010 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u102 102),(R Z5639 u117 117),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3412,(R Z6746 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z551,(R Z4589 u109 109),Z551,Z551⟩,⟨(R u92 Z1375 92),(R Z5286 u109 109),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2412,(R Z5790 u109 109),Z2412,Z2412⟩,⟨Z3620,Z6896,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R Z4773 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5422 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z6080,Z2677,Z2677⟩,⟨Z3881,(R Z7200 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4006 u102 102),(R (R Z7288 u108 108) u116 116),(R u65 Z20 65)⟩,⟨Z799,(R (R Z4815 u93 93) u102 102),Z799,Z799⟩,⟨(R u51 Z1773 51),(R Z5450 u117 117),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 Z2837 51),Z6180,(R u51 Z2837 51),(R u51 Z2837 51)⟩⟩,⟨⟨Z268,(R Z4270 u102 102),(R Z7829 u108 108),Z268⟩,⟨(R (R u84 Z1019 84) u116 116),Z4953,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),(R (R Z5560 u93 93) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3195 126),Z6516,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4438 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z5046 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,Z5677,Z2207,Z2207⟩,⟨Z3472,Z6799,Z3472,Z3472⟩⟩,⟨⟨(R Z594 u108 108),(R Z4644 u109 109),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u92 Z1443 92),(R (R Z5329 u93 93) u102 102),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2472,(R Z5826 u109 109),Z2472,Z2472⟩,⟨Z3742,Z6939,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4048 u127 127),Z7420,(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z4843,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R (R Z5484 u109 109) u117 117),Z1824,Z1824⟩,⟨(R (R Z2899 u54 54) u64 64),Z6264,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4322,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R Z4973 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R Z6660 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z479 106),(R Z4482 u109 109),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u57 Z1239 57),(R Z5222 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2249,(R Z5706 u127 127),Z2249,Z2249⟩,⟨Z3530,Z6856,Z3530,Z3530⟩⟩,⟨⟨Z657,(R Z4690 u127 127),Z657,Z657⟩,⟨(R u31 Z1559 31),Z5361,(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨(R u121 Z2542 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3800,Z7038,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4094,(R (R Z7562 u108 108) u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),(R Z4872 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1845,(R (R Z5510 u93 93) u102 102),Z1845,Z1845⟩,⟨(R u57 Z2946 57),(R Z6336 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4364,Z334,Z334⟩,⟨Z1121,Z4995,Z1121,Z1121⟩,⟨Z2061,Z5619,Z2061,Z2061⟩,⟨Z3372,Z6724,Z3372,Z3372⟩⟩,⟨⟨Z523,(R Z4531 u102 102),Z523,Z523⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5257 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5736 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3589,(R Z6881 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z695,Z4738,Z695,Z695⟩,⟨(R u92 Z1650 92),(R Z5395 u109 109),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u51 Z2620 51),(R Z6024 u116 116),(R u51 Z2620 51),(R u51 Z2620 51)⟩,⟨Z3854,Z7152,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4224 u109 109),(R (R Z7683 u108 108) u116 116),(R Z164 u20 20)⟩,⟨Z917,(R (R Z4900 u117 117) u127 127),Z917,Z917⟩,⟨Z1895,(R Z5530 u93 93),Z1895,Z1895⟩,⟨(R u57 (R u51 Z3020 51) 57),Z6428,(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4400 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5025 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5648 u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3422,Z6751,Z3422,Z3422⟩⟩,⟨⟨Z559,Z4595,Z559,Z559⟩,⟨(R Z1393 u95 95),(R Z5299 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2418,(R Z5798 u117 117),Z2418,Z2418⟩,⟨Z3644,Z6900,Z3644,Z3644⟩⟩,⟨⟨Z758,Z4786,Z758,Z758⟩,⟨Z1706,(R (R Z5427 u93 93) u117 117),Z1706,Z1706⟩,⟨Z2735,(R Z6096 u116 116),Z2735,Z2735⟩,⟨Z3895,(R Z7223 u108 108),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4018 u109 109),Z7295,(R u65 Z24 65)⟩,⟨Z804,(R (R Z4825 u93 93) u127 127),Z804,Z804⟩,⟨Z1796,(R (R Z5456 u102 102) u109 109),Z1796,Z1796⟩,⟨Z2849,Z6208,Z2849,Z2849⟩⟩,⟨⟨Z287,(R Z4284 u109 109),(R (R Z7844 u108 108) u116 116),Z287⟩,⟨Z1038,(R Z4958 u109 109),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),Z6532,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,(R Z4454 u117 117),Z440,Z440⟩,⟨(R u84 Z1215 84),(R Z5197 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2214,(R Z5681 u109 109),Z2214,Z2214⟩,⟨Z3491,(R Z6814 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z620,(R (R Z4648 u109 109) u127 127),Z620,Z620⟩,⟨(R u126 Z1539 126),Z5340,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2500,(R Z5835 u109 109),Z2500,Z2500⟩,⟨Z3755,Z6959,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4064,(R Z7470 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z4848 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,Z5488,Z1828,Z1828⟩,⟨Z2914,(R Z6280 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z316 7),(R Z4338 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4979,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2024,Z5592,Z2024,Z2024⟩,⟨Z3326,Z6680,Z3326,Z3326⟩⟩,⟨⟨(R u106 Z485 106),Z4502,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1250 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2259,(R (R Z5721 u102 102) u117 117),Z2259,Z2259⟩,⟨Z3546,Z6863,Z3546,Z3546⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4719 u117 117) u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u31 Z1566 31),(R Z5366 u102 102),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5964,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3806,Z7054,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4119 u127 127),(R Z7614 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,(R Z4876 u109 109),Z899,Z899⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5515 u93 93),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2955 121),Z6352,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4372 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1126,Z5000,Z1126,Z1126⟩,⟨Z2074,(R Z5625 u109 109),Z2074,Z2074⟩,⟨Z3378,(R Z6729 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z541 u79 79),(R Z4542 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1339 u122 122),(R Z5262 u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5741 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3595,Z6886,Z3595,Z3595⟩⟩,⟨⟨(R Z703 u110 110),(R Z4743 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),Z5405,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u51 Z2635 51),Z6040,(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3861,(R Z7167 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R Z4249 u127 127),(R Z7799 u108 108),Z194⟩,⟨(R u84 Z945 84),Z4928,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5535 u93 93) u102 102),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3030 57),Z6448,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4408 u93 93) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5030 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R Z5652 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3428,Z6761,Z3428,Z3428⟩⟩,⟨⟨(R Z569 u28 28),(R Z4618 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1426 92),(R (R Z5309 u117 117) u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2427,(R Z5806 u127 127),Z2427,Z2427⟩,⟨Z3656,Z6917,Z3656,Z3656⟩⟩,⟨⟨Z771,Z4796,Z771,Z771⟩,⟨Z1724,Z5431,Z1724,Z1724⟩,⟨(R (R Z2744 u54 54) u61 61),Z6112,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3974,Z7232,Z3974,Z3974⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32344 ok32344)
