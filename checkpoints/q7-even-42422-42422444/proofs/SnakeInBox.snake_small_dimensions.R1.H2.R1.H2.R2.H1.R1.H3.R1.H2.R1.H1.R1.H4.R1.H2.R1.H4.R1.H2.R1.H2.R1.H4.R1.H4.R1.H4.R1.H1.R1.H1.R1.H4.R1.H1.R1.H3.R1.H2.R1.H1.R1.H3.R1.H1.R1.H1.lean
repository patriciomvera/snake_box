import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39580 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 8560199052099731406856) (lf 90117)) (node (lf 10805829787) (lf 139648178307096) (lf 10805829787) (lf 10805829787)) (node (lf 12953460897) (lf 139650191573046) (lf 12953460897) (lf 12953460897)) (node (lf 1603338648727093284) (lf 1103509461182251016) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 684626317392527492) (lf 774702708119928856) (lf 7969849205141493235732) (lf 684626317392527492)) (node (lf 11611185315) (lf 112160655638556) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 139652607492186) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 1130507970409906202) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 100064618414134) (lf 8560145024297365651492) (lf 12013707411)) (node (lf 3288703013) (lf 8412526040109193527340) (lf 3288703013) (lf 3288703013)) (node (lf 48933972369429) (lf 9371981922920320254016) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114800375) (lf 1130534359763107882) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573015638421438472) (lf 1117009265149542484) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 65424633159703) (lf 12080463924) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956382669815962) (lf 1080980466318524500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 6124985639985762959368) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3440993) (lf 7969660049559096819724) (lf 1597573)) (node (lf 10625756950164884652056) (lf 7822338305145354944536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 97926090784102505085681668) (lf 9371954895824997842998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427854647335) (lf 1130500272888872972) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293082253) (lf 1080947482513244184) (lf 7969714098252183502870) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 8486367050803601473564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 16643981418) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762097385646) (lf 137999447277600) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801187861) (lf 15301640203) (lf 7231979454286396899370) (lf 46732801187861)) (node (lf 12819226795) (lf 131952938975276) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 1117012562409111624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 1130522266477199422) (lf 2089211) (lf 2089211))) (node (node (lf 14563942553) (lf 1144046255808168048) (lf 14563942553) (lf 14563942553)) (node (lf 1499317) (lf 1026919677798449204) (lf 1499317) (lf 1499317)) (node (lf 12913288357932668928030) (lf 1117015860944126048) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244321) (lf 8191029983444245594120) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 7231979437793722482700) (lf 4630585349)) (node (lf 123708011454617) (lf 9150611964845915668504) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630151028807) (lf 139650862661696) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243941) (lf 1103478675661520916) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 1116978478823964700) (lf 720660607472500762) (lf 1187975)) (node (lf 1450151) (lf 8486421093999130017820) (lf 1450151) (lf 1450151)) (node (lf 7449731143) (lf 8043699256020504772672) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 137999715713060) (lf 974899) (lf 974899))) (node (node (lf 6641530511650192507012) (lf 105562444988480) (lf 8560262132181328658494) (lf 6641530511650192507012)) (node (lf 16174686383) (lf 7822338316140471222316) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 1117024657037197384) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 138003608223814) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 94568200896536) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 532509) (lf 8486457135990288580660) (lf 532509) (lf 532509)) (node (lf 9371954918371161129118) (lf 1117024657037197418) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178801) (lf 8560009900915381501960) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 7969687075554907602964) (lf 13221798021)) (node (lf 11476983971) (lf 8043591149838238384156) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 13691076684) (lf 7047028805) (lf 7047028805)) (node (lf 16712016103) (lf 1130500273559961622) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456909) (lf 864790093830291508) (lf 855771894828744736) (lf 11879456909)) (node (lf 1400875) (lf 8855446047466539712540) (lf 1400875) (lf 1400875)) (node (lf 1513271053890732104) (lf 981890278997311552) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 2056371) (lf 1130525563401519142) (lf 2056371) (lf 2056371))) (node (node (lf 12282175639) (lf 125353654517832) (lf 8781695125257353756746) (lf 12282175639)) (node (lf 12148170915) (lf 1080958476085968940) (lf 12148170915) (lf 12148170915)) (node (lf 123709622493337) (lf 1035940071595622476) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260681) (lf 1130534363923857512) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 8855247886883911794712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551833759) (lf 9150611980239078457396) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 1103475376321282056) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 855758700689211400) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3490133) (lf 8781695088973470040072) (lf 548871)) (node (lf 10671579287) (lf 8412580072309605793816) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 8486367065097252634678) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 1130484879725854732) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 614411) (lf 10201686040) (lf 7969876226739257507860) (lf 614411)) (node (lf 125905692565667) (lf 125354795368476) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 136354475212896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503584177088541540430) (lf 1130514567479771162) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 14161207443) (lf 1035927979182309430) (lf 8560262117887677497380) (lf 14161207443)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522515988) (lf 954875276826345544) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2089207) (lf 138000521019440) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929289) (lf 1026943869403299936) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388647) (lf 864790089333997620) (lf 12282388647) (lf 12282388647)) (node (lf 14832853149) (lf 8412724223781565628506) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 666607516339306504) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3391845) (lf 675616914617319436) (lf 1597575)) (node (lf 88521357631641) (lf 8412670144302153367576) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182403) (lf 1144014369366818870) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777123) (lf 1130514566540247052) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479093893) (lf 810733704162213916) (lf 747680006213517334) (lf 112710479093893)) (node (lf 1324114369164140550) (lf 9371810766343270563868) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 120960038027404) (lf 139654620758136) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856913457) (lf 1130525562998865952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190675) (lf 868359) (lf 8560145030894435418160) (lf 99516071190675)) (node (lf 16040583343) (lf 7527136367765052981292) (lf 16040583343) (lf 16040583343)) (node (lf 16577716441) (lf 1080987063388209224) (lf 16577716441) (lf 16577716441)) (node (lf 16779215068) (lf 1130534361105285182) (lf 16779215068) (lf 16779215068))) (node (node (lf 50029725442067) (lf 85772107743256) (lf 50029725442067) (lf 50029725442067)) (node (lf 2039991) (lf 1116991671688036404) (lf 2039991) (lf 2039991)) (node (lf 140202833862875) (lf 8855473108646722584676) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 693629114103578632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 972854491232124940) (lf 2483200005)) (node (lf 8265006124671624773784) (lf 6715389547731715719196) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027736546106405347334) (lf 15033172040) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129454243913) (lf 134700107087892) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302667) (lf 864785695783780396) (lf 747682205236772890) (lf 1302667)) (node (lf 1908903) (lf 8265096193911231774748) (lf 1908903) (lf 1908903)) (node (lf 16040845519) (lf 8855355995265201438784) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 1103509463061299236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822230220957683957892) (lf 981890277923356679) (lf 1044942872669372484) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 8265096202707324796972) (lf 16174686381) (lf 16174686381)) (node (lf 66526426865689) (lf 954875278302806092) (lf 66526426865689) (lf 66526426865689)) (node (lf 3285391) (lf 138004682096710) (lf 3285391) (lf 3285391))) (node (node (lf 2214830107) (lf 8264916047727113371672) (lf 2214830107) (lf 2214830107)) (node (lf 1564735) (lf 8412697181293080428596) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 1130480481410842632) (lf 6510288929) (lf 6510288929)) (node (lf 3309873) (lf 7231862342004387381256) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3408255) (lf 720657308937617428) (lf 319495)) (node (lf 15235113123) (lf 8855247889082935050268) (lf 15235113123) (lf 15235113123)) (node (lf 7047159881) (lf 123159530176596) (lf 7047159881) (lf 7047159881)) (node (lf 16712081641) (lf 1130514567211335702) (lf 16712081641) (lf 16712081641))) (node (node (lf 792721505079361672) (lf 954862086377865268) (lf 7969876233336327274528) (lf 792721505079361672)) (node (lf 1342130965958639626) (lf 8855464061865049227292) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5704933395) (lf 8486511185782886891584) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 1130534359494672422) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 136348502523976) (lf 1253401) (lf 1253401)) (node (lf 819754100241744018) (lf 7084369478396991160372) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558297154224275530) (lf 9150666036628746534988) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 5903588682303826657288) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489035404) (lf 7084369463003828371480) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1144019871287591070) (lf 9150666023434607001652) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504023779) (lf 1103486371437723656) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 8781505937789120135176) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 6051198665889813790732) (lf 286739)) (node (lf 14966579351) (lf 918817891968155672) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1026920777310076982) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1103469879031496716) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 918817895927611416) (lf 1044916484390305812) (lf 1663115)) (node (lf 15369347237) (lf 136349911810076) (lf 15369347237) (lf 15369347237)) (node (lf 981897982089117834) (lf 131956697071716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203907735759) (lf 1130534358689366042) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 1138760) (lf 7969849215037097885734) (lf 1220629)) (node (lf 96768634470540) (lf 11543314476) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311307530389) (lf 1008922871206674504) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023607) (lf 1130525564072607792) (lf 2023607) (lf 2023607))) (node (node (lf 14563877015) (lf 1117015861950873696) (lf 14563877015) (lf 14563877015)) (node (lf 12282290327) (lf 8412580087702768582708) (lf 12282290327) (lf 12282290327)) (node (lf 14832804045) (lf 8855473103149164445786) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 8559955857719852957704) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3359079) (lf 7969687071156861091852) (lf 1335443)) (node (lf 123708011454623) (lf 9150539907251877609496) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 116561118134336) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 1130534357749841932) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7526974222789667537028) (lf 864776899690758172) (lf 8560145016600784257046) (lf 7526974222789667537028)) (node (lf 12282355879) (lf 1026906483658915868) (lf 12282355879) (lf 12282355879)) (node (lf 647243) (lf 1008911876090298432) (lf 647243) (lf 647243)) (node (lf 132507192074417) (lf 1103473179177041956) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516339658901) (lf 16107233392) (lf 999895880608301104) (lf 99516339658901)) (node (lf 167130062790700) (lf 9150449846254446313516) (lf 167130062790700) (lf 167130062790700)) (node (lf 135254830153938) (lf 1117018059967332424) (lf 135254830153938) (lf 135254830153938)) (node (lf 1720444884563640382) (lf 1130525565414785092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10404368998033204142090) (lf 8264843990133075312664) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2039989) (lf 8265060178308352278580) (lf 2039989) (lf 2039989)) (node (lf 15101321375) (lf 1144039658134257764) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 6125039683181291503624) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 7231799298206673846292) (lf 10000343173)) (node (lf 1335331) (lf 8855211860285916020764) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 16107044936) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 1103509461987557396) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433735) (lf 1026915282369413164) (lf 8560172040397571784730) (lf 1433735)) (node (lf 1351817) (lf 9150539909450900865052) (lf 1351817) (lf 1351817)) (node (lf 7583948873) (lf 8486457142587358347328) (lf 7583948873) (lf 7583948873)) (node (lf 2007251) (lf 1130500274633703462) (lf 2007251) (lf 2007251))) (node (node (lf 30238650343447) (lf 105562445267008) (lf 8560289157077627813956) (lf 30238650343447)) (node (lf 12953460881) (lf 981879283881033772) (lf 12953460881) (lf 12953460881)) (node (lf 66526426767385) (lf 981896876067078220) (lf 66526426767385) (lf 66526426767385)) (node (lf 3350935) (lf 1130534361910591562) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 6715425574329711493144) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432179870104207390) (lf 9371927873127721943092) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 123710025179297) (lf 1130485978969063432) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359031) (lf 747672309632122888) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 8560009907512451268628) (lf 1368199)) (node (lf 55528894275619) (lf 7084369465202851627036) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 136353669906516) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098538) (lf 1130531059885998102) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3422724115) (lf 1026919680415924276) (lf 1044923081460072480) (lf 3422724115)) (node (lf 94569476931722) (lf 8855473069064303984668) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 9371954901322555981888) (lf 14295916691) (lf 14295916691)) (node (lf 2007221) (lf 1130511270018580522) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 1008918475777507404) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 105565196386356) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350219) (lf 8855446078252865290324) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 7231754255613330292744) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 105563317338136) (lf 4228128799) (lf 4228128799)) (node (lf 4362592305) (lf 116560447045686) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 134699301781512) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 8191237149027105013768) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7010429357724455305228) (lf 1106053)) (node (lf 53328528777241) (lf 83569997840408) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 981884781439172662) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 1130494775330652172) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887797112474035109892) (lf 1008889888475185176) (lf 5903651740395191353366) (lf 9887797112474035109892)) (node (lf 99517413499013) (lf 7822284264148849655836) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 131956831289446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788341966) (lf 1130500274231050272) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 46731190542357) (lf 14228217940) (lf 972868784883286054) (lf 46731190542357)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1080980466318344264) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161176) (lf 1130511271360757822) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307280490633) (lf 1080990363735162982) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642742935) (lf 9371810779537410097204) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 9372026973210245202010) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 7010438362724686807048) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3359083) (lf 7969714092754625363980) (lf 1089541)) (node (lf 106113677893777) (lf 8855446045267516456984) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276495052932) (lf 126456722931776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108013067185963174) (lf 1103472078591655956) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 253959) (lf 954848892238331932) (lf 999881586957139990) (lf 253959)) (node (lf 11879637157) (lf 1116978477548503068) (lf 11879637157) (lf 11879637157)) (node (lf 5302214727) (lf 1080969471201968192) (lf 5302214727) (lf 5302214727)) (node (lf 132507124957360) (lf 1130500274499485732) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 99516339626117) (lf 16644137080) (lf 8560172060188781084734) (lf 99516339626117)) (node (lf 11879702701) (lf 1035922479140896812) (lf 11879702701) (lf 11879702701)) (node (lf 135254830153878) (lf 1117019159478976584) (lf 135254830153878) (lf 135254830153878)) (node (lf 1148555360443678910) (lf 138002265882694) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 711654513434574986) (lf 8855139800492854706200) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 2039961) (lf 9150503893848021368884) (lf 2039961) (lf 2039961)) (node (lf 17114587355) (lf 1144040757645885542) (lf 17114587355) (lf 17114587355)) (node (lf 3162411) (lf 720650711867850760) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 5903651739295679725588) (lf 11074117765)) (node (lf 11208532131) (lf 7084360458003596869660) (lf 11208532131) (lf 11208532131)) (node (lf 4899528713) (lf 119860458373196) (lf 4899528713) (lf 4899528713)) (node (lf 136904835916005) (lf 1130491477466808342) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 1080958477897957420) (lf 747685503771656224) (lf 1695919)) (node (lf 1908913) (lf 9150566931048665137180) (lf 1908913) (lf 1908913)) (node (lf 7584096329) (lf 9371900858127027437632) (lf 7584096329) (lf 7584096329)) (node (lf 2023635) (lf 134701315047462) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856673923078) (lf 116557292929096) (lf 1044953867785797702) (lf 10256632915856673923078)) (node (lf 8855301943827497320592) (lf 9371972904725949218860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950553) (lf 8486529206778466173004) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 1103509466953613406) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 7822230218754297856024) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117047) (lf 9150593965840568942644) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958095008) (lf 1103472077786349576) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277119) (lf 765686708141637640) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205143286557491204) (lf 123154362793995) (lf 7969741118750436147220) (lf 9740205143286557491204)) (node (lf 10773348927599370608674) (lf 8486322014807327686684) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 58829979607107) (lf 126458467762266) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574827) (lf 1130493676758532122) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3422773267) (lf 1080962875944468532) (lf 765702101304426532) (lf 3422773267)) (node (lf 3288703019) (lf 9150666010240467468316) (lf 3288703019) (lf 3288703019)) (node (lf 14698569923) (lf 9150611986836148224064) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 1130522265135022122) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 1117004866834595916) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098977826827436180) (lf 119858847760436) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 9371972926716181774420) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 5534689829625983565832) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 126456051843126) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731139018789) (lf 1103500665089097736) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 972852292208869384) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 8191327221019652587528) (lf 155653)) (node (lf 10805829783) (lf 864774696171208728) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 864791188845625398) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108474425541) (lf 1130531058946473992) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 106507) (lf 810731504870522904) (lf 8560145015501272629268) (lf 106507)) (node (lf 12148056227) (lf 116558702215196) (lf 12148056227) (lf 12148056227)) (node (lf 113813212455107) (lf 125359358771296) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324303) (lf 1130511268944838682) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 1008906381149601846) (lf 8781505953182282924068) (lf 14161191059)) (node (lf 26941055082509) (lf 8855247897879028072492) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 1080969471202246720) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 1130507971886301232) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929301) (lf 1026940571136852058) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578646) (lf 131953475846196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 1144030862041235540) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 6493920521460625080328) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138823) (lf 3490145) (lf 8191020978444014092300) (lf 1138823)) (node (lf 10625756967207516225564) (lf 8412634115505134338072) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 97926681079912863791333380) (lf 8486529194683838267446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1130507969470382092) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479126669) (lf 1116976279532273688) (lf 8191075027137100775446) (lf 112710479126669)) (node (lf 1368103) (lf 864776897476165660) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 17046683754) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712428351662) (lf 1103492970118201376) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83418980732527781374738436) (lf 15301959780) (lf 7453367404769078444074) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 136350985551916) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 1144034160575987784) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 1130525565012131902) (lf 2056411) (lf 2056411))) (node (node (lf 14563877001) (lf 6346382606463792283672) (lf 14563877001) (lf 14563877001)) (node (lf 1581239) (lf 1035926877187407924) (lf 1581239) (lf 1581239)) (node (lf 12913288357382577569822) (lf 9150666047623862812768) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277089) (lf 8559964864919107715080) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 7969849200743446724620) (lf 1409392645)) (node (lf 123708011454609) (lf 9371972893730832941080) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027628456416746422278) (lf 13690830920) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 1130500273425743892) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 810742500255236140) (lf 7453205266386399789082) (lf 1302673)) (node (lf 11879637129) (lf 918820093004709916) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 8265060184905422045248) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091))) (node (node (lf 7822122132367603810436) (lf 954868679756480519) (lf 8781695118660283990078) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 8043699245025388494892) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332377) (lf 1144046255204073544) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 134705744511046) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 7084324427007554584600) (lf 1286173) (lf 1286173)) (node (lf 434221) (lf 8855392017465150701620) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 1144050653250650218) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 8781370829800298774536) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3416479) (lf 6125039689778361270292) (lf 1105927)) (node (lf 12013854883) (lf 8264952078723155656732) (lf 12013854883) (lf 12013854883)) (node (lf 4899512329) (lf 131955086458956) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803301) (lf 1130507970141470742) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715081) (lf 98965106786356) (lf 7969849211738563002400) (lf 10805715081)) (node (lf 1342096881098178570) (lf 9150593952646429409308) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1728595) (lf 8855419045659984740416) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1103509463195516966) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 126452897726536) (lf 8781695132953935151192) (lf 12282159251)) (node (lf 12148170899) (lf 1144008871808679980) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454554264) (lf 9371981929517390020684) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293449) (lf 5460866824533992112136) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084564) (lf 9150395792063801491480) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 864796144030826654) (lf 9371972909123995729972) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 1130496974085505032) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7969849198544423469064) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 5534689831825006821388) (lf 155659)) (node (lf 12819095707) (lf 864774698452910104) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 8855301946572114755638) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867797004484) (lf 1130485979237498892) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1155211) (lf 864774700399067160) (lf 909808493555925012) (lf 1155211)) (node (lf 125906229436579) (lf 126454307012636) (lf 125906229436579) (lf 125906229436579)) (node (lf 927853687049044106) (lf 139653010145376) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140203907735783) (lf 1130522264061280282) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 12885426187) (lf 8781623046772594769956) (lf 12013756563)) (node (lf 97318390243469) (lf 7084369473998944649260) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544182333624451366932) (lf 981896874993221704) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114783927) (lf 1130514568956166192) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780631) (lf 1026943869671735392) (lf 10805780631) (lf 10805780631)) (node (lf 12282388631) (lf 7527136372163099492404) (lf 12282388631) (lf 12282388631)) (node (lf 15101305045) (lf 8486511200076538052698) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 7453151213295266594824) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3424613) (lf 7010456379322219577356) (lf 1204363)) (node (lf 106113677910173) (lf 8486457120597125791768) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377247941) (lf 9372026953419035902006) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643239) (lf 1130522263121756172) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552835717) (lf 10469212171) (lf 792716002487304214) (lf 112711552835717)) (node (lf 10847144912192639614982) (lf 918820090991411228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990904631520952460) (lf 918839882200711232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210993) (lf 1103509462792863776) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339626131) (lf 1106026) (lf 882802288686039088) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 7822284272944942678060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967054487) (lf 1117015860944044104) (lf 14967054487) (lf 14967054487)) (node (lf 2089087) (lf 134703328313412) (lf 2089087) (lf 2089087))) (node (node (lf 50029859659795) (lf 7084252369413516525592) (lf 50029859659795) (lf 50029859659795)) (node (lf 1581237) (lf 1144013269854912564) (lf 1581237) (lf 1581237)) (node (lf 123710025195679) (lf 9150621013826612281444) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260709) (lf 7969687068957837836296) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 8560262104693537964044) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 94568469331996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106338197510) (lf 15301640264) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755017) (lf 137998641971220) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433739) (lf 94567328710700) (lf 8560081968405024210970) (lf 1433739)) (node (lf 15637733513) (lf 8412670146501176623132) (lf 15637733513) (lf 15637733513)) (node (lf 130856783569098) (lf 9371864829330008408128) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023669) (lf 1130531060825522212) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309060) (lf 1008911878707740736) (lf 8560199085085080240196) (lf 7822230220957885309060)) (node (lf 106114751766673) (lf 8855392013067104190508) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769417) (lf 9150539935839179931724) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 1130525565817438282) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 8855211858086892765208) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211743) (lf 8486484157588052852788) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457315872) (lf 1103463281693196296) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391797) (lf 738665110377365512) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3441023) (lf 7453205263087864905748) (lf 581639)) (node (lf 8338730055520019054755) (lf 9150395794262824747036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286921) (lf 125358553464916) (lf 5973286921) (lf 5973286921)) (node (lf 1117024664621465828) (lf 1103500666028621846) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1204243) (lf 981883684142137396) (lf 8560172043696106668064) (lf 1204243)) (node (lf 783720904639398026) (lf 9150611967044938924060) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745107) (lf 1008911876761583680) (lf 1745107) (lf 1745107)) (node (lf 2040053) (lf 1103478677137915946) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 136348770959432) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 819754093060210740) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 9372026965513663807564) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 6051162634893771505672) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 819738699897421848) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 105565330604086) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789635) (lf 1130507969201946632) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 882780298453483528) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 6124985642184786214924) (lf 548883)) (node (lf 14966841503) (lf 954846689523990552) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1035927976699035702) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867796758692) (lf 1130491476795719692) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1155085) (lf 954846692946640920) (lf 7969903248337021779988) (lf 1155085)) (node (lf 12148056197) (lf 139648446742556) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 136354743648356) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 1130493677161185312) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29138736029715) (lf 13690830859) (lf 8560145025396877279270) (lf 29138736029715)) (node (lf 95119165653132) (lf 112161729380396) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510599237829) (lf 1026937269984591944) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 1103509463866605616) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1144037459715145824) (lf 88520954912905) (lf 88520954912905)) (node (lf 16577388711) (lf 8486367063997741006900) (lf 16577388711) (lf 16577388711)) (node (lf 14832803997) (lf 9371981937213971415130) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 8781316786604770230280) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3408231) (lf 7010483400919983849484) (lf 1597587)) (node (lf 88521223381137) (lf 9371900836136794882072) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026937276964839618) (lf 119859653066816) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365787996386) (lf 1130485979774369812) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 7527046280383705464964) (lf 85771235688476) (lf 882787995034877974) (lf 7527046280383705464964)) (node (lf 15503581351) (lf 1035913683047874588) (lf 15503581351) (lf 15503581351)) (node (lf 647239) (lf 1026926274868215872) (lf 647239) (lf 647239)) (node (lf 16175186152) (lf 1103475378200330276) (lf 16175186152) (lf 16175186152))) (node (node (lf 117108525703317) (lf 16107044875) (lf 8560262124484747264048) (lf 117108525703317)) (node (lf 167133284016172) (lf 9371810775139363586092) (lf 167133284016172) (lf 167133284016172)) (node (lf 122060287918230) (lf 1144039658134208584) (lf 122060287918230) (lf 122060287918230)) (node (lf 1720444884563509310) (lf 1103509465208782916) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10404368998033136959498) (lf 8412417942723020161048) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581209) (lf 8412634130898297126964) (lf 1581209) (lf 1581209)) (node (lf 140202833862863) (lf 9150666049822886068324) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 6493974564656153624584) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 675621312663830548) (lf 11074084997)) (node (lf 2617548835) (lf 9150359765465805717532) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 16643981384) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1130531059751780372) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695879) (lf 1035922481624170540) (lf 909811792090808346) (lf 1695879)) (node (lf 1908901) (lf 9371900838335818137628) (lf 1908901) (lf 1908901)) (node (lf 6510190665) (lf 954868681233039424) (lf 6510190665) (lf 6510190665)) (node (lf 2007219) (lf 1130507971215212582) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 1116998270033264704) (lf 8781695121958818873412) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 9150593961442522431532) (lf 16174817457) (lf 16174817457)) (node (lf 15101272277) (lf 8412724216084984234060) (lf 15101272277) (lf 15101272277)) (node (lf 3482023) (lf 1103509466550960216) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682651) (lf 98966247473176) (lf 121506840682651) (lf 121506840682651)) (node (lf 1432213955031851038) (lf 8412724202890844700724) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 123709890961569) (lf 1130488177992351752) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522871) (lf 7453232278088559411208) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 100064618266635) (lf 738671707447132180) (lf 1122313)) (node (lf 29140078338053) (lf 819740898920677404) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979623499) (lf 139652204838996) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 1130534358420930582) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812127763) (lf 1035926877187244039) (lf 8560199065293870940192) (lf 1812127763)) (node (lf 95668988559498) (lf 9150620974244193681436) (lf 95668988559498) (lf 95668988559498)) (node (lf 1794259) (lf 8486529200181396406336) (lf 1794259) (lf 1794259)) (node (lf 2023543) (lf 138000118366250) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233367) (lf 1026932874555457612) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170917) (lf 12080185396) (lf 12148170917) (lf 12148170917)) (node (lf 122610379350171) (lf 9150593983432754987092) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 630578719320277000) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 10201137176) (lf 6375612447) (lf 6375612447)) (node (lf 4362592289) (lf 119858981978166) (lf 4362592289) (lf 4362592289)) (node (lf 1035953273856082082) (lf 137997836664840) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 8560172030501967134728) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 7231790286609372577804) (lf 1138821)) (node (lf 53330676293661) (lf 1080947480969412632) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 9371927874227233570870) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 1103475376589717516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270128132100) (lf 1008889888743620632) (lf 693636810684973078) (lf 9887797121270128132100)) (node (lf 125906229502117) (lf 8043645193033766928412) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167947789) (lf 136354877866086) (lf 5167947789) (lf 5167947789)) (node (lf 1144046262788341934) (lf 1130507970812559392) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 29138736029701) (lf 14630469643) (lf 999890383050162214) (lf 29138736029701)) (node (lf 12819243183) (lf 125355869110316) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 1117009263874179144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307046488) (lf 134702925660222) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14563877013) (lf 1117019160754192486) (lf 14563877013) (lf 14563877013)) (node (lf 135802505322663) (lf 918833285130944564) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451407) (lf 1026943867457142880) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326235) (lf 7231799291609604079624) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3391851) (lf 7231862344203410636812) (lf 872488965)) (node (lf 123705863938193) (lf 9150593950447406153752) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 12885770304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365787996326) (lf 1130493676355878932) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 647199) (lf 1008892087498440732) (lf 1044917583901933590) (lf 647199)) (node (lf 1368229) (lf 7822338307344378200092) (lf 1368229) (lf 1368229)) (node (lf 6375989323) (lf 1116998268757803072) (lf 6375989323) (lf 6375989323)) (node (lf 16175136944) (lf 1130507971080994852) (lf 16175136944) (lf 16175136944))) (node (node (lf 117108525670533) (lf 17046683659) (lf 972881979022819390) (lf 117108525670533)) (node (lf 106114751783085) (lf 1080958476085690412) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254830104726) (lf 1144040757645852744) (lf 135254830104726) (lf 135254830104726)) (node (lf 1148555360443547838) (lf 134704670638150) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8043492070650799079562) (lf 9150287705672744402968) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1116998272919437464) (lf 9371864822732938641460) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 14967070879) (lf 9150666050922397696102) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 7453205256490795139080) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 7010456383720266088468) (lf 13221601413)) (node (lf 11476967587) (lf 810733699665920028) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 123158993305676) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257893) (lf 1130493676490096662) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842271574581133446) (lf 1116987274916986924) (lf 765699902281170976) (lf 7600842271574581133446)) (node (lf 15637815433) (lf 8412724189696705167388) (lf 15637815433) (lf 15637815433)) (node (lf 1513262256589733960) (lf 8265123235300205346880) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 2023603) (lf 137999849930790) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856606773254) (lf 119855827861576) (lf 1071975465952673862) (lf 10256632915856606773254)) (node (lf 1466419) (lf 1035922479409578028) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 8855464088253328293964) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 1130531064717836382) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682645) (lf 8264952076524132401176) (lf 121506840682645) (lf 121506840682645)) (node (lf 140200686117039) (lf 9371954894725486215220) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709958062240) (lf 1130493675550572552) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309887) (lf 7231916385199915925512) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1188989884648439812) (lf 131950455947275) (lf 792714902975676436) (lf 1188989884648439812)) (node (lf 10773348923200854310916) (lf 8855256896282189807644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 14630600794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929871) (lf 1130494776270176282) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5570256915) (lf 1116991672963498036) (lf 7231979450987862016036) (lf 5570256915)) (node (lf 26941055131661) (lf 9372026939125384740892) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 9371972915721065496640) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 1130525563669954602) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233353) (lf 1008922873824018516) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1035944469642133588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 5682263782215928414216) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 10201415704) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 12214681654) (lf 12953575601) (lf 12953575601)) (node (lf 1603338648727339076) (lf 1130522262853320712) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211601) (lf 999873890375745544) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 8560262102494514708488) (lf 286725)) (node (lf 12819112095) (lf 7822284261949826400280) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 7822284278442500816950) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 1130534357481406472) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 221195) (lf 810731505138958360) (lf 882786895523250196) (lf 221195)) (node (lf 15369281699) (lf 119857237147676) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 15033253984) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291535) (lf 134700509741082) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 1026920777309929483) (lf 7969876235535350530084) (lf 10403111059)) (node (lf 97318390292645) (lf 9150395803058917769260) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1144019866924957760) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040055) (lf 1103489672657010736) (lf 2040055) (lf 2040055))) (node (node (lf 84122774184073) (lf 1080983766396960858) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 136351522422836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 9150666041026793046100) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 7010429355525432049672) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3514795) (lf 8559955859918876213260) (lf 1204359)) (node (lf 10625756967207516225560) (lf 918817893981454360) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 117111747289283) (lf 9371972910223507357750) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 134699570216972) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 1143997877296545816) (lf 8560009908611962896406) (lf 112711552868493)) (node (lf 1324087979878400006) (lf 8855301932278463594524) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 120960038027460) (lf 136355548954736) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974385) (lf 1130514567882424352) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371454885892) (lf 15435874315) (lf 855780690921766960) (lf 83418980840616371454885892)) (node (lf 12819226791) (lf 139649520484396) (lf 12819226791) (lf 12819226791)) (node (lf 14967054547) (lf 1026943867054456904) (lf 14967054547) (lf 14967054547)) (node (lf 2056413) (lf 1103509464806129726) (lf 2056413) (lf 2056413))) (node (node (lf 7969714099905612644488) (lf 6641530511643681980440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953510041) (lf 98963160629300) (lf 12953510041) (lf 12953510041)) (node (lf 15101321435) (lf 9372063005305799114848) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 5903651732698609958920) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 8560145011103226118156) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 9150666008041444212760) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 98531217785703672605851654) (lf 14227767368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1130507970007253012) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433745) (lf 11543085067) (lf 7969714100451206758426) (lf 1433745)) (node (lf 15637815463) (lf 8855355975473992138780) (lf 15637815463) (lf 15637815463)) (node (lf 14966972619) (lf 8412634137495366893632) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 1103500666968145956) (lf 811059) (lf 811059))) (node (node (lf 7822230220957885309074) (lf 954868679756480523) (lf 972885277557702724) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 918828889097732140) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 8265096220299510841420) (lf 66526426865737) (lf 66526426865737)) (node (lf 3219847) (lf 138004279394374) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 774702703623634968) (lf 18143888236565) (lf 18143888236565)) (node (lf 434205) (lf 9150539922645040398388) (lf 434205) (lf 434205)) (node (lf 6510338137) (lf 9372063014101892137072) (lf 6510338137) (lf 6510338137)) (node (lf 3244337) (lf 6125057697579801018376) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3359103) (lf 7010483405318030360596) (lf 73735)) (node (lf 15235080355) (lf 8412526031313100505116) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 136353133035596) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145189) (lf 134700241305622) (lf 16175145189) (lf 16175145189))) (node (node (lf 11879456905) (lf 98965375221812) (lf 8560145022098342395936) (lf 11879456905)) (node (lf 10994736873683535806474) (lf 8486529180390187106332) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107603027) (lf 9371927879724791709760) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1130531060959739942) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 126453166161992) (lf 12282224791) (lf 12282224791)) (node (lf 12282388643) (lf 9150666019036560490540) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1080976068272013388) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 5534653800828964536328) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084556) (lf 9371756720948718764056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1144019871287656622) (lf 8855473082258443518004) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7181492323) (lf 1103478674856214536) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 8191210127429340741640) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 5682263784414951669772) (lf 286731)) (node (lf 14966579355) (lf 9150449835259330035736) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 918834384642572342) (lf 6644359235) (lf 6644359235)) (node (lf 1099005867797004452) (lf 1103466580496564236) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1269899) (lf 83571943997464) (lf 972858889278636052) (lf 1269899)) (node (lf 12148121765) (lf 10469851164) (lf 12148121765) (lf 12148121765)) (node (lf 981897982156300426) (lf 126459138850916) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507192058063) (lf 1130525562596212762) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161240211) (lf 12886040640) (lf 792724798580326438) (lf 14161240211)) (node (lf 792728653582860428) (lf 9371765739143089799212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 1117004865827602504) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023655) (lf 1103500667773452336) (lf 2023655) (lf 2023655))) (node (node (lf 10268893321) (lf 1035951068658057312) (lf 10268893321) (lf 10268893321)) (node (lf 12819292327) (lf 7822284277342989189172) (lf 12819292327) (lf 12819292327)) (node (lf 15101305037) (lf 9371972930014716657754) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 7969660047360073564168) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3457381) (lf 693631313126834188) (lf 1335435)) (node (lf 123705863954589) (lf 954846691000483864) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 12885491776) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 1130525561656688652) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552966797) (lf 10470121500) (lf 855766397270605846) (lf 112711552966797)) (node (lf 12282290339) (lf 954848888547246108) (lf 12282290339) (lf 12282290339)) (node (lf 120960037978252) (lf 954868679756546112) (lf 120960037978252) (lf 120960037978252)) (node (lf 7584161841) (lf 1130531060557086752) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108525670547) (lf 868363) (lf 7969876242132420296752) (lf 117108525670547)) (node (lf 1450033) (lf 8412580083304722071596) (lf 1450033) (lf 1450033)) (node (lf 16577667223) (lf 1035953265466703944) (lf 16577667223) (lf 16577667223)) (node (lf 69826438225983) (lf 138001863196740) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404098780955983101962) (lf 702645109585575960) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953493657) (lf 7822338320538517733428) (lf 12953493657) (lf 12953493657)) (node (lf 15101321423) (lf 9371981942711529554020) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 8559982879317617229832) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 8781695091172493295628) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 7084324429206577840156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4899528773) (lf 15435874376) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 1130514567077117972) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695883) (lf 918828891043889196) (lf 882790194058133530) (lf 1695883)) (node (lf 1450149) (lf 8486457122796149047324) (lf 1450149) (lf 1450149)) (node (lf 5302231113) (lf 8265096213702441074752) (lf 5302231113) (lf 5302231113)) (node (lf 2056437) (lf 1130534359360454692) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 1026926277485690944) (lf 8560262135479863541828) (lf 1237015)) (node (lf 132504104607917) (lf 9150539918246993887276) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287234073) (lf 9371900864724097204300) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 1103509465611436106) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 9150359763266782461976) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 8855419039062914973748) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212121) (lf 1130484879457419272) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473717) (lf 6272640657369000624136) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3473791) (lf 7969714097152671875092) (lf 1122439)) (node (lf 1351717) (lf 9371756723147742019612) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 14227947604) (lf 7047028745) (lf 7047028745)) (node (lf 61030076604459) (lf 1130525562327777302) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675923) (lf 1008905281637974068) (lf 972865486348402720) (lf 1543675923)) (node (lf 783720904639398026) (lf 9371972895929856196636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 8855446067257749012544) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 1130500274902138922) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 139647037456456) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187621) (lf 8412535051706494795828) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224209946) (lf 8412724220483030745172) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293453) (lf 6124949611188743929864) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 7822239225953552613400) (lf 2214846491) (lf 2214846491)) (node (lf 1144019320927797406) (lf 12214403126) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789603) (lf 1103489669972656136) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 7453367386077380771848) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 6272559594774731063308) (lf 548899)) (node (lf 1318945) (lf 1008889885857742872) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1080963973643829302) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103472078054785036) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 954846693215076376) (lf 8560199058696801173524) (lf 42334217805837)) (node (lf 15369412773) (lf 864776895194464284) (lf 15369412773) (lf 15369412773)) (node (lf 5167996997) (lf 139653278580836) (lf 5167996997) (lf 5167996997)) (node (lf 140203773452495) (lf 1130494776672829472) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004465171) (lf 13691347020) (lf 882796791127900198) (lf 29139004465171)) (node (lf 96768634421388) (lf 116559775957036) (lf 96768634421388) (lf 96768634421388)) (node (lf 121510599237781) (lf 1035944469373550664) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693419988264484952) (lf 1130531061630828592) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10805780629) (lf 1080989264223535204) (lf 10805780629) (lf 10805780629)) (node (lf 105015642841255) (lf 8855301945472603127860) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832738461) (lf 1080983764853407834) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 5903633718300100444168) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3457383) (lf 720652910891106316) (lf 1597603)) (node (lf 106113677893785) (lf 9371927857734559154200) (lf 106113677893785) (lf 106113677893785)) (node (lf 954875284410613892) (lf 123158187999296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 1130488178797658132) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980976582794) (lf 954848888546885639) (lf 909809593067552790) (lf 7527046286980976582794)) (node (lf 15503646887) (lf 85769021095964) (lf 15503646887) (lf 15503646887)) (node (lf 778319) (lf 1035933474257174592) (lf 778319) (lf 778319)) (node (lf 132507124957360) (lf 1130496975964553252) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 99516071190661) (lf 16107266160) (lf 882809985267433534) (lf 99516071190661)) (node (lf 1369155863667154988) (lf 954857684640268332) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1108007568621060246) (lf 126450951569480) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 140203773386943) (lf 1130534361507938372) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407194837147) (lf 8486204919017992585240) (lf 120407194837147) (lf 120407194837147)) (node (lf 2040001) (lf 8486421107193269551156) (lf 2040001) (lf 2040001)) (node (lf 140202833862815) (lf 9372026978707803340900) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 7010483398720960593928) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 7969669061156398088212) (lf 13221568645)) (node (lf 2885984291) (lf 6715425576528734748700) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 17046683720) (lf 5973286983) (lf 5973286983)) (node (lf 13282160193960349040712) (lf 1130534358286712852) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1433759) (lf 94567328989228) (lf 972862187813519386) (lf 1433759)) (node (lf 15637717129) (lf 8412697168098940895260) (lf 15637717129) (lf 15637717129)) (node (lf 7583932489) (lf 8855392024062220468288) (lf 7583932489) (lf 7583932489)) (node (lf 2056439) (lf 1103489671985922086) (lf 2056439) (lf 2056439))) (node (node (lf 10256524826167014998022) (lf 1144019866924613643) (lf 999910174259494982) (lf 10256524826167014998022)) (node (lf 16174686353) (lf 9371954890327439704108) (lf 16174686353) (lf 16174686353)) (node (lf 16711885013) (lf 8486511192379956658252) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 1130531064315183192) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 7084360455804573614104) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719620923899934) (lf 8486511179185817124916) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 123709958095064) (lf 1103469878763061256) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162431) (lf 7969741112153366380552) (lf 3162431) (lf 3162431)))) (node (node (node (lf 40133852209157) (lf 9060286475) (lf 7969732111551181389844) (lf 40133852209157)) (node (lf 55528894341157) (lf 7822239228152575868956) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174300739) (lf 123159932829786) (lf 58829174300739) (lf 58829174300739)) (node (lf 1957999) (lf 1103469879971020826) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 98965375500340) (lf 8560262115688654241824) (lf 3422740499)) (node (lf 1417261) (lf 1080949679992946716) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 1026926275271098432) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 1130514568553513002) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346057) (lf 1035940071326973959) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170901) (lf 112162266251316) (lf 12148170901) (lf 12148170901)) (node (lf 122610245066907) (lf 8855464092651374805076) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 7969624018563054534664) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 116558433779736) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 123157516910646) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 1103492968507588616) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 8781532959386884407304) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 666609715362562060) (lf 1204357)) (node (lf 53330676293657) (lf 1116976278525247512) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042054213) (lf 1008906379203444790) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 1130496974353940492) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017453136196747268) (lf 1026904286984699928) (lf 6125039690877872898070) (lf 81000834017453136196747268)) (node (lf 125905692565637) (lf 8265006121918684200988) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 139653412798566) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317645164718) (lf 1130511269347491872) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46730922074117) (lf 14630871130) (lf 1044926379994955814) (lf 46730922074117)) (node (lf 16040468655) (lf 126455380754476) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 1144030862041055304) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712016089) (lf 138001460543550) (lf 16712016089) (lf 16712016089))) (node (node (lf 10805780617) (lf 1144040757645852683) (lf 10805780617) (lf 10805780617)) (node (lf 9076653868811560468630) (lf 954862082686779444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 9150612004428334268512) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 675614715594063880) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 747674508655378444) (lf 1409359877)) (node (lf 123708011454621) (lf 9371954879332323426328) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276964839556) (lf 131954281152576) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1108016365720846502) (lf 1130494775867523092) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1216014782356865030) (lf 1035913685531148316) (lf 8560289131788860375062) (lf 1216014782356865030)) (node (lf 11208532105) (lf 8043699236229295472668) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 1144019866924679232) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1103489671851704356) (lf 974947) (lf 974947))) (node (node (lf 117110136348821) (lf 17046790270) (lf 1044939574134489150) (lf 117110136348821)) (node (lf 132503030849709) (lf 1116987273641525292) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 131948912394312) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 138003205521478) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 981871590655615114) (lf 9371648634557661675544) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 532533) (lf 8265096207105371308084) (lf 532533) (lf 532533)) (node (lf 17114587343) (lf 9372026979807314968678) (lf 17114587343) (lf 17114587343)) (node (lf 3244331) (lf 7969714090555602108424) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 693635711173345300) (lf 11074183301)) (node (lf 12013838499) (lf 7527082315773431414812) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 125358016593996) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 1130494776001740822) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731940489) (lf 12080021515) (lf 792721500045443104) (lf 9731940489)) (node (lf 1908873) (lf 8486511165991677591580) (lf 1908873) (lf 1908873)) (node (lf 1513271052682756168) (lf 8412697187890150195264) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 2056419) (lf 1103492970520854566) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 123154362794056) (lf 1044957166320730182) (lf 10268893331)) (node (lf 3691421747) (lf 8855473077860397006892) (lf 3691421747) (lf 3691421747)) (node (lf 16711884953) (lf 9150611993433217990732) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 1130534363252768862) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 8412526029114077249560) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200686117023) (lf 8486529193584326639668) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709823844512) (lf 1103473177297993736) (lf 123709823844512) (lf 123709823844512)) (node (lf 3350935) (lf 792708305905909768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989885655097350) (lf 702645113813434392) (lf 7969786154746709934100) (lf 1188989885655097350)) (node (lf 10773348927598900822020) (lf 105563585773596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 131956025983066) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574823) (lf 1130496975293464602) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 12214951990) (lf 855774093852000292) (lf 10134659219)) (node (lf 3020251173) (lf 98967589650476) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 1035933474525855808) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 1103509463463952426) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573015638421454868) (lf 1080980467862077524) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 30239992635415) (lf 125356405981236) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 8855473099850629562452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 5903624711100845686792) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 131951596797976) (lf 6375596055) (lf 6375596055)) (node (lf 12953575585) (lf 131953610063926) (lf 12953575585) (lf 12953575585)) (node (lf 1603338648727339044) (lf 1103503963624030216) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 1044909887320539144) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 8560289124092278980616) (lf 548869)) (node (lf 14966595743) (lf 8265006119719660945432) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8412580088802280210486) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1103463281961631756) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 819738704125280280) (lf 7453367392674450538516) (lf 352267)) (node (lf 99517413499043) (lf 123155772080156) (lf 99517413499043) (lf 99517413499043)) (node (lf 981897982156300482) (lf 131956428636256) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13503584177088541573198) (lf 137999044624410) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12013723795) (lf 1026920779927552054) (lf 972867685371658276) (lf 12013723795)) (node (lf 97318390292621) (lf 9371756731943835041836) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522516036) (lf 9372026958916594040896) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114783975) (lf 134701986136112) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 1144034160575987719) (lf 10268893333) (lf 10268893333)) (node (lf 12819292339) (lf 139650057355316) (lf 12819292339) (lf 12819292339)) (node (lf 14832853197) (lf 9372026969911710318676) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 7231790284410349322248) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3375461) (lf 8781316788803793485836) (lf 1335431)) (node (lf 10625756967207516209176) (lf 8265096191712208519192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 125907840311491) (lf 9371981917422762115126) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214755541699262988326) (lf 137998105100300) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 95118293049477) (lf 774704907143184412) (lf 738672806958759958) (lf 95118293049477)) (node (lf 1324114368157466630) (lf 9150449837458353291292) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 112713499443340) (lf 139654083887216) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211049) (lf 1103500666699710496) (lf 7584211049) (lf 7584211049))) (node (node (lf 86321931657363) (lf 15436177510) (lf 7969849220534656024624) (lf 86321931657363)) (node (lf 16040452263) (lf 864785691287486508) (lf 16040452263) (lf 16040452263)) (node (lf 14564352151) (lf 123152416637000) (lf 14564352151) (lf 14564352151)) (node (lf 2007261) (lf 1130531062570352702) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 6715317487938654404632) (lf 1269787) (lf 1269787)) (node (lf 1499289) (lf 1080962874132201524) (lf 1499289) (lf 1499289)) (node (lf 123710025195727) (lf 1035953265735155812) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 7231817306008113594376) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 7969876222341210996748) (lf 4630618117)) (node (lf 8264866511433774596240) (lf 6641602571436743295004) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027736542807803314182) (lf 14630469704) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642343) (lf 1103489670777962516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695889) (lf 11543863340) (lf 8191075029336124031002) (lf 1695889)) (node (lf 1368201) (lf 9150503880653881835548) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 918839884214009920) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 1130525563267301412) (lf 679987) (lf 679987))) (node (node (lf 7822230218758660702340) (lf 954868683447631936) (lf 999906875724578884) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 9371864818334892130348) (lf 11879686289) (lf 11879686289)) (node (lf 48933972287513) (lf 8486457149184428113996) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 134706147213382) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 7822194189957278826520) (lf 18143888236557) (lf 18143888236557)) (node (lf 368669) (lf 9371900851529957670964) (lf 368669) (lf 368669)) (node (lf 6510338081) (lf 1103458883646619656) (lf 6510338081) (lf 6510338081)) (node (lf 3260721) (lf 6272631650169745866760) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3383707) (lf 7231844334202947633172) (lf 188423)) (node (lf 12013887651) (lf 8486313007608072929308) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 139651667968076) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 137998776188950) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879587985) (lf 918833289358835764) (lf 882793492593016864) (lf 11879587985)) (node (lf 1342130966025822218) (lf 1026906484061798428) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 5704933443) (lf 8412724209487914467392) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 1103512761730449446) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 131950724382792) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1144026463994724428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 5682227753418909384712) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 100065759117336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1144019871287656606) (lf 9371981916323250487348) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6913024067) (lf 1130500272620437512) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 8560145008904202862600) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 5903624713299868942348) (lf 548875)) (node (lf 12819095703) (lf 9371810764144247308312) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 954863182198407222) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1130488178260787212) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1400971) (lf 83572212432920) (lf 999880487445512212) (lf 1400971)) (node (lf 11611185285) (lf 131951865233436) (lf 11611185285) (lf 11611185285)) (node (lf 981896882577490058) (lf 15301689444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192058031) (lf 1130531060154433562) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 1105992) (lf 855775193363628070) (lf 7748434236364146507923)) (node (lf 96768634470564) (lf 105564659515436) (lf 96768634470564) (lf 96768634470564)) (node (lf 1531272257522401300) (lf 1144026463994478664) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781943) (lf 1130522265537675312) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507017) (lf 1080987064931844192) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292311) (lf 8265006135112823734324) (lf 12819292311) (lf 12819292311)) (node (lf 15101304989) (lf 1035947768177016922) (lf 15101304989) (lf 15101304989)) (node (lf 3522841) (lf 8191020976244990836744) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3506533) (lf 7453178237092054122508) (lf 1597579)) (node (lf 123705863954585) (lf 8855392002071987912728) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311429) (lf 112163071557696) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 1103509461450686476) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 864776894657298439) (lf 7969849206241004863510) (lf 6346382602072256233604)) (node (lf 15503515811) (lf 1008892084880998428) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 981890277923422272) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138928) (lf 1130534359092019232) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136283283) (lf 1138794) (lf 972874282441424944) (lf 117110136283283)) (node (lf 62126769446957) (lf 8855301941074556616748) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967005335) (lf 1080989262411497544) (lf 14967005335) (lf 14967005335)) (node (lf 1720444884563640414) (lf 1130522266879852612) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590831888008332066826) (lf 7822122132363240767512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482905) (lf 8043699249423435006004) (lf 1482905) (lf 1482905)) (node (lf 17114603743) (lf 1080989262411546724) (lf 17114603743) (lf 17114603743)) (node (lf 3211559) (lf 6051252706886319079432) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 5682272796012252938260) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 774704902646890524) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 48933166964805) (lf 868424) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227529) (lf 1130522263658627092) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302663) (lf 1008900883591462956) (lf 7969876230037792391194) (lf 1302663)) (node (lf 11879620745) (lf 8855392004271011168284) (lf 11879620745) (lf 11879620745)) (node (lf 6510207049) (lf 8412670166292385923136) (lf 6510207049) (lf 6510207049)) (node (lf 2007267) (lf 1130496976098770982) (lf 2007267) (lf 2007267))) (node (node (lf 30238247673875) (lf 1035933476740448320) (lf 8781623064364780814404) (lf 30238247673875)) (node (lf 132503030833297) (lf 9371900847131911159852) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769369) (lf 8265123241897275113548) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326211) (lf 1130531063375659082) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397525) (lf 9371720692151699734552) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672799) (lf 9150566944242804670516) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025212065) (lf 1103464381204840456) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522869) (lf 7231871349203642138632) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3506559) (lf 8191075026037589147668) (lf 1237127)) (node (lf 29140078338083) (lf 100066027552796) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 131955623329876) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1103509462121775126) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812111379) (lf 1008905281906409524) (lf 999887084515278880) (lf 1812111379)) (node (lf 95669055742090) (lf 1035913683316555804) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916739) (lf 9150593972437638709312) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 1130507971483648042) (lf 2007253) (lf 2007253))) (node (node (lf 48929945346069) (lf 981896878281670732) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557072917) (lf 9371765743541136310324) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 1008922871877861460) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 6272523563778688778248) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 8264961083723387158552) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1130511267736879112) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 7969876220142187741192) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293535) (lf 6493920523659648335884) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 1026904284635660312) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 1144014369366540342) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 1130493675819008012) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9887652997285959254020) (lf 981868290710913048) (lf 8191327227616722354196) (lf 9887652997285959254020)) (node (lf 15369281669) (lf 7527136358968959959068) (lf 15369281669) (lf 15369281669)) (node (lf 5167996941) (lf 15435907174) (lf 5167996941) (lf 5167996941)) (node (lf 140203773452463) (lf 1130496975696117792) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 14227767307) (lf 909818389160575014) (lf 29139004497941)) (node (lf 11879702699) (lf 119858310889516) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 116555346772040) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161192) (lf 1130534360165761072) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10268876937) (lf 1117018061242564708) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841239) (lf 9150449850652492824628) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 1144034160576118874) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 6124994647185017716744) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7453205258689818394636) (lf 7158066364012550996100)) (node (lf 123705863938201) (lf 8412724187497681911832) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026932878448541828) (lf 125357211287616) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071984270166999206) (lf 1130491477332590612) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 253963) (lf 954848888546885643) (lf 972859988790263830) (lf 253963)) (node (lf 8486322024707295297670) (lf 1080949679992668188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 909391) (lf 105560230395968) (lf 909391) (lf 909391)) (node (lf 16175186096) (lf 1103478676735262756) (lf 16175186096) (lf 16175186096))) (node (node (lf 117110136316053) (lf 16643981323) (lf 7969876249829001691198) (lf 117110136316053)) (node (lf 167133284139057) (lf 1008900880974020652) (lf 167133284139057) (lf 167133284139057)) (node (lf 135254427451542) (lf 1080990361923141704) (lf 135254427451542) (lf 135254427451542)) (node (lf 1148555360443678942) (lf 134703730999366) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 120407060603027) (lf 702645111867277336) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688345) (lf 8855355988668131672116) (lf 16711688345) (lf 16711688345)) (node (lf 14967070927) (lf 1117019159479009382) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 7231844327605877866504) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 8559964871516177481748) (lf 10000375941)) (node (lf 2886000675) (lf 98966515908636) (lf 2886000675) (lf 2886000675)) (node (lf 7047028807) (lf 116561923440716) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 1130488178931875862) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695903) (lf 1080958476085461003) (lf 738678304516898848) (lf 1695903)) (node (lf 1450121) (lf 8855419025868775440412) (lf 1450121) (lf 1450121)) (node (lf 7584096333) (lf 9150539929242110165056) (lf 7584096333) (lf 7584096333)) (node (lf 2023651) (lf 1130511269750145062) (lf 2023651) (lf 2023651))) (node (node (lf 10256632912558071889926) (lf 112159514787912) (lf 999917870841004102) (lf 10256632912558071889926)) (node (lf 132504104607889) (lf 9150611975841031946284) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564368537) (lf 9150593979034708475980) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 1130534362850115672) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 810731500642664472) (lf 121506572230797) (lf 121506572230797)) (node (lf 1432213954964668446) (lf 8855446060660679245876) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1013431976714764448) (lf 1130491476527284232) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244351) (lf 8560036922513145774088) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1188963496369373188) (lf 112159246352395) (lf 747678906701889556) (lf 1188963496369373188)) (node (lf 10773132750418740527108) (lf 8412535038512355262492) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 125358956118106) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 1130491477735243802) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570224147) (lf 1080962874132037643) (lf 747687702794911780) (lf 5570224147)) (node (lf 26941055131685) (lf 1116978477548781596) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 8855464081656258527296) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 1103500667370799146) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 1080976069815566412) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148056213) (lf 116560312827956) (lf 12148056213) (lf 12148056213)) (node (lf 122610245001371) (lf 9150611997831264501844) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 8559919828922833928200) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 123155503644696) (lf 4228112411) (lf 4228112411)) (node (lf 4362477601) (lf 125356540198966) (lf 4362477601) (lf 4362477601)) (node (lf 55531981545509) (lf 1130514566271811592) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391821) (lf 909801896486158344) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 7453151215494289850380) (lf 1335429)) (node (lf 10625612834976808796184) (lf 1143997876692123672) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 55531042086981) (lf 9150593966940080570422) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1103478675124649996) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95117487743109) (lf 1035911486239457304) (lf 720658408449245206) (lf 95117487743109)) (node (lf 125906229436549) (lf 8412580074508629049372) (lf 125906229436549) (lf 125906229436549)) (node (lf 121509793849541) (lf 16107044970) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788145326) (lf 134700912394272) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 46732801155093) (lf 15033524320) (lf 8560262118987189125158) (lf 46732801155093)) (node (lf 11745452199) (lf 11543593004) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 1035947767908483144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 1130514569895690302) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 119307817394313) (lf 1117024658043895920) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953510069) (lf 1008905279020531764) (lf 12953510069) (lf 12953510069)) (node (lf 105785658228184424664121374) (lf 9371972933313251541088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 7969669054559328321544) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 8560081960708442816524) (lf 2483101701)) (node (lf 123705863905425) (lf 8855464059666025971736) (lf 123705863905425) (lf 123705863905425)) (node (lf 56629748359235) (lf 136352327729216) (lf 56629748359235) (lf 56629748359235)) (node (lf 1908841) (lf 1130496974890811412) (lf 1908841) (lf 1908841))) (node (node (lf 1187979) (lf 1080949681804935196) (lf 7010483408616565243930) (lf 1187979)) (node (lf 15637733541) (lf 8412634117704157593628) (lf 15637733541) (lf 15637733541)) (node (lf 6375989319) (lf 7822338327135587500096) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 134701180829732) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 105562176553024) (lf 1071961172301365310) (lf 117110136283269)) (node (lf 12953460911) (lf 1144008871808401452) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332425) (lf 139646433312840) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 134705073340486) (lf 3162371) (lf 3162371))) (node (node (lf 981870491076804746) (lf 6641602569237720039448) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 532525) (lf 8412670159695316156468) (lf 532525) (lf 532525)) (node (lf 17114587295) (lf 9372063008604333998182) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 8191075019440519381000) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 7453178241490100633620) (lf 13221666949)) (node (lf 15235063971) (lf 7822230220953321111580) (lf 15235063971) (lf 15235063971)) (node (lf 5973286981) (lf 126457528238156) (lf 5973286981) (lf 5973286981)) (node (lf 16175145191) (lf 1130496975025029142) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805715085) (lf 12080734260) (lf 8560081971703559094304) (lf 10805715085)) (node (lf 1044931881714614408) (lf 1008892085552283676) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1513271053890732108) (lf 8486484164185122619456) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 2056403) (lf 1130514568285077542) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 123154631229512) (lf 1071984262045827142) (lf 10671562903)) (node (lf 12282405043) (lf 9371981911925203976236) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930389) (lf 9371972922318135263308) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 1103512766159634536) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 8486313005409049673752) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551833775) (lf 8855464075059188760628) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 1130494775062216712) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7231979435594699227144) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10268778629) (lf 702645114081869848) (lf 855765297758978068) (lf 10268778629)) (node (lf 10773348927599370608644) (lf 10469572636) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 99740291233317385855918090) (lf 136354072559706) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574799) (lf 1130500273828397082) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 864791193073483830) (lf 7969849213937586257956) (lf 10403094675)) (node (lf 24741897609229) (lf 7084360466799689891884) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369477) (lf 8855473088855513284672) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798647) (lf 1130531061228175402) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573011789929414664) (lf 1117009264881107028) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307581975) (lf 126455917625396) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 9371981933915436531796) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 6051198663690790535176) (lf 3277077) (lf 3277077))) (node (node (lf 6375858207) (lf 136349643374616) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 136351656640566) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 1130525561388253192) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 1071931485487415304) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p39580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c48ff925524863abc041925706264984109820f04163d747398e9124c605c492e526380ce479c903923aa4c347fc92a925f86361c8492d525d859e381292dc3fb07d149664308792a4af38c48ff925524863abc903831b01060bd43918721060a0bcc7668031006a011491a8e91038e025c3b387410f22495c1f480d70426083c2488f5d1ce63d440798567035d495e8ff83fb24ab0c4418a808f06424942927d1ff0e4202fc06180c507d20d2c927831124a70c54928c25b05e5493e8ff80c30e4203141f4834b1e2e0fbc06380bf05ea1c8c05280df01ba12347578e051ea2481c032808923e1463e24987230e4212847a48f3500d612cc203844d24963d7426285c10b86463a926c85f0fcd492e259806b03f2492605e87730e8e491e3f58442a48b1e4c3fac8610ee100260d787930f2e1d143a487710fea02f4004847aa4870814390831b07fe0fa2920c067010e48ea917c723244f02340de51eba3d6071c0458e30a3ff4834780872123fe008c012806d0182033c06891db1c0a0fa491e8e9107f63abc8f5922f1e2d47fe9068f010e42489c91e8eaf23fe3c5c1fd83e506f60e3c1c68e731dd2019c12b82cd05ae0a947668e050f5a00fc0b8923f8e821d6c03b523d8e4208141fe83e8a3ff483478091ff05ee3b3417d8e3100b2022c91387231d5e481c1688e05245e070c05780c323ca06f41bd838f071a3a447398ee901e6095c915522f80ca481c043922f0426083c1058f5d1ce63a448f38171247703cc91cc0bd0ee648de3a3878502a948be043872107da0fa41c7838d07de39cc7748171245d48d610591daa44f47fc9068f01010e1c8406280cb01aa0c9418d8ee91e2e0bdc17d8ecd1c62016405781c3244e0f941f783fd1d5e48c4919c2d11c0948c6917816902ee05c472a8e7301fa059a917d20700d2087c3ce87a10f461d043a387490ede1d7c3e380bd00fa134419b5227818a032c9068f0123fe0c6c78b82f71d9a0bec7188059015e0c94774825706f60e3c73982d11c0a48b475781d103b2489a916c069054a1eb43a0875b240e48ac0b8800300ed48ae034817102a648a6152878710821eca913ce9101e607d40348e5505a238140b6803d2447054c03b92218f02485e42f875a8efb21843be520f87fa3aba8ffd20d23fe3c02906c08f241947fe90783ef2442485c8ff808724461c84912c38f07d9488e192831b1dd23c5c03491f0a41f483c910d21723fe1c84739922107d20c84780921da43a477607580f323b94886739806723fe0fbc910831b06423c5c780808723e1488690b8721243d469e04891a6a43f0e8c1f6521d80ce1c841f283e906f60c940ad8ee924371e2412b82a524331d343da52178dbe1b5490ac213041e14ea909c8691077218c41d52118f6a02f43a68776a41f1c841c783e4a3fb1c8c8fe520d86420bba8ffd2071d5e47fc74881f51ce6482e390838f24130ff41f251ffa40e3abc0f580b70e4602340de81cf0386074472a8e310086025c3b487450f86481c75781eb0e4247fc1f483ef07fe0cc478b520783d61c8c0f681ef1d2239cc902c08d23f902e605c920184ae0a928ffc1eb01721c8c39080cb01b20c9418d832123fe3ba478b8f011eba095c2e0920107ca0dec15287b30e921e1c9028e91038203ac08280ff1ce639540f781571d5e05bc2e88f56a40b07d4901c38f1ce5480605b83ef06621f043a087b905c547fe39181fd03f239cc74891fd820a07028fdc3ef23e147e619891f7817a47d63e091f390be1dba8f8c3310f821d043b780bd09663d228f7c74523db1dc405e51eb838607140e38e551c6247a602b80aea3cf12fc7a451e58e42478e06180c507d9211e28b81468ea71d4c42351e181ba02028efc6f50e6245c438a51dd9d22476e39191d9811a07028bac6f522e90f9e434873087cb0f9c06a83e4a3af1c8419486a301ae0fa23e9c3530d751d5e345873884cb1d5c3e9426384c6099437451d58a12474e40487190eab1d5442d47598eb221928e8c0a30959473e37a8732a39b214c3e5c8630f951d663ac88510e31472e37a8718a393097401b4805900a14228e3c6fd0e651f4643387d0a38b1bbc27585570b2604cc28e480590ae20123c6c7550f19470e400880b90ce202a8e0c23d0bb946fe201834386ae0d0c06d51bd806200cc2f942eb86420baa8ddc31f05d9208642a8857104146e600e8033086946de0c180fd028146d68d784571ff146ce3d6885f0f811f5642f87d4a3631c8439451af88d211547fe51a9a35214da0c9c06d01c6064c04051ad8fda46ae4208786a353081c38485c084bf0334069803684bb097412f86e8a34f131424851a58e0a1c7a8d1c71d0342158a8d0c0e304060624122519f8d661aec18e919d8992036a8cdc58d0951466625884dea32f038c036819f010146560ca83770295464e2c684ac849f0304067824a8493093c0618248a3231c84651518f8886463626d918b8fce1b6642f87f88a7314e436c8532a31337dc2b38dfea30f1bc414a8612a30b173c39451838df2153c38c51818b2a1ca28bfc26105d545f638b85fd22f7214c414c863105145e62c68728a2ef1bd431c863d0c7e19d48bac71722e71cc48b8c85122df219c432516d8df21c628b5cc3d07822a3a8b4c4ef09e200da8b3c67b01794596130831f056d355e26a84d91aad) (ReplayFast.packedGroup 6 0x6240c281e2a55b1c94027805103cd1d0601d874d00f60a9c3ad80150e821f9c22252ab897a130479c52738fe21d4605e87510ef11d363d687b50e821d343ad87ef24e54a7e00486d50dba18f48ee929f02ad4aa63a392a78ee602f2952c0bd0ede1dcc3a087470eb61fac939d27300f54a8e42787eaa5431ed440c87eea53f1adc94b529b80d201ac76d52978d56326294ac2a724bb0944179520ba4163aa2904c257054d47f67848f0f8c3e11f6204844a82af055c04591dd0e920024768806908fa03540f5820f0416081473f8085017a1dcc3a387b1252a3c5430c82a704a2095c1798eec88fb055c04580091da2477494d925d1dda498406c8f0f08fa4822787c25700d24a5c3a28e7f0e9201a43d887b50e8e1d343b987ef017a47f40fc8e991e1e3c4292ec7210642497294ec61f08894a6e04280871cfe3bb48ed8321253300c417952098e9201a439080bd0ee61d1c3d8929306f648241f683211dda095c15386191e2a4a5616982dd25294a4e03482a524020944776926b86420bca904c72106f6482223ec08b23fa49ac9338e9882af47743a480091da201a4391872124aa388490680831dda055c1f29299252602f41f680cb01b247f474c847d1cc249ac0fe922f1e2208f42e0447d84ae01a43a28e7f1e1207e430f8f1108fa0a9a8fec1ed03de39fc8fe8e60a533095c03487730e8e1ec494bc2a70c3e3c220abc00902ae4772949c08303d602f23a4c4c11e11064e028819282af3b4492a920d1dda095c034837b054a1ecc3a487870f621d1c3b98e21010612dc05e81eb02ae1d1473f81f903da3c4423e8e988e8b02348fe447d80d2020c25b87b10e8e1dcc05e81eb0f6a1d343f787af0e8a1fcc78784c51e163c243368497081211f2787c4b700d21c8c39085c10ba23c3c784845516a3187c224415783d60dec76880690e42398493583a7074607bc0fe91db07d23a6478880eb01fe0314721824d02ae17440b78f0e80131c84192800903d64972004d1dd16a20024192923d010e0c9439082bb071a0b1c1f283ed07de084c1079293252a49c47098e0b1c2e47fc6e452959d323ae46f391ff1cc149c604382fb24e14a4e261929189823d025a8c00924aa483419291dd0e420e345a883eca51f03ac07992351cf94a3603b800302a50cd619a80bca517025c19892898ed24a1e43087c280130aec0045285a4fe02f293dd27b01794a0e4278784a5031c846838d030d0233fa93fc78524fb213c3b9527b8eea49e68d58152866b1ddc19a92778e9a1f2293ac1f503f239b2939c007088949c68fc806700d6399a937c085010e39f2936c38d07d949ae73f81f51cc1495e04581d923d1493e42f8780a483022c0e181c5015e015c71d523b80ce48ea8ffc067007e05c48f9c07716c702f45b0d1f30eb50026192800900e21b7436a838d056e0b243194b518416083c10981eb1dda39f472f8efb010a019c26180bd0ede1d043e08721071a0f941f782c9066e1aa477f479790821e5a004c031246a00d400f8325011649a418791dd0e461c8415682af07ca47941f683ef016602bc06b81eb0426083c10284930386124416382c90d6a00245b08e611cb6395c7348e6d05ee19b42b38b5096c31c8403391ff0cda49045b18b610cfa2d6a920c66d097a1c8c92082f71cf23b1c76585670d523652920ce991cfe379c0b892408013002472f51ff810e3c2c7618f4b05ee130c8fc40099cfa3bec77a808501e6130c2b38008a3bb47fc92b808b23ba481c192924f061e49a613082f2a49f485c90352338c2a112a90bc72107f647ea903d1dd1d9a3ba4129806923fe0bd4390921703d6481c75792431e2e0c3c19083ed07d248c61bd83ef24c948b68d98330a42f3ba439092171e2e0c6c92d91ff24ae0c1c780808700d21c841098f5d23ce02f43b987470f6248041bd921d87f60f9290bd1dd1d9a3ba41299257011647fc17a832d061e0c841798031246a3a44042920f0642495c04582f3004e493c25791e701b6084c7ae520f80d21c8405e91f90ee60fbc3a383e50f620dec15251dda4ae47fc17a872106120c2c7808f17010e47740f58213041e3d7473991e700ce02f43b987470f62483c77491f924020fbc1bd83e4a41f47740f5925723fe0c24780808706163c5c1098f5d23ce083c7398067017a1dbc3a087c105ea0cc439083ef23f70e341f251dda4ae47fc1858f1706123c0404382f50e4247740e1922f1d2247ec19283ed07d20e641f78e7300ce07d48f851fba3ba070c9178e9124ae47fc1848f0123f63abc1fe920b1ce607d490e51fba4ae47fc1858f1705a238141848f011dd201a404382f50e42481c91691fb07c9480e90b87aca3bb480c0b4925724623abc9338e9124660dec1688e0500ca47fc1848f01241e1d043c087ad24023ba41cc8e7323ba07d40a9520fa40605a41688e0500ca48c4757875b00ee00f40ca8e54a40748cc1bd925723fe0b44702806524623abc1848f01249e1c8490783e9048a0c940ec8ee91caa480401e87ad0e821d6c03b816d2405483e918920ea4cf07449175233a4623abc3909208a46348cc92b91ff06123c0493083251dd203441858f17010e1c8491683e507de48c2916d25723fe0c24780825706f648b49015265866246cc152526390be1eb2930c72124bb0fb41d183e8a4af495c0649260a4af)) (q (ReplayFast.packedGroup 6 0x12f42488f1e85cb021c05e91f70ee21aa44308f270f760b2417282571da54b5e36a86df2582132429d52c18e424c2a95fcf031dde021c46a87230e4203642488f1f257e0c9c76992c104ae185417286990f761a9496b52bf9e063bbc0438f29065612f48fb92698d520b2479351918e8a398c0f780670e464ca41798309015a03641918ebb091a3ca478f8089097a47dc8ff86a91bd638d616e8f26985323541588f030e4608040e081bd24ce00c407f81c31c4639140418043012e1da43b3886110be1f0c3dc8c2905e60c8c19986ab1e5130a671180831dde0b9412b82551da60aec75d492f85e63bba158c74511aa1c8c36e86d50e420ac458f8c3b08060ed410081c1037a499c018823d06220c5417982bb05a60a4406c83230c6a1704391919118f632846428c8f192e16643218f5a8563235437086d5163e30741ce82b1264924ae9968e81125e24ac60ed327232124ae76586cd1cfe24ac73e926f183a39ec12b82e51c6a1ee2495c6cd185224aa497c92b0d9a3b2c1bd82b11cf624bc614c3231d2239fc35b8c198d56327a497c0691cfa49bc12b92bf240124ae9968e810d9a3b2c6148e7b125e24ac20183a3183130a646a9269183b4b6c58f492b9d961b3446a82a3125e0e8c1da83b312552356047808b0622235260cc7230e42080c10382311cae3a341bf8c291832166460e4e3590be1f04198492b8d9a4cb47408ecb163e24ac5fd8ca106fe395c0b3803105e639f418792c105a60a447478643191d24be73d80690d9a4cb47408ecb0e464cdc9998e77232231ec58f892f125a30ec1e68bfb26761ed43d883a1074e20644278b8113f61d2c3de82e71cfa0bcc01a825104b60c5406f824503b202b471a848f18c2046c0898e8908e2005a99dc06924020a9492e8e7ca66f4cb499b9333040639da99bce7b1d021b8436a8e57073a0dfc5fd53338d9a39fc9968e8126630fd461d532d8d9a4cc49878e7ea64b49a496dc2bb061d1b367658b1f06920d1419c8c9f18764b6c9928745193e464436686e10dba1b5416082cd05b20e743068bfb191e0f3479386410c72325a992d1910d9a1b7474083cd17f60b3416c83a91d1e1834650864d191d4b6e39083e90416490c73b931f25b60b5c912933313f53b2e7659324a64f0f345fd4ecb8d9a1b7416682d90c1a323c1df8c3b076a0eac1a98ca117023b2c64f5325a3221b3437086dd0daa4c949968745266e3c0c9938c3b079a2fec1ce83a105760b245c08eb90c1a09d4647532785ea4ca477687451cc23c0c1d1840317f60804993837f05763b4299bd33718760eac1e18b80a66f1d148c886e10daa0cbc64f9337079a2fec1ce82c90d754cde17a93290e8a24b44948e631dde4cbc17b82fb1da63aec711825705a24c841748deb1c8a1ef4991816d109e1d7c03b532d9cfe4c94740892f23220bd43918721266e031406a80d9265a39e417b83031cfa383c1788323003e3a44057872d1d1a170435b8c9f065e30ec99cc23d08054cb69928e811cfe4cdc49782f505764cb473d80d91d0239fc496892923221c8473e832b04ae0ba43de87bb109e21843d887c3240248241e68615066e1a9434c5337925a24bc494919105ea1c841778e7d05ee39e415d82d31cf63a3c12b82e90f7a1eec42788610f621f0c9009209079a185430c83371d224cd6352869aa64b0bd4906931f266239f496d923d244a4c944fd8e772667395c0b88dd2a6634c7c1059260a65f0aec1608ebb05ee3c0a994c08d26514cb612d82f0a657082c1f6532985e20bbc01880d523b53b2e13a864d1d954c9e170840124ce4b5471082ff1d714c9616b82d11cfe0bdc73c474584121d12990c08d0e464c82991c08d0e4600ec01e8e231c8a4c8607f81d5037d4c7e194931d8636055a92bc0df24ad4c6e0b8816d1c6e499c704486590ce21948e753199cfa19b47445189a312374a98bc72109921aec34f531581e61d1a989c18900a60202988c6dd0daa1c84351869f0cbe18e2947c0671df64a3c0fe815aa61f0cb4390815706524984986c0d726171a8c34f93098cbe1aea983c4bf1db54896390820f24494c1607f9234a3d3030c06491e89c7738ec0b58e5aa60301bc1079300a6070cb40ab5301871e059a97fc19d07fa038c12252d9a5b2395c0f68e58a4f307ac74b81ed03de39f43a28e5e8d0b49e403487750f6602f434282aaa5df217c3dc52d5a5de4b5470e520f811e0c8417782f305ea094490752fd87de0cda97dc2570c3e0aaa97cc0bd25ef49f490052f5909e1ec2979ce5f1c7e378c978c16d02a54bbe18182fb1d694bb63d092eb909e1d7a969c06925a54ba63368edea5cf05c410f474780ce1d1a971d2e325cb4abc64c52e38c32187c7a252e181ae0fb296fc4c11db54b763908cfd250219f468252db8e420ecc1d383e48e8f02f43b987470f0a056a96cc1ef03ea39da96bd28706654b5617b8e16a5a700f403b52d19dbe187c79c529f90c21da28fbd1f70665055e94f91dd02ae4b3e39086b70d56327c3408ca6a59b0dec90052cb9cf64b2630f8e86a58f45bc41352c580b202ba961c18525614b06043806904ae482495fc2e50f5e4af643087baa4fb49f43d852bb80d2482295cc6791b254ade3b7885f0ecd4ad602d80b2a5670c0c19952b18116013c05752af8e42327433c8c96830b01bc39292ad0102) (q (ReplayFast.packedGroup 6 0x497472f825707a60ba434193859ce64a3635193b50d3d49769c182111cae02141038e5901aa0324177934d05ea4e24705459b83d649749c287b08457130475041c983924e549d2822b06fe053437086d507920e7494680650b364e6c1bf939f25194e6e042872118024e8c5fd459b86fe166c94652c5a73a0aa2946d38303d6035c06a80c90e424e6c99d87b50f5a1ec440c885f109e1ddc3b187c10fae0f543968e910d3e1a9494683371cfd4a3606b872101aa1a7c9c181eb00ca1ac474784b508da02f4000807a8b371c8c2cd8bf284574e0c9468e8103923a6c9ca892f029a03549d893a7274a01949d5822b258a3ca49db93af26c14ede06b872101aa1a7c35186dd0daa4ed63588638a58b4e0c7408085125e05340f58065098649c49b092c525bb484415352c58c320b64793527180ca02f43b7877310be213c3e087b1066e0a9c35286770c2a4b72115d3831d02021449781eb018603540648065045610049b093af1e52130c8fc82f505de3bbc93882f71c464b1475d53af81ae035439086a30d3e185435282a7273b46cc19b528d81aa07249d29395270648f473b939d01ae035406480650e420fec74c93af1d5e1a8c34f86150d4a0cdc3e2884f0f620a9c904928ca7670bcc74b53af8cea055a9d2c1c9270603549d293b1275e3a0491e8e76a763081c1098e9aa75f03540e493a5274e0fbc9ca939d125e02140f580d701aa019439084b5017a1dcc42787b1054e18543518f290c3e3c729d6c3c1035d2136431884d0d914eae49780f303d601949d482a4a73b4e540e480d50e4248f41f2837b27394ea63da88190f12056a9d3cf23247a3aa29d2d395039205349c180650dc21b5439083c906fe0e7460e938f273602149cf8c01274707ac06b80d527460aa43da88190eee02f434193111eb94e8e06b80d50e42185434086a31eb94e7e1bf939ea743095c17a82e2a73f081c9cec0f303d601940ad878710821ecc9b6539b9d1a081c73b538f8b2e4e3a2cdc0f3010a07ac3908c010b361d1a9b3c7230e424d9c1e68c80a7331c8c619539583923a54103938e83930724109938f829a4dfa9a5c065271d07260f581c9271a07249c1934b02e207ac0328e7b1da64cf43c29385909e1f5c1e841c9a7064d2c9c28e7b03924e529cbd2eb0f894e569c18e7b02e207ac0328794a723071c3cac0f3010a1e529c2d38302e207ac032837f1d0203cc9c29237838648dc10f5385a7060dfc7408085029a07ac06180c900ca4e4c9ca8039007600fc0208e231d763c6405780b106160bd425093611e3e12c48fc534b87de4d2c9c89384a72b4e0c74080f302e207ac03280790eb6217c3c08154925f0354064825104ae24ba91bd2370f414e469c1872106f60f941bf8e8101e605c40f5806502aa1e0442f875b27224e4e22c8f1ca72305c403ec06500f94e161f7872126960dec1f28171270607ac0328e7b1da6021407983cd14024e140e18795835a48dc3ca5385a70639ec10a87250e422a4c0e2821b1c7a322c0cd85dca69705c49c181eb00ca4e1473d8085267a1e1c4208775269602f29c7c03f00ed4e2601d9388a697035c06a86dd0daa1c8496f93071dd23b8435182131da60fd4768934b0c714e360b89222a71718543515389838e025a9c3c6a31e2d4e160b881eb24454e0e10693818e8a4dfe36a86df0a754df603291f2a47f019491f537b87ea47e29bcc03b007a38649908e3ca6ef0fd419b523381ae035406780c90e463c7c2488f1d006a101491982b6a6eb0aec766537388a611129b8c5c709c14dbe06b80d50e4218b4351525d81aa032490082a524ba397a9b6c0d501924804152928da4ba3a5a911c065251a20643da82a500220014911528d80ca1d8c3c4928ca6d7130c8f3527da4fa0aa29b4cead0d623aba9b3c72317e54d9642087d8a47f48fc3b75363897e399a9b0cf0306fe39829afd2830f294d7660e8c3a8feb005c05e87f50e851efe40c87bea6b73ae47769251811e49429acc38f12554d5e77c852b1df54d5618e86a2860b096c182535389223c2a9a8c25b06214d3e07e93008fe31f743f8534d81160c1c177534b8e4212bc96f8ee9063a4d26358869ea56f4adc05e5245817a49140d646d9817a138436c876ea68f0c7435951fb8e4247ea9a2c08f23a90c16047830505e14d0e976821ea6831b7436a8638a67f019404b807925d61daa99ec0f302a54cde390820b06360fa2999c08705c54cb61de8b80a64f464405e5325862a0c4c98dc31705e54b6e1de8c3aa5af12d405e52bf80ca07bc10f8153243b4a0c3d041bd811a1c8c0de872523b603fc0f480930e8a4c6c71981771cb10c2e04580e106164b123a8c7510ffd4756130831f05e51d2e40c874a96c302f45b08078a32321043ba4ecb89ca15248ea47558eaa2022614c8210b9524ae390921c91ab1bd438b480d90c6203242ac85710a9200e3bb80bc8d9b3a043a28e6285cb218c40142b18e461c8476586cd265a2354495874505623c0c731806718523a6c0f7919101aa035c1068f2305ca3bbc179803504b6124475d8f1f011212ec8fb91ff0d4a37ac34f82dd1e521aa479342e58e42021c1728f290d3e1a948fb84bf1e390b9626182e4a3231d141588e6318523a6c0f780671e0623543928723038206f4018803301fe07a48c88eef257e4b5c79482e5095e) (ReplayFast.packedGroup 6 0x1e569558f4909723d423afc1c9268a1d7c0b8817b0f2a47ec3de82f712a947ee9ab8e5e8f2b3c8c1088e628ebf1a949c181c9268a49bc3af91fb0f2a00ec92082fb0f7a3a049c981c7267d49069c1821103924d140f580651cfa4e4472f475f80ca00fc03b875f109e1f14199937705ee3bba3cac1c9270607ac061806523f608449838e5b1cf2385c9208794a60f0afc0e451fb857e3b1a8fac68303913b963b780bc92ab07244aa821105763b1a4aac1710576396a3ebc00500f51ef61fa8b0e8b3707242cd84c323ce1a0e9b786ba8b371a949c181c9268a49bc0f580650b360aec05e91f70ede217c3e093771dde0bdc75d459b83924e0c9a2926f03d601948fd83ef23ea02f20e4d38303d6035c06a80650e42166c341820f04061ef434f86a5039239ec74a8ed31dc24c1c04280bd0ede217c3e087d726ee3b423ebc6830406072474a93831cf602140f580650b363b8498380bd0ede217c3fc80d70e4203543de869f0d4a1f5c77285c708da13820e4c0d50f7a1a0c101859b019201940e489551d524edc78883f5275e094412b82f31df5255606b80d50e421ef43518615270607ac06480650e4625547ab935b05e600d4128849125ba0224744535ba4de39f4964c25725b93d5e25f8e8692ab035c06a87210f7a1a8c30a8683040607ac032808512aa3d5c96e84bf1d413d5e06a80c904a2095c9d9495581ae035439087bd0d461b7436a89550c7e18e24aac0850392035c39080d50f7a1a7c35281eb00ca4edc7ab8955252302f41fa91f5a3ea0cda7abc0d5019212fc78483f5275e094412b82f31de525569c187bd2522021434182030cea035c39080d50d3e3d5c0f580650ea22552948ce7f0fae3a3a7abd3691d31255606b872101aa1ef434f86a5276e3c242e3892f88b213820e4c0d701aa1c843de86a30c2a1a0c107859b039207ac03286cd125e3c8c04284b525b91ef63418203041e166c9c181eb01ae035406480650e461ef47748e911d5e3ca47ae91e7010a02f43b7877310be213c3ad87a50f62255478082f305de00d4128825b05ea12447668f51007e4d2c2b392dd054a01ec13d817b0c2a0dec2fa86451eae4d9c7b0871d273219ac8f5c353080525569c18e91010a07ac03291e7017a1dc443087bb0f26035c06180c90e46095c17182f523d606b40d880130ace3d442488f49081e3cd4229924a8f7b166c3de8ee12522255477d825727063a3404281eb01ae03240328723017a1dc43b98861109e1eec3f582e90cda3d2c2488f41080a103c30f9271a6e63cc24aad3831d1a02140f580d701aa0324032872305e600d412884911e9612f496e861f1e811ef63418203041e07ac03287230e42130c96484030f7a255404280bd0ee6213c3f5936324e23a547698edf1da21cb49c25271a4e2083c101840301aa0324391872104a2094c49782f326b61cb474b8ef5270b0fd42b38ce4a4e3130c0f58065010a02f43ba8841102a1dcc42787b10ede217c3e0820f0406100c96e82a506f64e24396938524e23a942b39366a713130c0f580d501923c7c7778f030ace0bbc17a83330cfa168a9c2c72d24e20fd49c29366a4e3021426187230e42339493893858ace3c2a4aac683041e080c20184c3270607ac06a80c90e4239ec7408e771cfe39f439683f505e6255412892708f7b1a0c10782032592100c261938303d6021c3de8e7b1d0239dc73f825707ea49c2964c4c3270607ac06b80c900ca1c8c9c282b11cf64b249379319017a12443b992cb1d0e1014207884f1d061fac9b952c9a70607ac06a80c900ca0bcc9a682511c1e020c96492dca70b130c3418203041e07ac0328085017a1dcc3ba884f10821fac40a87bd26c64e1474d8ea50e5a159c2d15385898607ac0328085017a1dcc42787eb0f7a4d8c3ba8841102a1dbc42f87670d06083c06a80c9272a1cb49c285671dea0bbc9a682f5271238a29cac08501aa032477782ef269a0bd49c48e22a70b07ac2d1536381ae035406480650e46124401a8405081e0bcc7788ecf22ce3bca94ec61f2411459e30f93728f7b032406b87230d06083c10184c303d6019404280bd0eea21043ec87bd092210143b9884f0fd6459c74a8ea108b24a728b3c59b0d06080c39285d901921c8c06b820f098607ac0328085017a1dd442087d90f7a1234249876f10be1fe439091670e5a4d262e38c8aa2cf3c742e3845909b51ef60f587230f7a4d248b38f1ea6931cb41f983d28f7b1c8c8b38ea48d07166c0e4938303d6019472b8e5d1cda02143419363269239cc3de92dca69307249c18e570b3639b406b80d51cba4d8c341808503d6019439086a324bb185496e51678ace19b463d47d781ae035439093488b3707241088e5d0426398c1038e590daa035c06a86dd0e42166c1fa8e610fae4e12738c4b101791f5e1fa8e610d064e0c72b808503d601943eb87b510321ddc25b80bc8faf0a9c30c82d91ce1166e0e482111cba1a0c06b80d500ca1c842cd82a70c2a1a8c73987bd8c3e399a341c0d50192094412b82f31cbd166e03281c90422084c73193831cae3974103859b010a07ac06b80d50e421ed43d6881910be1ddc3e0868326c2100c19b8c3b0d4a459c34f8e728d0708440e493831cae021472e82131cc607ac03287b510321ddc05e87b1109e1f5c3de876d01ae035436e86d50e42)))) (q (q (ReplayFast.packedGroup 6 0x1dcc3ba8861109e21043dd87850f621f649ad807126d23c7c1f6800906f60e64921930712aa3a929b4cf510e421cb449e80db26d2039c9c4c6b71e164e1e3558ca6a6d31c9439085d926923a929adc1c90e423b7c9ad8f1f07da0dec798535b9dbe095c0fc80850e5a0b8c1df83d2a497019404791d505e63b7c12892d125b9132e0d584ca9e6301949004ec7858a3d3a0d5c723249606ac04884c7091a12447a08493080a103c798804108a6021403284b31d8e0ca479181f725553b1e25987210d3e1a8c352861509ba462c9ab42e78972398a0d5d24b1e9602140328721096206ac06c831d064e0ca41918f111dc23c8c77d825703ee4d6a0d5d24b0392019439081ab0d3e1a941738efb1d8e07dc93a81ed1e463aa41f683e924860dec1cc83ef1e223b849b1c33723664802763c7210d4618549258f4b1d8e3d04952c4b100ca1024952535780ca4a9622c844485cf1c8434f86a30392023c17782f3004e036c1a793088357492c7a580cd018e3d042048459254a3c8c0d58efb05ce489493a533fa4021eb43a692f990be18543e093570d350b9e390845924963d2c20484b1010a019476384450c2a1a6c35284b1017a1dbc3b8885f10c21fe43dd82e69d8f3d2c258808500ca49ca0d5c1c90e420fb41bd83e9010a01948ea82f31dc2094412d8ec7007e01ec3ad885f0e7e005c0d592f8a54b492c7a084590812031c06684b1010a019439081f7254a3bec05e876f0ee21dcc42f8861109e1fe43dd87eb088a185434d86a505cf13742498473092a125c1738f311c5a4ad617a92b4a54b0194179825b254a3b1a3dcc07b0eb6217c3dc92c185f20b8a925d2c1064e0c7406c80cb0ace07e404287230e424cfc9b1848d0922124c202840f26d2185434c86a503f2021403284b5249602f4796876f08c6217c9c2c7f909b94e0e229875ea6d307e40428065096a492c9648edaa6c701943908f0b1dbe12d412b935b817a4b743b7861510be1a643e086a505f20cca99fd2c1064607e499f522b83921c841f6837b0d7618b476f923d04ae48ac75252c183921c94391935b0122131c246849100524b029add35b26d2159c0fc808500ca1c8498380f3096a02f43b787710ee6217c430884f0eb61fe43c987bb0fd606b49c180cd018e3ce422c87d726c60b8a3dece2906220bec3de536980de0724392872326b64da404884c7091a1244960c0db081e4b0425653698ace07e404280650e4212d405e8773109e1fac9b493838d46185479c9375896a4dce032936f88b211229b4c0850ace07e403284b5017a1dcc42787eb0ee221843dd87930ede217c3fc875b019a031c79c84590fae0b8c9b181ad0026110a3ebc0650fad4d8e0e1872505ea4d8c05780b500b612929b1c4b50e4a1c842548e29012a319c2cc84daa6b7159c0fc808526b64d4c99fd33f1de54d6e25a932f1e714d5e3528336a583038496052f9810a12c49ab92f91df54d5e2588085011e0bbc90783451e214d4e047832305e600d439184c709214cfe25f8567010a1c8c99f932f80ca3bd40478323265d4cfe04884c7267b1244202924b810a1164925532f85e6116412d8ec3254b02f401f92a48ef31de405e53079cda159c73452bf858a1aca955c0bd254b1dbc42f875b00f549c60b681548b3701940b881548393166c16081c8a4d30ac498c8e90890319b424052418082114c03d4e9d8b8e1b62341d2eb0ff9166e0e4859b01ae03543908e9d0e921a0c78b4e9d8b363a7478451f58cda0ba41738011078e06b28f3c013002a06cc23c82e89d3b4e0c0e4934524de166c0f58065017a1dcc42787eb01ae03243918e9d1e2a11748f38445080a10249a951e781ae035439086150c2e4e1a74ec2c90391166e0e480d701aa1c842cd86838d061a7a731c45d0ebf0194952467fa4e611222cdc59b270607249a2926f03d60194004875f27623a6c7408f291e46080c8fa8e63017a03cc3b8867f10c2159c3c981b28ebf1d7c0e493450012166c9c1926f03d6019439091e723ea02f492087731d2e100c4278c4118761fac3368e9ca483081c2cd81c9268a1d7c8f3938324de07ac03280bd0ede217c3e092410e5a3bec15d92331d8d49069c181c9268a49bc0f58065017a1dd442087d90ebe0f4a8f3d38303924d1493781eb00ca3abc78082071eba479c05e876f10be1f049ba923385ee0cc23afc065270607242cd800907e21d7a74ed1f501ae032403287230e5a1a0491982071d4a12447508405081e11142298e9ca467035c06480650e463d2c2488f41080a103c93851f58456130c26082071e811d7e9a2926f03d64ec474d8e811e46080c25a8e63017a03cc3b888610f2619fc2b393ac8cff07ac25a80bd0ee6213c3f592330cf70dec3a3459b8392035c06a87210b361a7c004875f0cf60fd49348f288cf7166c0e480d70e42035434f8009042a100c3af91f5268a4e0c93781eb00ca47c49c181c9268a49bc0f5806523f21c8433d867f1a0947d61978c3b065e035c39080d50d3e07249a28c410cf23c0417b93748ebf08540e480d70e4203542cd869f0012100c3af91f5187947ee0b892bea3eb4d141fa932f1ddd1d7e0e480d70e4203542cd869f001208542018c3d07ea3ca425b938303924d1493781eb00ca47da2cdc21503924d142cd91f500121ad4201875f057e0c3a4aac1712679) (q (ReplayFast.packedGroup 6 0x1dcc42787eb1dea3b3c779934980ca3c3a997c61f08953bfe0d58eff1ea212c40fb808500ca02f43b9884f0fd63d24947c4092417116403284429dff07dc04281c90e461c8426485c10b864a3c9a283270d3e1a8c77992950d4a18b49058eff0fce117442f931d8ff21382947d295251d4afe1bf9222a52b12cc2588f38a51f13240fb808500ca1c8405e8773109e1fac3d8920b1de64a34191938aa51b019476d8ef3011e0c8c94a520b80ca4cbc8c7c40908b2110a3d6c72109921b7436a8471863a4a32195c0f3058b0dfc3a341ab83560cac2388f410f5a0b14791918f24ea07b4905518f9eba463c260808500ca095c5a8c61f25b90b1604281f71eba4a3c7a084c1058a3c44967875e858b4a3c7ae8f410982019405e876f10be1dcc42787eb16a21dc443087bb0ff24afc9ab8617058a3d6a95fc0910e46101400a848f05d2124c9c4867909b92d467ae8f41098201945a88ee08f5b06ac1958f5d08e23d042608091010a3bec8ea8ee10c3e1eb479181f7251e1d7c7a0528f88b23d02912c61f192d459e18b934c88e30cac7a5847122ce3c8a8c7cee1242e00228b3c1ab02ae3cd60e4925e92ab0c6c92d47ad810a07240328721011e4754190920d1dc20bcc1f683e905ea09441bd83ef054a1ed43d6881910be1ddc3e080bd066207b478892431d5111c60d5832b1eba12f4042806503ee02f43b888610f261eec238934523ea3bea238c1ab06563d7425e808503ee019405e877110c21eec77084711df619b412b82e888e30cac0d58f5d097a02140fb8065017a11c478884cb8d5602f43b7885f0f820fc61f8833688e3023c3b888610e861dbc42f8767065602140328317269a0bbc1798e2d05ea094401d83d7a6d2025c23881a98352005a195c1ab09960cac1eb8f2926d607e40428065017a1dbc3b9877710be213c40c87f90fd6210c79a80091e063c74343d2250d5625543434f3583564dac04281f909960cac1eb8f2900ca02f43b9884f0fd61dbc42f87f906321c94390938319464d244aac09100ca1c8c22c93730cee13742498443080a123a1ebc1f9010a0f5c18c936b00ca02f44aa87730e5a213c3f58f3487af4dac03280bd0ee6213c3f583d712aa1cb479ac72119464dac03286b7194e19dc355936f1e1125569b58065017a1dcc42787eb0ede217c3fc87211e923c5c91286b7194e1ab41648f6087af4dac03280bd0eee2064421872107ae1cb465189550cee4afc65349558d121a944aa43d7a6d6019405e877510821f643b9884f0fd61dbc42f87f90eb601c47a4922508b20f5c1bd8f350c2a0adc12c8ecd007e01ea79ac4590ebd0cae0d584cb231e4a3c19580910e460364248840f080a4dac0fc808500ca02f43b9884f0fd64c740d58f2900ca3c7476991671e310cae048872301b21244207840505c24dac0fc808500ca0f2419580bd0daa1b7431e87211e6a1cb464e8ca30cee0d046534f358ee6213c3f5936b00ca3d2479a929d88a6110a947d18f03564a3c9c3939126d602140fc8f2900ca02f43b9884f0f624a740ab8ed2a723055c78e538783564dac04281f9251e3ca403280bd0ee6213c3f5876f10be1fe436a84cb0dba18f43928721270632746518677270e4d2678e92431d4217649a4538788b2187c9b88ed324863a529c1c1c90e4248949add25b1e394aa692d8ed2a51f06ac265918f03f20214947872d0e42328c36a86dd0c7a327433b8ca725521ada99ec40f01c212b2954c72d0e42328c36a86dd0c7a327433b8ca705b21aca947cee904ae1b5439186dd0c7a02449b58065017a1dbc3b8877310be2184427875b0ff21eec3f582e3251e3c5c92082fb081e38c4250848ea51f3d249b5928f244b019422c9224a51f1c8464e861b05b23d82912c0910e46166422184db080a124c247518f83921b5439086df231e48949a28eef064a492e1f683990a7548960d5918f1e52132c048936b03f2021439192252496036419084911e3a3b4c207861f27063c62925d2250356463c79484cb0e4602441798035091e124c17782f50daa1b7431e936b03f2021403280bd0ede217c3b387f926d24d6c9a693870b32137c33e92ae9e5347747945225a31e06ac9b581f9010a0194777924b25524892925cef30996024439180d9267948963c281c90e420fb41bd928f244a397a8c7c4cb012206ac9b581f9010a0194391918f01b21244207924b268a3bcc778804108a64aaa925d18f01b2492c18b81ab0daa1c8c26586dd0c7a0244248840f26d607e40428065017a1dbc42f875b24821cb49c3c7210d6e328c64e8677194d49060328f4924823cd2925c1ab24963c028c7c1ab231e4d14780872d0e424e2435b93871dd94e2695f8954a31f06ac36a872309961b7431e809126d607e404280650e4202f43b7885f0ece463c396924b05de0bcc17a8035091e124c6518c9d0cee329c35b934d26b64da601d809aa6b7386471384590c3e1d7a925c72d03561b5436e863d0e423bcc767861f1939463e048808503921c8c78082ef05e60bd401a825b091e3b34249918f007e026c71849558e42328c36e86d5194e0b1433b86331939132e0d585670996255498f8f1e92ab159c7a887210e5a255418c938892ab159c7a8872d0dba1b54390863d25a23272265c56703563d449b581f9010a072403287210996492c77a80bd0ee2) (ReplayFast.packedGroup 6 0x1e40038442a31b1c848c64487817a1dbc3b9885f109e1d6c3f591d5088506ae243872303561c840e481a90b82170c3dc806509661164920925b1e52002478186ab09c21ff442787eb259e112292dc32724f1490622c84870e4606ac39081c9035217042e187b900ca4b2479486d50dba18f4920925aa5931164259806524f20ca41918eef1da6095c9578443080a102492e8f1ea55f1c843f387ef10be20643fc87b509c20a9c35286150d314aa60d3872103da4b6474d929787320fb2243c4870632072439181ab0e4206a42e08f450f72021425992971e3e490c1f68ea506f60e640f693151cd14a5e03281a903561c8c39081c90b82170c22c84b30812110c3f3885f0ff2136c2398c4ea4f312cc390869f0d461a948c5c61523154976391921781221242243c7b9035211c479484c10e4606ac39081c90b82170c042806508b2485c243925d0c3e3b4c92180bd03da3a5292ec065035206ac3918721039217042e187b908e23ca422c86d50dba18f492dc4c1255e462e224918b09c1121e26087230ede1dcc42f884f0ff21fac26d84430892124c202848725a1485e22c87b9035211c479484c10daa1b7431e872303561c840e485c10b86019420484430fce217c3fc84e109b611cc3528721194619f497241a98f7206ac26481a91e3a055c0e4872101b21ee49ad81a98f7206ac2648f29098a06a490b86b724b6002478f8f03183319b460c525b8356132490b86b70f723ca40d484c50dba1b54390863d24b619b49728ca30cfa327a92dcf0b25a24a5a90bc7b90356131492d925d242e3c7a92ec7b90356132479481a90cda1164627525b8f7206ac0d484c501b20724390925d24b63c7a92ec1ab09921b5436e863d0f723ca406c81c90e4219b464b861f255106a60d584c90f7206a492e934500123bba92ec1ab099206a435b87b91e521b7436a863d25ca490630f92cf1da1482e35591f683531ee40d49345242e3bba0d4c7b90356132479484c5095e036406680850392019436e86d50c7a490490581a922ce3bbc7679243269249e493941a98f72388c0d4924303da384a905c7250126125c254920aa4831c8477a92d11e3e0bbc95783e9069a3262905c72118c2319c3408c5e83531ee40d584c91e52131425781a91c393b5e1bf866d17f53b06038831901b51f5e3c987bb1dad1ee60d581c90e461c8476087d7098a170490592410f723d14778c721096e46347a447b981221c8c0d584c50922103c79680851db63bc42388f0904ae010403284630f714906259920a9e5f116c2298f2ea4171c8c0d5872103921f5c26285c10b860244248840f080a123424981f7010a019405e876f0ee6217c42787f90fd6482c796846309b53d1604887230922103c014848d0632036c07091928faf1f5c2598f3909621f5a238c6dd0daa1c8423847d79d8207dc0428065017a1dc443087930f761f5c7a28ed71e713d163eb808503ee019405e876f10be1fe40d58ec71e923d149208f389e8b1c8c39081c90b82170c19386a31e8a18b498b4f4586321c8434f86a50d6213842368f44a4831c8c0d5872103923b1c2e085c31d8202140fb8065017a1dc443087bb0ede217c3fc8edb04ae0ba42398f491dfe1a6435291989dff019492e432b83ee02141954ec789923d22497c3c705c51f5e760808503ee019405e877110c21e4c3dd892f1dae3bfc3b7885f0eb611643eb82e31d8e0be47854ec788b202140fb8065017a1dcc42787eb0ede217c3ad91f526ae185c76351f580ca4756003807a9dff24bc760808503ee019405e877110c21eec3c98ed71dbe4b449644ed783ee02148fa492f83561c844978eff1dae3d44264918d864e1a7c351862d0d753bfe4978ec1010a07dc03280bd0ee6213c3d8877110c21eec76b8edf1e16095c171920905ee186c76182d31e9d24be04281f700ca02f43b7885f0ff206ac0e487230e423bfc18c8ed71ea2132434f85c10d4a170c4974eff83561b7436a87211dae3d4426484709daf3b0404281f700ca02f43b9884f0fd61dc443087bb0f26479c9054ec183ee06ac0428eff1d823b5c9a984b31de312dc7a44ed789663bca760c723098a0244248840f080a00a401a80651de247549a982f3062e02f43b7877310be213c3ad87eb24823b5c7608eda9daf0194221844b08a6187c76b4ef18e461c840e484c50b82170c0488491081e101424684931de63bc4905845323193bfe77f84b703ee021403280bd0ee6213c3f5934d268a3bd49478ef2a69b3bfc0fb934d03524dbc0fb80851db6019405e938701a23b060478773109e1ec43b7885f0f821d6c0e480651e124e2c17a82f10062094412d82a51d820dec1bf934b1cce05a40b3538b8d560cca9c3c08f05de0bcc17a825104b61dbc42f87c10f4a3c24760803f270709dc1de8330a6df02140fb8065017a1dcc42787b10fd64cbc76f92d1054e0054225532f810a01948c7c0bd0ee6213c3f5918e9c2f02f43b9884f16a31fac99743d784a24b720d4c08f010a019405e8317060a459c17782f305ea09440d48f390ee221843a1876f10be1d9c04280651d82389c01f83d68353021403280bd0ee221843a1876f10be1d9c70b803f16a23b7c70c840903512d460328b509c2f1dc443087430ede217c3b3808500ca3b0c70b8409007606a60d48096a69b02140fb8065017a))) (q (ReplayFast.packedGroup 6 0x1dbc34d885f0d4a4e126c7c065011249cc9524c7980ca4d8a4aad367273120ce1fa93988e931d2478b467fa6a64a52316c0651e6106ae3548d9883534ba477440fb811e02f43b7885f0f8219fc96e837b04a24d9c17882f5066103e607c84b3096212bc0d487231e720244248840f1e5a118c62340f9835603e435b81a90e4603ec31686ab18f918b607c862d1e91197639187210d561cb46cc40fb835618b478440f98c5a072439080f906520fb41c681ab1e1249e40e4872106520fb41bd808500ca132476d8f4103f2483c05e92f71de503e631681ab03520214032865d01f24d148c684c9125e3bcc05e877110c21e4c3dd81b300224b0207cc62d01f207dc78e40f98c5a19d40d581a9010a01943918721017a1dc4430879312aa1aec31f8c7b190206cc00880fb01f2363c63c85e50df6188c426883292ab0214032862d0cba02f43b888610f2625540d487210d3206cc0088d8f9dfe3b6a4aac1a9010a019439080cd01b213244978edb1e3a02f43b7877310be213c3e087b112aa185434d86a523ee0cdc17a936705de0dec9008ef292ab3b6c0329209251919760d58f088c5b06ac0d487230dba1b54390865d0d6e18b400492070c7a49946c88ed10c3e4ae46c7462d8356197435b862d08b206a40e480650e461c8478c895503ee24bc79485c10d5649942e1918a88ff1dcc42787eb08fd49963558d909b2b1cb430f8d928cbb18b422c81ab03521c8c39086751b2a0f24194869f0d461aec32e863f1a4645d46904d95835618b48c681c90e461c846ca81f7125e1704925c5c32591365622c80850f730194243462d835606a439187b9268a18b400486b71e3225540fb892f1e523bbc26286ab1e3e19b46ca4f198e461c8478b8c7b190219e463e462d8f7203640e48721099218b4497929724e918b626487b901b2072436a87210dbe492c31647b988b206ac0d486dd0daa1ee435b863d12aa07dc7948d910d563c647814d918e461c846cc8d950d02364278cc0651da23c6430f874c92ab11640428065017a1dc443087930ede217c3ad81a912a91ee606c845903560724032872109921ee40fc892f1dc23c441f483ed07de0dec798933f1df53cc606c80cd05e60bbc12882f524c91ee63dc81c90e42036431683ed06f6131c0428065017a1dcc42787b1265e3cc476f47b98c5a06ac04287b8a4bf185499a525b80f649063ad885f0fce110a3dcc0d9019a11640e4872107d20fbc3dc82ef05ea019405e8773109e1ec48fc8f1983921c8406c83ed06f603349498ed08f7301943908eed1d9e02f496892f90edd18b626380c701b2033422c81ab010a019439080bd0ede18b442f86150ff21a6c35284dd0f72124c78f8f03092e12548fb8e23256a3c627a2c4af0e461c8425984b1258a17047a28f38a3eb11640e480650e461c842e085c324b525be24b896e92ab06cc001807a925f07dc0fc8f2283570b040d5462d8ee6213c3f5877110c21e4c95293570c5a3c7a0d5c1c90e4225540d5467fa4fa02f2240c92f036106ae24081ab1da619fc0d481c90e461c848fa85c108e2170c7948f1d0e461b7436a872108b211fc30f863d0fce364c6c7885f0cf24c728fac1a9010a13242628f1d1e523c7c30f8409254a4b3c3f487f390c21fca0d5c1ab090312bc25984b708e23d220d5c67f0356120279ec08f062e036a240c7230e420724238808503ee019405e8773109e1fac23f877110c21fcc3b7885f0ff21d6c2e085c31db63d241958e670a563cf423584db0926120479c91e781221232240c1a9010a47d424b84811c4e459c779447f80ca116492041ab83ee19fc0428065098a02f43b9884f0fd606ac76d928f1dbd06ae04281f700ca02f43b888610fe61eec3b7885f0ece131406c80cd035206ac22c8ec71e72497c23f847b0cda001c95441ab810a07dc03280bd0ee221843f987bb0ede217c3ad84c5035206ac79c925f23ea11ea0d5c08503ee019405e8773109e1fac3b888610f2606a40d5467f8cfe479c78e52c5896a3d028f3d1e70cfe06a423892c4a5a3019405e876f10be1d6c03d800525b90d3e1a780daa3cf19fc8f38f1ca59f120423d8eef092e459c71151e78cfe01940d491e703524b1639187211e823d243968c80a3cf07dc25780d9019a02142638f391db602f43b7877110be21843b387930f761fcc92f847b000e479c954cef322ce0bbc71382f50135497e06380cd010a124c24a84971e5a389c8b3805b1de64e84059467f810a019425984590cfe11c49548f2303f2497a954c67f08e21164259808500ca07dc92fc0bd0ee6213c3f5924188861124202840924ba4b447a8467f88b212cc042806524823c8c76981f924be3ca430f867ea4bf0364259808500ca1c842638f1f24e64a9430a861b0d361ac479341ab8356110a920c1f708b212cc0428065017a1ee603287710ee6218442787930fd6110c316c1f7035202140d5c013036506a60d581a90f72497c31692a900124902954c7b903521c840e481ab24be18b479484b7010a0c6492083ed24860dec1cc92a9262a399a316c1c90e420c9c34f86a31e3a18b41f483fb0d75497e0e492c52482497c0ab52c58f7206a423881ab1e3a49e60e480650e420ca41f483ed0d3e1a8c1f7837b0d4a185478492c51db549060d587b91e39475605e876f0ee6217c427875b0fd6) (q (ReplayFast.packedGroup 6 0x2d823a0c47f0e4607243a09207011a1d140e080ff1db6395c5b0ce671d82392a3a0c47f058a463423f8b610e8a395c391808d0392070407f931106461d0479ccedf1cd23934760c37f02da488a72bc0f903921c8c36a87210dbe07ec0f88eff1cb21704719c5d10a6d1d0620484b901121c8c04681c9038203fc075874500ca02f43b787710ee6217c430884f0eb61d0c3c287b10e8238cc72e92711c7938ce391808d0392070407f80eb0e8a019412b8017007a38cc1bf92008e831c8c04681c9038203fc3a28e3f1cbe1d047674b6188fe0b1407c8e89231a102425c82c501f239fc0e487230dc21b543908e7b26220c8c73e825716c217047608e8b0a56174472b839d080639dc1bf845907ea300a760c7230e4207242e085c300ca116c640d2af08852d8607c8e7b26220c8c73e82570972022415880650e461c8477f80bd25ba1dbc3b9861510be213c34c87c10ff21ec43528337054a0f3422c84dd08e632023a0c16d25a511fe264938101f2132477f84af00ca3a247438089231d0b1607c82b10392019439182c508fe3a043668f29011a0704991803301fe39140b68741010e19b478f84911e3a12bc2628f2308b207f45b0474188fe3c6418b8eee88ff0b140e487250e461d0423f934506323d147988091091a124499e8ec088ff1d0407c81c90e4611fc79c809109223a1c01981c09e7311fc162874101f20ac40e48723240e02343a281c11e8a03ac07f831724363ce43a28ef51cbe07ec6cc521b80ca39cc7808ee903f60dfc90d92409b331c8c04681c9038203fc075874501f20ac40328089097a19b47678e3f24ea397a4cec775017911fe162874101f20724032872308fe02442488035006610148ed8e911cf64b2c260844b0fde20643da931b01f201949048e7c88ff1d043918721039211fc2e082c50daa1b7c4ce87451b1f14dc2ad85d1037a11644f9499d8f2a03e40328e911cf63a24798861f08120c142258e790fde094c40c87b5054d11fe36a82c50dba18f43a080f90392019439187211dfe11fc04884910066101420791db1d063a4474692cb08a613043968445133a49ca23fc2c50f2a03e477f87410392019437086d51b1e1d147a2839d062e3664043847f0179363e3ca80f91d2239ec744861f1b1d3d1639287231e893cc607c92689d8f021c3a34e0f9cbe47ec74b4d998daa1b7431e8efb1c1e36623a0c2c101f21d047638eff24fd3b1e06c80cd01f20ac476384c51e623ce63368f38a4ff12bc06c80cd0392019439192070e8a070401880eb01fe0bcc7798edb1cce392c043927586fe05b493d4f2d895e03e415880651e5a021c05e8773109e1e14920866d1dbe39a47a08e4ca48301947398e551e823ba2796c4af01b2033403280731e5a3b3c72f808906fe02f493f92f2a40f03e47434741858a1d0416081a981b2033439181c9038200c417980ff01d61d1407c82b10dc21b541ce9381098a06a48fac1fb1ce639a4342c66d1cbd06a625780f9056201943428e0f010e02f43b9884f0f0a06a4032861f1ce639547a0c37f25e11a1636a86dd0c7a12bc06c80cd00ca1c846c78f511dbe3cb47348e4d04ae021c1bf816d0d0a309a707cf010c3e3b3a6ccc7211e023b3c72f872d06fe309a3a0c0f905623a443a0934526321314746872d27111d0607c8e9108b212bc1588e7b0c3e1d0498c896f898a25ba3a0c0f900ca459c3a08e0e92df03e47488e7b0c3e1b5436e863d095e01943908eff1d1a1cb44ce80bd0ee6213c3f59372858b03e40e487250e460c741628e81011a48bc0e0802501fe3d0407c86cd1d021c8c04681c9038203fc722816d2646019425784c71e3e3c742049206858b0b146cc80f912de1c8418e869f23ea11c24b7c7250e46023404580911c1e12a44b78e88a3eb07241aa8ec0858b0b1407c84c91dfe12bc066831d00ca3cc404380bd0ede217c3ad928c858b0b0407c84c91dfe131c25780cd063a072439191f51dbe3cb47448087058947d607c84c91dfe12bc204808908b201949244d99863a03e40e487250e463664740808d245e070401280ff1e8203e43668e810e4602340e481c101fe39140b693230562019425784c71e3e490478e4f45811a48bc0e0802501fe3d0693a80da9b333d1407c81c90e4a1c8c6cc8f411d0e023491781c11d8203fc93a4f419e8a11c26ccc721063a3d1434f86a50d4618547a0808701f2019439184b308b211c48fa8eff017a36643b7877310be213c3fc87eb26ea13747468f4b092602342464f4581f2132477f84c7095e03347a08087063a019405e876f0ee6217c427875b0f0a3d14946c0f9039201943918e870e8a070473380ff1c9649f601e926582da01da7a2c0f9039201943918d991d121d140e08e6901d603fc9388e4c858b1d140e08e6901d60b127a0c31d01f2072439287231e824d1473e8f45011a48bc0e080ff24ca3b0493ac0e101ce07a2932c0f91cfa1d1472f8723011a07240e080ff1c7e05b401e82b100ca131c7968f31248311e4903c459248201e28c5d24d0eb53c6607c81c90e463a04777808d1e313d06238831d01f2033426384c91e623cb477f84af063a3662798c0f903921c8c7438f191de53cb607c81c90e463a2477a8f19a53207026ccc0f9056211cc6cc4eff83f607fc73687451d193666044845900ca1c846c780bd0c2a) (ReplayFast.packedGroup 6 0x381216dc2a924d203e405c8de31dde3b3c72f806901e60dfc0ad878710821ecc1678eb504a60a92154c0f90daa1b7c3d6853a83930d0406d40f981f2072416b818581721b7436a8ddf1bee3814336863d244a37ca07cc47101f2039c18e80b90dba1b5439082a91ba6061416d847e8553132407c80e7017218b415484811bfd18b607380b91bee12062008185830a4682154d29b095e072493791ef055111fe1a982c58c721a6a154c4c9055103e607c847085531eec3c98567055212020e4c0b905ae378a07cd29b099212bc93780bd01f2072423f82c489230b5c6e9447f895e4a6c05e8773109e1ec426480b908fe37ac7698f1d05b6482430d8f2688ff0dec05c895505ae4622162c4af253602f43b9884f0f62033418e82c5267639ea162c4af253602f43b9884f0f621dc44308793099202e415482d7054a377a154c01104ae06cc76f85671dc1072618e872106a60b649a0869a837b02e40d4c2d71bd503e63ba8841102a12bc77a8e7d1df63a5c2b385c70b3902e60d4847f0352072439187210172024407c81c10066124406c84c507d20fb491e83ef06f606f207cc0b901220b140d480f903921c8c3908e7b1cfe0aa473e832107d20fb417983ef06f600d4316849085530b1407c8e7f1cf602e40d48157035207243908329098e0fa41f6869f07de0dec3528c78817302e416281a90552055a26ec8410efd0aa60d481c9058a0f24391872106520fa41f6923d07de0dec0de84c90b82492c93c41bd8e4602340e481c101d648bc0e18745037a0aa48fd81fd1d510aa672c81f31cd902e616281a901f2072403287211cf639fc05c808f241a0c8417982f507d20fb41289230817303e474481bd035207243908f311cfa0ca41f483ed07de0dec63c80b90d4a1ed434d88190c2a1fbc9528e86837b06f416281a90552055a0dec1a9037a11fe0e48721064a49b2184c3fb266d06f60d481c90e460c2404681c1006249ac16281a902ae06f42578723061202340e481c101d648bc0e181a90e8a0b1439083290d461a7c1f483ed247a0fbc1bd8e0f24f212e49158e68837b06a4184931f0e4602340e481c101d600c491781c30e8a06a4032872107d20fb491e82f307de0dec0de8e0f010e02f43b7877310be213c3ce8785043e054c72c4309858a03e473f8e891cf612c407c8e89011206a40e480650e4202f490787731e6239f442783290f624b341f642c59e6a06a607c81c900ca1c8c16281a91d023c0c366808d038200cc1848f1f0922123c78e80d9095e131c26284931e323ca4791808703fa363c05e430981f206a43668e810e4602340e481c101fe39140b682c526460ac404483091da64d14777866d1e5211fc9be81fd1e461236264918c88ff12e478e4309811203e40d486cd1d021c8c04681c9038203fc722816d245e070c99192d30eba21843b4830903de3a6c9338e23092e0262184c1a901f21b347408723011a07240e080ff1c8a05b4969875b10be1e04075806502a906a616280f900ca1c8c0d4809106124d144b7847f01763bfc262925d091a395c202840f09261d142958e7f1d0e3a44797844309ba1f9a23fc723012203e40e486d50dbe11fc3ca8e8688ff1c8c04881c90daa1b7c5b0847f0d0d363e3b784dd90be1fe422c86ab09b91a1e07c80650d0d2d8607c80650e8a1a1e9378e91098202f43b787730eee217c42788190ff21fac421868724ba1014207929d1d051a1e07c8e91098239fc26286b71d1a1a1c32e496f898e4632184c1a901f2019418480bb1dfe131492e8e57080a103c3a2852b1d063a1c797804124b50c2639181a9012203e40e483091d0e2d8476d430983521c8c04881c90daa1b7c18487958e8a11fe0e080330922131429d4309855203e40328e911cf64b2c260896f24ba103c741845325a21d3400682a6855303e40e48065098e4d4c92e8033081e476c7418e8724de0104229807b0eb6217c3b784b3017906a607c82b108fe0aa49a28f310e8a47d423f82a9268a3cc4391808d0392070407f82c50e8a06a403283091cd2393477a803d02da021c91f80bd095e3bc2184c47f05524d147988723011a07240e080ff0e8a01940448e7101f20ac49a2868500ca1dbc42f875b061219b493e8e3e86131dbc42f875b00ca49f472a42a98352481c3a282a903f6399a154c1a9240e1c8c04681c9038203fc3a28f3908fe0b140d492070e8a1b8436a839d0f2a12c499480890e4602340e481c101fe03ac3a28065017a1dbc3b9885f109e1d6c3c292411b1e0aa49bc8e5d24ca38f2154c08900ca02f43b9884f0f621dbc42f87c10ece0bd407c82b1066647e433b936725ba0aa4239800504a60dfc04d8e5b0612382a6c7c0651cc2390c7a08ed08f2b1c8c04681c9038203fc07587451b32486a0d4c47f01f20ac40d493451e621d148fa8f310e4602340e481c101fe03ac3a2879501f20ac40328d8f011202f43b9884f0f0a1a14725866d24e23952725c06524e238fa342c6851ce5363e0328ef51cd23934043816d24711d067858eed0cda3c5a0d4c47f058a1d043a28d8f0352395a6c7c2c508fe1d04391808d0392070407f80eb00621b543a287210dbe392c7608d8f0b813b0623f82c527021d02725c0d905e63cb23a0c6d50dba18f407c8e911cf6187c35b92e488ff0b1423f918d0e812d863a281c101fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4403482a8836303e407d81b1044508ae7a887210e5a3102111cf0b1d4a0fd47a884030e4230ec62086790d6e30f20d8c0f9080603ec0fb80850e461c840d8862d0356088c2488e951d5e08ac2e080b91bae0374027877f00da1b5436f84710a6d08ae034822b011e036417782f524151eb61bf8bea89230fd43d68ee90dba1b5435b863d09211eb61fa81f7010a1c8c39080690f7a12f405e876f10be1e743eb87e70f5a17023f3c069011e036417782f523f11f5e0fb808500d212f405e8773109e1fac05c8f0f1be51ef603483f503ee021405c87230e42381426585c10f5a1e8c4208775017a12e47a447ad8b860374027806d044a05a404044cb80d2023c06c82ef05ea47c2111c1f7010a1c94391872103ca0b8c06c85c10b86088c74a8eaf045601a405e8773109e1fac7878ea0844707dc04283f5099638640e388af0445132e0fb808500d2088c0e38e31097a02f43b98e27109e10245a842238e46088a0d5c0f9080603ec39187ad03560fd42658ee925be3b842b38949055106ae39187211d5e3aa42b3872d05ba1ad40d58eac8997100c3de84bd00d207dc04284ca8f7b3d742b388328f5b02e439187211c0a375c8c48dff07ea1cb4672462d9da21d243168f168f0f4a843b8c069054d18b603481f7010a02f43b9884f0fd647f2171c08f24a60bba154c1f7010a1c8c37086d50e42159c396895519ca0e740c68a35043a167c05e9191102906c607c840301f607dc04286dd0daa06c415486b7253618f43168e710ee221843dd82e304ae1f5c77442e385c60ba417b866d1d9a3abc1fa82d5187a1ab47b0462d9e023a5c1fa84918d564a02162c8610ee239c2154c0b91c0a378c6eb866d266106c639087411da23bb478b8929194630ec1e687d710c21ebc97d8f0881f703ec07c81b106461c8498640fb81f206c4047832305de0bcc12d83150552037c01381f7010a19fc06d84c925360b1424882dd0646023c17782f501721c846ef918901f6497c8fb449181720b746f342c58dba1b5439086bb05890aa60d88323011e0bbc17a80f903ee02141548edf1e163a9403483f50cfe47e2154c0f903620c8c390930d011e0c8c17782f304b60c54128802705ea07dc04280b90cfe0aa426480db01ba12446f342a9880607dc04287250e460aa424885d925361e1c74a862d1dc11e1e04281f71ce21dcc42787b10e420a9c30a87818d360b7435d44918172377c6eb806926f50aa639287231d323c442b385d9055106c60d880d70e420354351869f01f24c220d8c0f903ee02140d88edf1dea01a412b84910f0202e43c38df68f2b038c3c9c06d01011e0677a8f0b0e4a0c4471482fb05c61eec4308771017a12a458984cd1621124605c8df71e161c94391872108063a941fa849101ba013c3c084c90b8217743bfc06d0efd1e063918c330e42310405c8df700da1c947a58599186a1dfc2eb44919dea1ef4785422384462a8c54d87a308ee4c9a238c18d010106c607c87230e4211c40d884910f0a13242e087951da23b3c39283110952386424b82fb162512460d880f91da211c403687250e461c8420184911d2a037402783f51866159c3c08ee0836303e423887230e4206c43c284c90b821e4c3cac795009e038c03692b1046e02023cac2d1061d1e4e26487230e4217042e880690e4a0c44254879500d207dc04284b10f5a38ac05e8773109e1e4c71347ad8962038c036849706562c4c17d82ff1cc24c4c75c479583ee021477c84b1017a1dcc779884f0f27102422a92468f0b1e143c3c04f01c601b40ce80808f0b1c9418884a90f0e1e4c18887231c4238b42b38785162d1e4e39184971626316417d85671e211e1e18887231dda387477d8567092e2d0c3c2c2d125a906c607c847100da1c9439187210806124406e804f03621e0626485c10bba1dfe2ad80808363037403481f7010a1dfc12b8e710ee221843c987bb05c60bd49588781038606c40d680f3260d1e0606e92c28eff1c942ec87231dda3a5c77d862d87ea159c2e38cda892303e420187250e461b8436a87210952079431684c90b821774295839d092118b618887250e4617643168567150a316463a8c33162e025410d8e1288e307dc04280b91bbe378c6f380690962095c05e87710eea218442087930f761f6417182f505f60bdc6e48ddb01160164238925701be373405780ef038606b2238c1f701721c9439187211bae11c41fa84c90b820f442ee837f0a563742343c2d71ba1124639284a903ca06f4343837f1d2a124470c46879cb21244705462d9c5a3aa4248c1c7092e2a02238c7250bb202e439191891bfe375c154c5c718e906f63918bfb17e611cc5f740f981f202e424840f9837a021415480f9011e0c5c17782f522ce0c140fb82d7017237dc05c8e05097a377c034847089031b5436e863d01721c8c3908ddf1c0a37cc8c48d951bfd0aa605c8491010a0aa407c808f062e0bbc17a9167060a4a6c94a82d7017237dc238c0b91bb63724022849705b74adc04d40f98dba1b5407c82a924d207dc78f8ed31dde3ca4336863d244a3c72154c2a91d021eb477f42a98f5a24ba07cc0b901f20aa493482db03521b8436a839d0e4211c476f8e691ea201a412b80f306fe30045fd868127520aaa238c6e10daa0e7416b847088ff29bc1e68a7c88e302e46ef8dd11dae) (q (ReplayFast.packedGroup 6 0x48e2111c0b90e8a37440339237245d06c605c8de31bce4c846e4831105f62c3a0d4c0ed02d6054a0c2c2c101f21d1405c86e10daa0e740c281a90402499c3a281b0837b00cc00e843883630b5c05c87251bbe37dc6e8837f095206f20c2c0b9035203e43a286e10daa0e7416b81848357019c0348e5c830b069c1588745011a02e439187211bbe37dc6eb8dd100d202240f8837f01f6381425e866d1bc64ca41829167062e0bcc17a8ddb1b9200c402282db23b611cc1068c1b0e5a37fa07dc08900d202e418e84b1017a1dcc42787b101f60aac128825705e6378a07dc31d01721c8430a869b0d62380c30d8df281f303e4163818501f603e49a281ab04460aec05c8de70e46376c18781b0845701c4101839102cd088e05c848d231106ae05c8de71bee381435b822a830b03e49a280b9058e378a07dc2c101f303e407d8e890356061411186b71d2239ec05c8dd30dba1b5416e863507a23a3a111ce7b0e461c8410384c90b82174474585c3096202e46e9806905a239e412982231d0d06160d580fb1cf601a4744808901f23a0477f8e8d030a3a443968e89011239fc05c8dd305621c9439086b70cba4b5c35584730ede35ac42f84a90ff2013c8cb91990b8a3a2a0c2ce8d1eae3a0477f8e7b00d202e46e98721030a067416882a91cf21aec12992dd07e6185406a869a855302e416e8dd2830b3a0477f8e7f00d23a3496b876f10be1f0405c8dd307de061419b41ab81f639ec0348e89011203e47408e7f056239dc0f883f503560aa49348e91011e12f405e876f10be1f048fc937705ea19dc1eb82f085533a0473d82a909723a1a154c1f100d2022405e8773109e1fac15481f100d24a42154c4c90e421a9434c861508fa3a1a0d5c0f901f63a042018e7b1cfe39dc744808903e201a47468f57017a1dbc42f87f907ea3a3473b80b91ba63a2415887250e4617642e38cdb08e646640c2c6ad05ba3a3a07dc0f901f63c7c0c281ab0d6e3ca476986dd0daa18f478e861f25c906ae76980b91bd61c8c39081ab040e13242e085d11e420aa41688eba85531c8c39084c90b82170c258806904a63c74111c40908aa32020d5ced3010a24bc79184bb017237ac1688ebb04a601a439092dd0c2a06ac191878083573c0c75d80b91bd63bbc17b91f70d5a38d20c2c0fb01f23c7c2018e9b030a06ac05c82dd1bd506ae7948f030dba1b5435a86351e4e1aa41fb9280830b06142648e9b03da3b4c03480850e4212c4738876f0ee6217c42787f90fd606ac11180d52615088e05c8deb0e461c842e085c309c23c7422b8e34835712c426487210d4a1a6430a847d1e39061674d8f031e46159c20187250e4617642e383f719b503ee04280f9017207dc07d81ab030a081c1118df71dbe3c2c7a88069096e1aac05e876f10be1f04154847087e7038c03683f285534bf4785422381f203ec0d58185040e088c05c82a908e2377a154c08503ee03e407d81ab030a1adc111820709020aa436e86d509220b7431a92e2892301a425e80b90dc21b5405e86ab0ee6213c3f5849101be132c1ce8dd106fe2ff2265c0b900d212f4103818b1be60934204861f088a174422a8dfa892302e43928dc90952125c631448181723814238c0e300da06741f9c245255a0202111c1f7010a0fbc11182a90d560cdc3e488190eee4a6c73842a98d6e02e436e86d51bce3b4416e863507a23c52115c0b91832378a111c3ef0e461c8410380b91c0a3c5c77480e305a212c4766822b07e638c417a82f725623c0411e84cb0b81061607d80f9017206146fb8f511e961cb416e8f511e163b7c36e86d50e4212020c2c223035603ec07c80b9092206141548dff05ba3b8436e86d50d6a18d423842a9897a07dc37086dd0daa159c3968955073a080c0c582a9010a02e431680df048a09340e181d90b8637342cf80ef103606bc3ee879a8c5b1c8c390898705c6031405e824d0eea170c42088150b3d12460fb80b90dc21b547028ee91eba038c034936b0ace25540ce82d106f60e74766820304a6093415285c30f6a206440b859c844703ec07c80b90dba1b5439082231bee3b7c7858f511e961cb416e84818d6a18d47a786a90c3236f2111c0f9035603ec05c86dd0daa061411184811bbe3b84154c2dd0d6a18d4154448184461b7436a848105ba1ad431a82a908e33d6c1e8c61925c90aa639187210ace1cb46c88d970cee364a111c22307de07dc04280b91c0a3d740ce82d126d608ac718804f01721e54702422b9d9a0c0c1f94223811e02e46f380e3033a0b44111801f009e4c94178422381721e4c6f34185835603ec07c82230f0a0612111c0b90f0a378a0d8c2f7162d06ae07d80f90dc21b5420181b103563b7c7858ea507ea08ac7a58211073a1eb473441ab8362035406480f9080603ec05c86e10daa1c840d58211073a088c17782a91d2a375c7578e5906fe2fac60e82dd18021ad433c8bfc85530bd437086d5073a25540fb80850e420aa41fa8c3b08ee0fcc1e88e5d00ce0cd433c8c4087e73ba41e8c06923f10aa637086d5073a3b449b083f317d5088e37086d5073a100c11182a91d2a3a5c7578ed71cb10aa64aa81f7010a0fd461d84770d0a019c05e877510821f64154866d0f5a3b3a154c1f71dd20dfc1e842238e824d720d5c0f9080603ec05c81ab1bce3b4474c87491e2e) (ReplayFast.packedGroup 6 0x36a60ec7090b5e1cea60dc21102cd30660c582448307060c12241ad83ee06b2551c21315453006203844296c3018421a479f8442026494f879e96a320d421c4b438ee200542224aa38652467254dd2ed044128d601a8436930f116403d8007088525be3758728925348740aa41af82aa4d7c0d7477b92521dea430c86107c5255639a83ec92930104231807a92574bac03d4929a49e0552457c6f10dd60eea029c0530f25219e39a83e890c70f941f1870910c30ca439b485f8e121cda42bc20f109f03f40b3484b83ea03cc0aa48498e6a0ca41f548438c1210e2420c80b0ad120fe1f783e290734bac03b4837a44201da41ac41308221ba2419c205049a20c61f183e5065220b638485af0e6d20ae0a388258b260792411c0450606204a3e0c04504a60c0c15287af24c64a7c3e080970662070c1f791a090371ecc8d5815a90331c441ce4817a542111240ac0f302b5204e041928a85b7020c16d480980d24b723ffc0510f250b9e04482e68e9b01ac3a647f783de47fa3f5c4b526e11f9e37591a48fcb18fc8da459b83de166a3f0c1ef27191f7e25993568fbb020c9b447db817246223ecc46b235d1f5e02e919480f7019403d407780ca01da03cc06500f106b604281ac854b01a4152409b8106026a04ec083013906be04281ae836702140d9444780d6111a222c06b0889025e0418096888701ac221444b80d6112a224c06b08910aae03482aa82b7019c0ad415580ce05520acc06702b1054e033815288f7022423d409981060262174c08705d108ae0c5822a8f9f215c41547c990c61fda3d4c84f0f511ef642f8ee48e7f217c39f47bb8fc21f7a3dac7e10f9d1e3e3f0878e8f63209441147ad904a204a3d3c82510111e8e424883e8f3b212441a479b909220b2364c8670d911e5643388388f23219c41847858fba206a3c0c7dd0ffd1dfe40c88428eef206441b4775908220523b9c8410f451d0e43087428edf21843f2474f90c21e9a364c84b0d91005e3a780168e871d0c00b473f8e7e005a1e8c06507a11db603281ed02ee00f40e283d08ed301a49004767840a4bfa3abd31f24c11d2e39087568e93023c8dd42eb811e0baa244c091091102ce04580b28c1b1bb430643798de20de2245c0910915123e048848e856f01c415b42f3811e0bca176c08f05d90bbe04782ee8e83023c8bf42f1811e0bc239ec7210e791ce639087388e6f1c8439b473b8e421cea38fc6eb0e3d1476377851c8af71c8c2bd457d8e4615f22bfc7230afd15e6391857882cf01bc0b340b1811602c2057c08b015d02d604580b48c171bb430546138dda184a307c6ed0c1d184637686108a471bbc291451f8dde147a28dc6ef0a3514863778520837702340dd41b9811a06e20dfc08d037d16063918580817b11bc05e472d830e4d3a366c055232d1a1e03891648d0b02e46ff465d817237ea316c0b91bed132e05c8df2892302e46f7448d8172379a240c0b91bc511f605c8dde88f302e46ed44778172375a23ac0b91ba111c605c8dcc87ef02e46e943f3817237aa1ebc0b91c050c26037820306110f469a180768613062c0b3418980de080c0c48166858b0b140e381c5203d0b1681b81cb20d50a9e1fa833084a34a1c3dd422387ea48ca10fc04f00da47820e0d2d7096a171c3b7885f0f3a1fe4112832f09bd06c62e987288353081c2e88246830b1704279857e81f320643ed40bd81020c24040892b05ae0dec05e808106361c841fd83e9042602e4391918918f502f605e808106361c841fd83e90426490c9ac92d9011203e41829167241a0bd416b80b91ba6375c8c48ddb1b9203cc02281c7012e06bc3b380fb90be1e4207cc08106361c841fd83e90192490c9ac92d905ae02e46ef8de30cda03ec70240bd81024d6405c86868103061407c8745017202046fb8f1f1e1639a416382d100ce3b7c761837f04a60a943da88190eda02f41009267245e38a40e180830606011404b40bd81f2061404080b91bee0b1c76f8f1f0e8a39a41bf86e10daa0e7478584031d4a0fd45f54081811a1c8c0d8806d058e0b7416880bd0402038c0ce81c1003a020205ec745035602240d38721017a1b347698e9b1e4e3aec0f782530352476c06a80d7041a3c8c25a92dd0c2a18643518f288353094c04481a7056203ac07f8e45009206a496e82a708ea0aa20d4c61b1e3902f6201874503561b8436a839d036202240d382b112aa11dc23c8473044607ec12880d5018602f474a837f24224db205ec1fb0e8a06ac162932103520fd405e91f90ede0bd442f932925621e740e1821e858b0b8c16283f525aa47e2162ce211d723bb417f804505b509463a281ab0446023439181c101d603fc1288e951d2638dc1bf825300920a94154c0170e961ed2128c723011a070407f922f038607ec3a281ab03520fd405e91f90ede0bd442f93290f3a087e10f816b1c760bdc71f41a983563b447218eb926c2094c91481a884471d1472c8e611cb607c41fa91f905ea0bdc9948e5e836302240d382b10e8a02e46f58de71ba2088c03381fb0806375c0d883f526520bd48fc84771065088e0448201245e073c0e192670e8a02e46f38dd11b92373403381fb0086088c04b82c50ed1088e05c82f505f64ca46f141b181121d1405c8de71ba2375c03381fb07ea06c46e680ed02d6088c1068dff0976))) (q (ReplayFast.packedGroup 6 0x1dc2938c5930a3524ae26d892b0ff949b639a86a2a4d71284934c40f0911499e38587388aeb15d48ec52658b724762930c567036520560fa8814a4bf037c0e880aea4b713d420a86e8a4af07540a5525383f6056a2dbc587090a16da0d7c1f501e607140b581ae9cb7095c40449318dee1be460e882d0b5e0ca4929925719321a5449a89311cb645aa92bc58f22d5494e90e8bfca497090c2ec524783ca381407f91d8a48b131c20a848aa48316bc722523f9cae488291cd239247e26cc08f8acaa47f045c0908a28a47327745328119177d48de42988290bf548ce34592318e0e1cda917c6f70e2948ae27587110dd11b163628370a4531074912c5e30bf548862c785d8a43b1c2c1ec873aa39b13cc29d47cd883619442fd46c18c9a1b043cd85fd0d7a1b1438b91cd06e11b063e6885906e21b0438b47ad8b321eb436186bf0cde484c39747ad8b321eb4901521b8dea1c52908c41d1d31483e0f281e300ae02ca754c60d0c160184754520d8e2214c2904c6791d73178c75c866ea40f0d8c0978378a40716642b452018cee179433751ff815a0c428fec32d0d5d47ee045808f05360c4a8fac08b011e0d148f8c28d061947be32989109b2f365c03d474b8e0e1d2a460c8fb024223022bec091011a16242be51e18b1a46828ddc7a70a0d46d62ca84a8a32f160c8cb51a58116023c188515585220c323dad1a5118e0ed449c88fd0f6a455445651af8116023c1a68310a2ab0eac8aa47b5a32a464448f826d235e04441bb88df06ba0dc43da885d23060ecc44451af8116023c04681e108020c428cac08b011a46528d2c3ab0786237a3bfc58b0aa639e2344c6890efe200a8d0c091011612a28cec5e30bf9465e048808d0b5215f28cac58f047a07928c9c54311d3139428448b9812202342c29192912b22e4474888502422252474c119022e23a245cc87f1152047c45c482b811600ac00d808d105607828c9c4ed0afd4646045808f062518a631486e89c4312e471050bf811e022c85f518f8122023427985b90b0142fe1a28310a0d70a34189503381160234815d0332055099637c8264a0cb09048c55033a0d641940e59032a05740ac85f426587061c64132885ca31716bc2eb5189812202348bfc4f30afd4596045808d0b1e08dc0f2505b805603240b381870056416c456808b011a0c240f0505ba0b645561e288dea0b700ac06483af02cd40ae82d81cd205541ae0e281c7203140e60e59038a06f48840a94fe580b602ca7ccc1611ec313ac29b426784ce09a4374473f80d2094c39f44bd897a102430f844a9ebb187c2244f5b8916485c2c38ece9eaf022425d87bc9ea307fc9534f4f84a609da7a5c20b03713d2637d87309e8b039c10280da9e83039c10380da9e7310041fe91249e6b19443268d369a5f191c32586431a5d219643288509e6319343008f2fa2f61c5a796c06f0a713ca62c785531c6f13ac71b45ff8bc617fa793c497092a406a791ce3d0ce13c86357875310b127461de89d09e3f380c2214175a04205d48054f1d896611647098448919301740a348c391920ef4461483990721daa78cc08f0642036a78bc10b23b216e41f24f1581da03cc8064f1187fa0f8a787c0c507c53c2e01e80769e13019c91c4f0380c200da780c5ef0e1e1ba277fc0c7018a1cd434f4ef9869602941884251866209449994ef38982185c222486f8d560cda0acc1ef250a0562408c20b06420f8a3d6c7ad10de20443d186790cde1af43974ef18b2a02b40f44eef86360fb2776d16f0e5d3ba61de8b869dcb2e1c1e18b249dc309042c585dc9dbf2a0c1e08c309db717842fe4ed78b161ca2769c58b0a353b4637a8eca9d9f13cc2bd414b81fe06e20a2c14b003a0512766c6790e613b0e3918ec18b121ca275dc4ed0a353ae62fd843d8f9e20f2219c433004210f275ac4a108793abe36e87289d5b016c2508ea9881e10d2752c6e50c213a862cc85ca9d371614276851c9d330b9441485fb0d86141a74bc6ed0e513a5627685209d270a6c1bc4e8f815a12b2746c42b0a413a2e388853a9d0713ac28f4e8186ba0f341c14e7f8dc618343058061082210d273cc4eb0a3939de21586109ce71bc4394480f8bda00da2b6c5990ad92016402880e9ce3214c38c4e6d82761482734c5ed0bd600da733c5410a0e105c2564e6189da15e21a7c33d069d397634986911cb7395c2ec4e598d26036a72bc23b045a036a72ac13d06f13936194869c9c97105c2524e458aa61752721c34d0d6d38fe04480871c7538f642a883c9c77178c3394e37827a147271ac4e50add38c6190932a9c5b01a43f792a324324a9c00687709c57161c2bf4e2780b602c2711d1e7242e103c8c94e218812117470cc4451c27462c03d4e0f9c1e3e640ff8fa09c1f07ec0fe8fe49c170104233807a9c0b163c0f44e03a31601e26ffc5830b1a06ec00e80b09bf7013c0584df7820a06222dbc5b709e615e26f9c209020a06e26f7c10b037137ae0c381669bcf07ec1bf81529bc713cc2c185a50af1377e15487709bb700fc03d4dd7896a12cc8aa4dd38be61ba26e8c5911b9b1bbc3944dc98b261ca26dec7f10885366604392449b2f480c3b84d95906a10d26c8c1dd0e51363e2d785d49ad713ac28d418383b2060a640c6910e6d31e6129934b24060a9263ac75b096a1ef262cc06f041e) (q (ReplayFast.packedGroup 6 0x264231846b00de0e1e8a28f872166068401e80ed106e439a04cc46d08d601bc04c90bb22b242440d0803d01da20dc87840998bea23fc038806f0c1202640d083872152436483b803d01da20de41b859a870f068430486030dda17d40378025004e093c829909f2172429c01e85290a4a094c9a586e90eba1d8c3a7927704fa0dac4b190ad070e0da24b1c06f26ee0b64855424f8dda093c4b1875b26963c2c839496380c6493c0aa800b0f79093e0d080cf004a009c0fd81f503de438486b90c121de14a42928c790dd20dec78b83ad06d10266038806f00da006485b9119211a0694883803d01da094c9a5875b0eba493c94f874f02aa379c13d81f522760bd486a83fd24be093c82481c301312076231846d08d606bc26784d309b2047445188910e36214c428885b105245bc3d885cb103a22744bc897d0ac6258c8a2497d89d616447464979a2b245242158562914b195c3869274903b228494c889f103a19d434588a512ef1bd4397481d80e21c3431e85df0bf51bce273846308da11ac0d784cf09b2047440e88a311421c6c429885110b60b948b787b10b9621c4088807100de018c28788930de6145c8a390b3229244544ad9135239e3c74452495b86fe0562379c07100de42dc88c896d1ec22294379871112b61cca40ec0290032066c0ca9159228a43b44b1881d0871258e03790b70c12441c9a5875b249e166c00587f6903b01c488c806f216e0344067896d1ec21c444ad83b307d644ea273c1af09a6047403684e70a7a152c29f854d0b9225e44bf88a31f7216440ca8e7889cf23fc26981af00da3fec40e84cf1ff2139c0b4819b03423e247dc806d00de3e7443dc1ef10ef03b4784481d80da37c4044808510ee3fdc7d4857712c5139e0d7806d00e23f440378f9d099e033c06084e71f72091c12683fd1fc207ec1bf832b1f5207440e78f731f12020c076874689cf01b40d7806f1f3a07bc08e8ff90ac6133c2738f8901da05ac40e44e780da3fe46f888ff217906be26784d9023a115422b8459089a06bc4cf871b10a6214442d82e522de1ec44bb897d0a1e141c2e586bf09d2139c272898510f605ac91d487b90f601c4037806d00c63e847cb85b913421ccc39781f11c2d48ee43d8fd783de3c224bbc4d9035e134c7eb8976a13b0ff41264fd78b223f26377909c8d1319ac16986151f92094c40441af889a116422b8455099e134c47f811d01a6033c038806d0052006434492931c0240149548fd71fe648ec21a856302d206bc2e086b312c61cd47d6832b1fcd48ee036845708aa1164802844d1fe6144c700909d91fe1ca20d7c45708b201b408e8455200a11347f9906f1f224aa4700929311fe033c06081af253a06841238dc90ac541be0cd85170ac506be0f7856501da06bc0aa8fad0f0615dc3f9909d20013d9e0d0824c911730a438d4689889a116426784d309b2047406980cf00da00944458ff11ece48ec2e0906f0e5601b40378f9b00e23f3c031808503ea0cac7ef87351fea187c344523b80da37b447f895c9ecf01b4226806f08b23e6c22a8fef0ac6468c0b4819b1f6e3e1c0f780ed02aa1e0c3f98f670aca06bc7d385771fda4276204847a9ecf01b40378f9b03de033c0128f6720df47647d34f67810a48ea4b1c0cf004a46040dd488b8052006444586650871222e22a88ff1116400c4b689629e3b1cd416c86b692db1c247b049638dde23fc06980cf0b8225762c2872892b7018c1bf887302b123fe06980cf00da1c8439185c10d09222e2898dcc903f207c7b481cb1f49207e0e681c51ecd2076784855710e10476943871d076a4a1c29e80cf018201c4037927d02d209343828555075223fc940895d111625642e5881f103a0b948b7896312da41bc2dc895b232605b408e90a5213e427430d8f1c92db25b493f91c692c705a4445895d127e033c060824d00e201bc03692851f823ec47dc8f950c360dfc9458962a503033c0608169049a009400c92a1253a4aa40b59281120301b495648ff819e03040b4824d120223fc950929ca55b3e4422b8f889c3300540028e18a5174a2c7da52a980de01b47d184571f394a86037846d08b242ec0b890f0a53b01b47e084571f7149f61dc927ca53317842fd52958b0e39ca7c3cf8708b2118c8424f8780da1fd67c4844d1f0d053e0a8814f0fe94a4e036929322ba11b47fd529388b2115c8035291823e143a943c3b9250e4a4c1da9290a00701b4801845922ad4a4606780c1049a01b401480190e0a1c7c3348667252a4a5c7fc844d1fde4a4421c529780de116485b817121d94a5644c84d911414a4e1dc9287019e0304037806d004a006444683b50762093444590a11f7a05b4382906d1ec2051a943c3b90e0a4a1a948c7051ec14a3e038806d08aa11ac7e8528da72e0cca943d28d1ec24a1a946c899111a3d8429f8892a517212431d4f6180de3d82943d2870a8e150c4ae528792f615344ac5285819e03040368169043a09347df481b90360aaa85ec5150e5141be1da8169004a006485e928120dd42f603790bd2172428c22e888aa0df05b40b8906ea5030ec40a3527f92da0f3449f527d87620ed444148ff9206087447f488b92ba223410e893e9107222c1de8882a4f31ca42c98595086949d603885e90c711fb63b087ed08b2110c00380788e9b1d343b8527384a6) (ReplayFast.packedGroup 6 0x1ca2344c06d0d11110606980d10052497491e808082ff118c795414f906e11640a7817f088220dc23580b91e76118c4b6914490731c447cc47dd80e243dc81e803f060620e43ee494b83f64afa41bc44102fe053c036883712e23fe422f8feb00da252c6f8872892e301b441b84551bf211347f7896d92961ca24adc86511a9252e01480190a32240e2c684348f871d3c3e1490187c63f8247fc7010e3d20de03786df0daa14da310c0d100da009c17a82ed0c423dac17b8f6e8c430bec1818fc68c3b00a400c86ef0dda10e22e6c5170c391106220814f00da00a400c88370b9a1a14226819b0c423fc22e6c14f02fe110441b85cd089a066c06980290032240c28b84350c3a49744808081261e23fa481c90300da12443944903804a006437886ef028d2406069807100da00a492e80bd817a18b247fc06d091a37943944837888201b40bf8ffb0b9a1f866f8868989961ca2220c463029e066c0a7817f088217342a980b9004a006473981468c77116487344418172116422046218a2e187421a4441805200648a383818a2e10d40cd861c832b1bb48c0417f832a116470b81950c42263408e89910c960e040a7806d02fe41bc294417f9c2e04744c88621131a192c1c0853d0dee1c5442d878d032a053c837819b113205fc0c0844d03de04744c8898d0c961bdc38a885122de110443c806d00c6267c7f8861f1fea0b647ed899d26ca18ec39789928c7707bc39587351fbe0dfc1fa83d48c430e0408e814f20de385c0a781950702188431f84590a7a04744c8887900de01b40cd88990c76267c7cd84b30cbe1c6c42d878d030207bc32d86888c7711340ca462188b204744c8806d20de20dc294c44d1fe50e060ca84590702385c08e899100da188431d898d0c9614a480246218702065470b807100da18fc2948fd50c4218ec4c64621823a2644310861f0e2a25b44288eed13250e060ca8e17023a2644036897b0a8a1f841c088a5889a3fba1c0ce17023a26444bd854500da1f8420b87e507011f8670b811d132225ec2a2819508a611744bd838187021c6a0cace17023a26440a7806d032a1f844bd8545114a23b63148ff8914b04740cd85628fc3053c3f085151f9122860368991106e3ff429e8665131e1c6c42c879d05a60b6432d86111fba26342ef86ab0dee188a41bc64b0ca2194c4c68989114a263a3f0c06d0fc214a47fc47e1832a14a4314c4632289093e2c88d6a832b385c08e899110f2053c067806f00da093c3148517085610fc4c486510a5245647fc9157216e0b4c20582d9225e0654876929703de1f843fb8899257e0dec25b83b3227621248ad4195819e03040ca8247049a070c0ec83ef10464122314c11d1322093c43c88ff00de01b4014801912f610e42a2906f1ff242dc13782d3081619944c784d10fee43b40ca861c8a53385c08e8991029e154444c8133026e22ec1e288ec849f00a400c8971086e14a40148019086a145c21b897100da3fe4127826e8a5301b412787d8887f01c49479118881711ac883426f88d611b48ac424f89aa102a0a7c26f029e01b47c4846d212211ac846871d1f0e3924238824f0ac610362898728849f385c0a7806d1f1211ac137883702d201b47c4846d212211ac8468f8700de414c038907708e200a400c83870872180c12784d1081719944c7426f829e01b47c4846b211a3924847847104dd0e0642982e50a1d0df60368f8908da4244235908d1f0e00a400c8435086e158444884d50cca2282139c59102b313ac290414f88b201b40a7811d0ab23a320a7c9011c2e01b47c7814f04e6264443c816900e23e040378f7901a2033c031863f0966115441b8f8d23463df40f7895b02b20df47c2837b12aa3e4a139c06f00da3c2c2ad81a4829f11540368dcb08e23e342928529029e09be2e68728829f01b40388f8100de3de4067806310f222644c889010966115c205837d10063e4c93b92190702188421f871510b61e340c082d91f060b4c7bf814f04a6252c15283f506f621247c2414f90f2018c1f783a307560cc448188ed04de09cc0a7438190f20e044c6440b80de01b47bc80cf018207ec0f78f85213a3df21c0c06d00e23e040378f791b9611c4031837d07023e4c1ad862887034a9c951844b00261034205874707023c5a1bec61f254e4a8c2258013081a102c3a3838106fa3c5e38a86c910a13c2e2e88e8d88aa3e3270bc5c3013126862f4860c933f01c40368fd520de3f3a4c2c6e30dae14da30ec0250032051c0a180f78de2460207ac06323da200c40487432432188430e80f501ee0a94364814f10a21c54451463b8e1a3d8231bc63b0dae18da421c5911cf11bce06780c11ecd0e1e01480191085076e007844a835f06bc86081cb206906be0e681c520590266273846308d606bc08e806f013205a437981db252e41bc859817121cd076e47f811d019e030412381db1d2e37341c34979a26a0cac86646f3813205a4273846b035e04740378963103a25e40b686f3216d25e60d784e7013201bc2358963103a05a408e908d0de71bcc2b1496382ee05c4829481d80de427c0b690688de71bbc47f80cf018237241234387805200642b1843922890266273846308d606bc26784d309b201bc01480190de6207441b809908720e1a41bc0d300de01b42ab84eb2006069474d91a88133)))) (q (q (ReplayFast.packedGroup 6 0x4b4c3ad924f1bce43843ae874f0efa00f409184fd00e243640148019004e118c236863b21e20e1c21c90d70bea094c13d82f505ee0bac86d40bb817203e401e807100de05dc1db83070ae202ec0f781f1215242ac231846b08da026496990b3216e42ec3ad875d0ec21d9438e92630efa1d3c3b98781044e1dec27e8123002203c4152826513221584451477b80de01c4854802900320e1c21a8439214e124c2fa825309be0cbc13d457181f202e40bb803d01322272267c4fd02450c1e04c80f908da0edc05c803d060e133a04cc5c30131133e03782d921750f460f783d0876f00940e180cf017203e423181b9076d0f562898434876f07140e18177018201c40378063003206bc864909b219a02c40f784a121a602242588b6325a50c1e0f7889e823b026445d40f980da02e407c8fb9023a170c036806f1f3a07bc076816b02aa4a0c3d08df10996033c0608221038607340e28f731f5237fc394411d80da01bc7ce80b901f23ee40f780ed02d6055494187a1013208840e181cd023a3dca04cc5c701310476036806f1f3a07bc076816b02aa1e2493b91ab00c60c1c7ec811d09b2134443c899c860f01b40378f9d03de03b40b5815525061e840678025010e3c242678221037207147d4411d8182006405782f500da0c1c1998fdc81f301b408e8ff900de3e74076877b0de60fbc036806f1f3a0ff47f081fb00e23f441bf815b0f1203e41ea872b076e15c43a3832b01063ea40e88f728ae301b46f884cb01a6033c25a84b11ff63fdc2e085710e511dee036811d1ff20edc2c7877a876f0684038806d1fa201bc7ce80cf018200940d482451ff60ff47f084b5065606e47d4411d80da033c06080290032047427e853f0a0a15147f584350f3e1f843bd858d0496091c1db89908fc301b40378f9d02de14f408880cf004a069440488991f5214e42d281ba8f3f047427e8029003201b42828feb086a16543bdc06d0fc10476036806f1f3a05bc088811d0ef63dcc6f884cb018200643cf80b10e5201b4251845f1fd52026036806f1f3a05bc29e81111f7206940e2887c8f3f01b40378f9d02de1dec7b9853d02221e7c0d288930b2639e23cfc06d1be2132c6c8477b80da01bc7ce80ed10123ea40fa877b0f3d2026067802523b1047629e806f1d3614e42cb85a5023a25ec2a5897e8f3f010c0e581228ea300a400c858b120518860e6879e8a23182c1c0c6e30a41070630d819b9c5a112c007814f802a202205cc1c10172383c7c3897912e2053c2cb806f00da018c0cd871d0c42158c1c085111e5a14ec38687091eae3d847ff8feb0986171c43c898d1326228433e898908361d427b0c1c101723e1c707897103361c740a7859700de25e42b185110a761c343848f570c423cb4038806d089a171c7e78ff50c3e26327abc0d301a21a8a796c06d1e173edc2268fb89c1f01b454d8feb08c23ff254dc4570a5118860a7859700de02e403681c11f0e25c40cd80cf12f2030412683fd1c1e091c0ec81c308020fbc1698a9b097e3c2c310844d1ee13c2e2268fda8c43020c031862123f12a6e0368fdd1ee6208c7e54979817207044b8814f1e1625e454d87289e2f165c2ec4f0b804a00642c5858f1f0e066c0a14eed80de01b42268f9a9537165c037937e92f301b401280190de21bbc6e5819b028d02e623180b8913f05c444eca9b00ed13a6181809a8173116405c81c112e2053c8428f2b08da227427481b121cd20ce1fe883289d312d4842819b00de42cc0b884e8913b12d40cd806f2166227431d85c702e2226244ec071222a01bc85980cf0182093412383fd039e25e23fbc63f0c96194444f889d0bd2182a285c8590e3513a60fe853d0b8615642a988a311261c6c42982e50a1613a4272859d82aa16743c2878a8383006401481c112e201b421a851708e21736289899e8383053c2cb806f26fe25c42e681c0870301bc03681f303fa3e520e0c14f038212fc4b8806d08b2115c7c8838108561fdc2e185c723463df23fbc06d1dda18247bf806f1ef207f424980630fee1d463a884de9ddb020c0448f6309423e2a3fbc06d00e23e04129806f1ef207f403187790f0a1684404872b0d4a034c068806d0c2a19f43508f92870325c401480190872144c03684711b99070630e8971029e01b426583811f1211b484881c10b86171c834837d881a468a0e0c06d1f1211b4848871d00de414c0fe84b500e241dc03180290032070477692a70ef24bac3d492f50f020df421b849309be1a94335861505a61dc4129907286fb17d43049073007e094c9a5827d0fee0a940b4836b20d20dec1bf83bb07fa41fa0e0c06d1f1211b484884b500de414c01480191e2e41a40b881c1086e0df430488790fee41ca0e0c06f20a601b47c4817103fa165c03184930b0e070480e84a1211615e47ab84ed0eb60e1c9a59072838301bc829806d1f1205c40fe84b500c6020c01d82db03823c2a78bc56500de414c0fe84b500c63c5c3bc87850b393c7612982a49e2f030400c80830112021480e908b20ba074425080b09e170b6483d4eed81a6020c044901d24d6422a1c0c06d099625c4014801907011d563aa871a9d1b01bc37186d70a75385e33e83cd1e9117360cd85cc933f1874394498f8dce1b6c29d4971829e165c796496d8f7a3c243ad800300ed20de0368df90cba) (q (ReplayFast.packedGroup 6 0x3fc40fe859c835b1bb4092c58d2361048e272850681f301b4220847681eb1b5439440998eb21cba031c0170172018c0b5887104c9018e04b8459002e045405c80ed022201b404c80f902464a747b4871d05b2158c7d984fd024a124c250897d1f76022420481b1012e116403680711f62045494e871d08ae12cc00b853d017203b402482530e7e018c07a87f90d4a07f427384de824b01b40388fb1018200a400c8437016602c42fa860905ea070c7d7804904a609ec3d287ab0f52498c26e87c5054a0494198837b06d60fbc1dd41238c3a033c0608029003211041238123081a10d2091c4410c3a460207cc0f90ea211044cf40f98c3a1d4403684770e51018e03680711f62018c335861505a60bac7d74099812e005c08a80b902220264091877f0a26187407c84410e5103e6289845901f2024c25441238052034c92e8115012e005c2e6809881f300640148437012601b494e860905b23ebc18a8fb30606233c26988cc8133187422c802901a6024c04c925d003203e421a40998052006421a80cf018202648cd85950ac6091c38e929c813300a400c84a90869005e04b80b9022a048c16d84b300e201b400b8fd3011201b403881a11f6207bc0b48876802f025c05c8115024606b416d81a102d203b42ab801703de02640aa92830f42088200bc4b301da034c068806d00c63eec94e808908120e1c7d7804904a6005c78487f103fa07ec25e844b1f7e3ed47e1861524d9088611283c104410bae1298dde85b706b408a802900320b6c2ab843485b706b424984a105b60bac05c8043024604540d0816905b24a740f780990c410bae091809700da115c16c8f7685b706b425081150246068403682db01063da404c855b10f10b6e0d684a1093e124c08a81230342025c05c8111019e01b401282eb1f663da4259929d05b607f40fa8fbf1f4a15dc0f481ba85b7010c036806305b60c0c0d842eb82d202e4132c0ed012e12cc7eb424b8aee06ea113c6d10d9614ea0d8c2d31f5d06b60368123012e04540d08f2d03de05a405c80cf004a113404c81ad0442070c0e281b91f4d06b60f780ed125105661bd881082a707340e29030822b0454091c459012d045604b84550246045403680b9022201bc0d28fbd012e113404c8fef11321d442ee411580da025c2268fef022a025c05c80ed024601b42598153019e030412581591e12033c03680b901da048c04b84b302a603041258df90cba07d47d581a983a61ca20acc083010a3dd40e88faa82a701c40368fd500c60ff47f1837f03f649ec43883a510e5048e0368097114a01b405c816b1f7a05a46fc865d019e03040148019022a49e412341158ea220da07cc49f0e5103c63bf843481df1d4439440bb8052006425183d4813707f40aa4097817603e40788097013611ac897409b812e056405d80b901f200f4014801901de05b4076809b04de10fc969875b0eba1d8c931877d0e9e49dc169840b04a61dc430a8115087217d4180827a822b045406780c1003213f42158123038602bc17a833106660fbc3528245077219aa08ac0c10052006405884350386133a04dc26f01de05b401e843f25a61d6c3ae924f253e1d3c169840b013611ac824409b84a600a400c809b0606124c13d85f5086d026e013809b09d20bd417d868905d643e2077c06f08d642da04bc1590c3a02e407c80bb01e201b4265806f0342099438e82d3022a05b485590a702a642b404b9029036206b40e880ef2135025e037807102da42a40d0803d0182018c0418303012e070c08b81a91e9e42e43d484b51ea1025e18182531046025c1f7876b0f524bd47a782a506d60dec1dd41ad80de01b4265861d034203040318019036207440d6909b0f321e5c04281f724ee267426884b1066642d417a84a1016506c606780c10362091a0d6c06f038607440d6909a82a701b4265861d07fa089a04bc303012d045607c80b9017603c40ac82650e3a068429e803d00de01dc3ad924f060e045485580ed1bce3ce489286f30c5217441bd913103fa054a183c26505a603c401e807100de42a488680ed00de01c485481a110e2018c03b875b249e0c1c88781fb0f7a133425888910fba128488b430780de01c485483fd0c521bcc1bd85d102a607f488d4115914621c431f803d00de4b4c3ad875d0ec6493c931874f24ee0b4c183837b0df21c5442c879d0c521a241298771022a42b4076873f0bce188c437827d8d560efc1994115a4c6094c3b8887100de018c1bf83cb0c46179c2f0873f04f609f40778303022a426c81481d110f90f2e43784b707961ef2344c06f214e43f40768de68c5303440678f10860f221c1d183a1110509960d0826502da21c418383fd0de61744236816d00e2018c88e915d25a607f463a430784ca01c4236911d129644f2132c06f08da42ea0acc0f90ae202ec07c80b90222033c060826503420c1c8d182470b260562183c0f9017609940bf8306876f0eec169837881e30edc16c80f08ae3118c2369148876f0b6413784010de60c1e2e9868884cb11ac314422783621bca078c61d1e86119c79540bb81f202ec07890dd08da0b6487840f1817202ec07c80cf004a03c40e18227037206ba113c0b901f202ec07881c30222207403890d925a61d8c93b80c1003202bc17a83c1066103c6037909f01da044440e807121b2) (ReplayFast.packedGroup 6 0x3f5621a86109fa701640584fcf865a0c3a7e4c2b50c713f1e1a48fa494c70ef45314b8f878a2e3a7e1c7a70a1d3efe298853b02c2158a452ce9911493eee20a85f29f6f2f141e28ad09f6b0e1c18a4fb3882a103c332860a95430ef45504fb18bd2195c3064a5d94ba0f045c54faf86921aea7d5c4c70d453e96148830e9f4323747ccc3c511553e5e96d8b809f2b1c8438486e89f27086c10b8a369f1f1c3431e4e7d8c9a19445d34e7b9cfa39ea44ec89d153d3e1e7c38d250aa228da7c3c54b0a9e285a410c5cb10421c527c2c26f1cdb3e145b9483d8b2210b473647cf907a1f3c9124f85877a30b24b4c01712d124fe00b893e9f07035c0b34f81806200cc17980d9242d3dfe11e88369727035406b8b929efb082c1f44f79806600840a34f7789ca02b47bac5411cce1c6a4cfc99f16ed3dc61de8c349edf0ef46194f6b877a33ea67cc3bd19f13da62a0871510a6399c41486c30bfa3d9e13689889ecb13d401b4f61877a333a7aec11f1d953d5e1a483149ea31bf41e687309e9f08a406d4e678b2a214c1728e669e8b105c3d0496f8b1a25ba79cc70d0a613cd62868f2d8f4e20ba776c26904b618325c9c2f3006a485a314c6f70c524802435ca6707822e4a42ac85510d53a462a085451a4d3a26323922e9d0f1b8c36b85308d8f1b1c2844e7d878a0ef45534e7b94d60f045cb4deb9bd625c270cc3c5159d383e42987169b5736ac272854110092aa6429871a92b32aa44ac4dff89ee03f429d48a38cce228a44fc345113d37ee37d867d0e5d379e6f38d809bd70f141de8aa49bcf19f46bd4aa9878a0ef45544d378cf21a0469b4ddf8cf21a046be49bd8242047c4de4dab89ca480a6ccc4f70dd1108e29d853102ba158a137c26f084535fe1e4895a9a6b13dc0b18e8a9a5f3a644294c7580c210e216ac2d50d752e361e28a7096df131c35b4b63a3a6143a54dc3bd187d2a662a0850e93f7047c4fd4a5f86960c524cfc3bd1861264e06a824c932319dc6bf486590ca1c624c6c879170126261a28314887f10fc69e497fa2de235a4bdc65b0c1925e633c91de92e329a41e08b9490db1e8c436873092b329b41e08b98925310bc481c29d0c21215642a88d491c71bd41b7917c91af19f47a448cf8402036a466c42f095922ee332860c914b214c90d48a38522184a21ec43d0bf922864298714913f0a4418a487190ee21c244ec219141122665c883c114c9225e00b89589127224c1e283bd1531224e52f83c117192246380873a868f0d1c18a488796f6220e1e28a8690fb0f145414879878a2a3243bc3bd078a29f2439c6f50df22dba438cb7110930f0452b4843802e238a41cc53f0a822ea241bc58f248d207e0fb8d98812f190c04b481d804e3a5a404c0691ea11fde2ab883889d3011427447ad8cf21eb23f2c1f924c11f86377922a8fbb13047ae47d98c863cd23d5c31b1e891e962ad90648497083412547a18b2a3a3a3c0c3cd238d034e109884881a302140448e891d0e021c73e93451cf64d4c74886dd0daa1e02014c723037e00cc91380d7242e082c0404027804e03441798025019e476c937806f00da11d41fb80f3099600a439180d3242e18b425c872103ea020433d83ec879708341e5479fa3ce122c276840f0a411e6630f85fe8f13132419180da8f03187c31e89248efb0f2499c477b877a242a3acc3c311891d461a284028e9b08f49104749868a4ce239fc3c311ad1bce8ea8001001e3c7a36cc7090e711a6e07e801d006610e434cc843086d1a263de800f088518a671e87188c431b9431c461d880e111a2ffce190e99179e26482130e6a17022e6c70909e616e4298459d8b723b3a2bac41f0bfd139e1e283c71609137609089d70a8a278a268c9af135a15144dd415382a640e486244cf8b161472266c64f0c92194c6d544bd88b215c2220c43f1a7619dc69f443f8cfa19e469a426f84de1f92211c26f0fb24012206cba11a260484558426f88b209ba205c6410c9e193469c43d59a6234bc69643cb821a15d21c3c0dd1bf50df6276857a860f08340a542eb8be200da16dc2610e910996105838f03620414718819123b213cc93287090a61060e10180df0305088602684610bf2108a0d8c105260104762c7872881f303f41c58dea81df1a6406c869a81771ab436c40b980aa1e4a04bc6f70bc248dc38b40198c3e1dc200bc097002e006422c806f00da11547cf401980de01b400b8475012e03bc00c84591b9e3e5407c837d2551006604b8459042a03bc00b809701720444037806d0052006405d8f65039a06c407c8435023a144c0f441b18172005c037806d01763d940e6821501de044408e81158b2a07a205dc06d002e01bc6e7809701f202ec23a872881df01bc00b806d08ea025c07c861d01dd03e622c8eec802f025c22c801680c7164429040178172025c08a801700c606c40b5822100de3cb42e882270172025c08a801700c606c40b582211e5a174c07c872883a3074405842218222033c06082210ac613ac2908593048e3cb20d8c063002e045404b80b903620994110856284cb044406780c100da009400c84eb0a42164c2c88585048e21f40dd80b1103d0886036871d153506c600b81150362156445141b1802e018c3fb81150a7a02e4076809702221dfc449871b10a60b9422684b30246170c03688970b4a))) (q (ReplayFast.packedGroup 6 0x202950c1b725410bbe18b82eea6333ecc2455317879245d298ac209020a059a82ac20b23b1223682a888c804f009c0f281e9011a48d407f930500be020497ec40f006d43a68748c490a8a31a2874c54125f9433e24785eb081e1842850c3c316313f5600f80351fa941567cf906d1f1a05c482a4fbd869a0c527cfcfbd1f3e05dc8504fbd82d605b47de476da1d23fbc844876d219d375e25d8dd6a6270d34187840326230c841795235806a00c439191d9246a035c986d25d01014c2e8ab8530a60f0ca43514e8d8a7a14e2211c6d70dc6108c12f8e8d006d4bfe8ab857e836b06d42bd4b6f96de479a962d2c5187d4bf62a58c44a5f7031406183e8a5f31c446cc52f78c1a1b942f585ed06f204ac01b52f3966e150459a52f186c20d8c01b511b8852446a971c36525c54bb61c586e8a5d72cf45a9853f16994ba606280c70d454ac627992b0a5cb16c42ec4fbf8e223efa971c367006d4b7e35a91d7a3ae020296ed2dd1426153c68852dd8a92150450a51738dea45ca04cc6f50131484e034896c8a0f1afc283511b827a4b5a88ad11b222a484c6b952d98102490c99b81e2a5af481c1bc8361006d4b56650868119354b4e38884f706ce1ba2968c59322d200dc096851c9033058429c45e78bce17041088818a59f02b48da52cd8a822fc266bcb9f1976335c29f8cee973f2e7c965c5450a8232c2964c2370bb51bce03586f2a58b0f345ff52c382ca3a2a080c10102061ba2960c0c701ae093295cc5930a3a06840f44f4f84663d3a95bc20507d14ad62ca84aaa56316242bc52af985a134c61752ad849a0782954ce5701b6028441b52a189f615ea94ec5b102ca14ea94bc2910625215642a89768907466c7118483234d4a4e1e18ba6a51f2764516c5511739271651685450a922712516cb350aa2271a50cca2d0a8a152450c4a2d9a2e15445165279805649e2859c70d0c693e6e7cd845921654a2e29b8c1b0a611f362f187cc98571bd437c8c2aa50f0b842378672a50b178c33752818c8a36ea93fcc270e2943e637c8f2e965b43e4596527d8cf23c8490d526f883e49ba93cc01b028e438293ac237106549be20e8d0c9a17107c685473d8b661cf2685c41d1a1539762c78e5d0e6d49b62c9851c9f0747b47c1526b8e1a1ba4175c5ef05d50abe2f882ae89c7105c2714425884a148221ec6790879499633a873690cb1bd4432450b8a1617f2930c283052600da2bac41f1f8615d25b6c3bd16d9497e3288cb0887b193421e48458d161aca285c79b0a1510f621e8845105220ec8ce82fd165d1f3e3e78b2ea47748ec38d4e718df239c2923c715247745ec8ce4f2d9e5a15d2420c841104d02a60548114a46f069c0f1522f8aaa39e2914c03124512d761e18b5c9a9b10746a6443d8bc61abc17c8301087a2cba87cc3bd21f12cb65968b94a4570ef45f1486d90da2cbe2f18670965b0f0c5974b01965a0ef45804b2d965a2e425c5c1110a1d2ca659483c31715422e20f908aa453078c0f28057028d45ce8b98718a427153468d520d88de480252cc6750b2e2962901c3230db147b626291e6a3bf13d437451d58cf24332725c46f1c9547461df8b36a39f04e414f8378a377016c0f351a98cf23d428bec4732401457619786ae9a4f1354693515b8cf21bf43975157898a122a157c2af0c71183e2f4860ea28f1064091513183c6079c06f80b2a25f007c01a8434a24b199414b8612a23b109c308511ba22e4452791c5410a8a152450a4b979e461c5a598cb31172d23362ca80a9119944662f286810ce1445e2a185471a552f6633c9174973f445c666483990722ea45ec853f178920e65cf88390a962e725cfcb9f0a8a2ef288bc54b1959445651d893f943a14fc518484390860ef449f4c278dea1be437b8c26a21f17b41428610a21b152c4eb510789ae13645cd50fd8bca19dc33850c98b264322746c0cf0b823a3287ccb03077e2e5287bc2cd080543be10281e2a1db194c5d150e7817e0324126882aa1c3023404581e6a1bb17b413550db849a07927c1d1e71f0614ea86cc1e303ce037c12650d78cce23fa86ac40f0915434e33c89769a7b135c2698d3c89c7138c28d50cd9e422352864c4eb0aaa146a2b7c1a70add4316207848ea183059c29d50bb90ba45b25ccc6750d692e5e5cc8b96a1731c3c85bc5f10dd1144609985109ad714f46b54c2998521c6285ac4e714d542b68bd8714a15717b4142860ca15317a432b860aa14f1c34374509f898e1ae284ec06100ba14827fac6811fea484c7a4509b8cbe1ae2847cfb3091d3cbe7979224a1174894526d1bb105d291e52383bd078a293257fc59523a1291e57f8a4696630ef45984e7186ba21347385085883e3a62598c3c316612e661df8b0496672e641de83c316652e6658383bf173141fe08c89e4a0f71b2c3678632a0ef16342ea50738eee1fba7e1cfc3105d1bfe1ae86ff0d9141961aa86ba901f184c306842f101d41269a386baa07b199435d47e7a6aa1aea2aec55d0fcd40e6279920c9f9317a43878fc8a06b047c4d64a65877a2992596c3c316592c061df8b00a0630d4c35b41c986aa0722816c651245129663808736949b0f0c5264a47948e0efc52c50298cea1ada529c3c314a5400e33286b29feb1794340866e8f531ea413b4aff87822bfa595c3bd07862caa57fc3c715fd) (q (ReplayFast.packedGroup 6 0xa4430653718b2210ac28d457d8afa00da9b7c68b0cae1aca6b7c4c91add4db638485bf0e75229620c86511149428e0fa81ed03f2428a9abc6ad066d208e1fa882292ef4d5c9a5495d8dde1c8c4ae40dd8b3225da027c04f01b94dae986840f01014da637a8f2e908313942f1841f0bf611cc4205367a05a151485653658efe162c2a9936380be146a9b0c6790ce14d7e264869ea6bb0c0c00a800726b71ebc97a874f0f8a4e0a836c5930a4139d639381e2855f1c341578b53006d1e6626087989c230c8c1794e0d94be1cea0e5c41b0bf507160e28e75039a38320e2c1cb038a384282ed05d203941868109061038e41b282ed069038e41721a5c25709820d2a46dc99711b609d447d469f86521a7a3e3c7730f8d4d663778ed69ff73fec2b38ff6a6af4e5c198534f8372413e00e934e9ef7413c0b88f7aa6ab095417b8250a69f00cc21b534d806a00cc1b48834a1b3436410181e2a69301440a3534781c609328abc40f22ad25ee2f4897a870b019c0348384a51b4a3403d4b538bde18e2397c6f70d021cba4e4d347139215044e34543969a2d4c2a189cca68f153c2a48b48a68719e4797849525094d060ff9317896a47e2597c5e30f361e8c59785fca19b19e498b8403065a433299fc34d08054a563919294a67b469c298532780c23efa98cc5b925614b961de8838a5b320a4172860106de1432955c0652555088624a8220a56b12e420484428497041412552af8406062c12352ad83fa056a1bec58506f90c0618091f89853150461452a189e616e429d527b8ea647f2921c16d02d63f0276dc82910763b6c597cb2f04da0b84187524181620c528e3c3810c2144c613382f28553094c1548f1ca11f1c148474dd78b2e375a7c2c65f1f09449605692b4a1571c8474b4849877a212278fc583264d3aee2c492a0902f161475d47ed80ce49ea26ec11909b90d2e30f88170031004e0b887ed08b246ac2cd801300063c7a19dc34b0676036a44bc583112d427e02f91b90285423e2ac871e8d2f1c1c34b8738a0df156c8c54fb380be10d27d5c5b50bb13a461218a5e9cb31a4472c4d6f863a3d0252fc3dd07b6036a4b4c2430805225e2d485d8911b162c92047e78fce1aca421ce911a2e152c6b7481d8b32471a288c0a114bd12ae02d805f03c1108e06280c70d3d09ae06a80d70d3d033e3768665019e461c14a860d075e0e8437186dd0dca1b5c08e837920de04ac945422d811a022c84f40cf84d61654332822d103a033a116d0490d6642a47d584a4819f19941358595019e478435d83552092257c21790ab084e00dc11684230b5a34d41dd422d8cca1aec1aa855b0baa1774116919e8847395c97280da819f09ac21785950cca42ac4af80cf0856254c30586e30a4204b40ae8843006d057604580910955033e0ae826b12be10bc2b18423004a01b403780c1019e051c126889712d2005c791888c88470574135895f085e165433290ab0a22182c2f584230ac646244c28fb3006d108e13585950a221994217860b0bd6108c8d384a49fcb058c29b4e2b85760e72288c665215609ac217895f02ba109c28885631c563ece0b183ba9c5713dc1dd87110a6d15f697192f88a2300dc9948185811a022c05f80c92559057613585950cca0574215851082bb257c421826b085e165433290ab1c56182c37186dd0dca17ac0ae8fe5006e097c0468091019206142be415d8cca38ac30585eb0dca1b8c855826b085e1654256808b006e049c0ae86650c16165408285eb0dae1b8c7d984a49fcb049c0db815c9f67469c29d4e2b84d638ac36e81949c5709ac2ca91a11c553e161a0868f0d7138ae135842f0cca42ac2138037024e16547c284fb036e38ac75681e69f0b09ac332860d12be1bb47c283a70b2a0f9404087289f0b19941668fb2885f10bc892495f8cca1f4a135c6651f5e09aa06ec0dd0165254e2f584290c15226e309860d0bd610d2303c3bd12a509ae332826b0d750bbe177854b0a9e223a177c89b0aa2257a135c2ef255e181c2f68285055a0d94135460786aa19948988fe50c0e164c7c2843108521bb4847812d04be4c6408e802724860202847c66506a644c47c286070b261bb408e8723211e4b62898c2cd0c253e16957835506a6181c3328431226204cc28b87931f094ae6160839ca26310c41aa83530b260e9c89852af859a4aba4a7c94f0c962502898c0b3226207a4100824ca55f0d541a986070cca184c3068fe50dc60eec09992b88c0f40f4303866506a6182c36e86ed023a4aba303c6650c0e1aea318c6310dd14bf611e8e049d5313942864607a5fa1994376933d0c0e0b3c15c8ea9017a047299ed2fd0cca1bb430686dd02394bf681e8353255f4abc1df92fc9d5f1bb4757860ca6771c3c31c533790724cd61de8cd6a23710c488d53318b26438409990e6a65f17b4144860c9ddb3bb41794993818a264a995c20123b123260f481e501fe2322994c05f028d3f562f68fd482bb057408752afa55e30d28efc71123bd4ba697486b6867b0c4c18a833d05e54bee0f481e502564bea993c5a51d9d4c3e987848ca64b2dbc0405323885213bc29052fd877a2bf26ccc70d1b314bee0468036a1b7081497d824ca13f02fc06490da9f7f024497e44238dc61b5c2f68fbf0a76416c2114fb39f66427c90b531d879a2c2298dc48d261e) (ReplayFast.packedGroup 6 0x3dcc7fb8feb0932129c4b9864512ad24064cb864512d51606279858091c7266c06580c9005600b41d482b712123f441da83b902ce3e741bf890086d300d4019836891830ad41a4865f05be0e9c43dc21f06290e062c8842b070239da42fc7210e0e42da3e0d0ad24491e1e32893668c3b12b4254841708de48222d6c23502663bc22a6c4850b4e15e2282c4311205140618980e101611376146830e881b16e442f42b3883e4892154c1131c01092e22c8ebe838b18f4335411388b23d0a025c8290c01012637680490096044c125811f0552151450b81130092012c125811f05521514159853d0dde4b740e28a1e8567044c159804900961414280824b023e0aa437a92d91c1d0aa637586ef127e1bac29e8a3b04961bac39385dd047a0ef4506424ba7121bc408dc5450a92275a089c0490dd61bbc378811313b228b45e241138226012437586ef023628c42a58a1282371bac08986ef0a9a153c68d411382261bbc02486eb1ae6289c2a892dc8227012c024853d0222071408986ef0786271c08d92fd02df0ef4502411b8dde284c3768a29043e02b45108433083611ac6f641138dd61bbc638811b022605e40b7804b00920acc08886ef0aa2347437a88d510a21f4415492fd04963a0465642a98dde1bb468983c3166a087c0568e0108660b4c6f68dd90bee238a125c72703d2092c7008dc705920b4c16c80831bba37646f2806905524d7478e424b85ae0b4416e82c71cde08be7898ec91c5e1f0477141c58e4e363a03fc23d0bad012e02486ef0dd6012c03f81c5024213420e2c07f0de21bac26e89a480ff1bac3788549023e0464535404b80921bbc378938700960f14947404ba70e1bbc4d78551155901261d982b3009201fc02586ef0dda10e4207816905ba06740c68f431e9a3aac7378089097221ea025c0490566012c16e845f1e65012e02482b300960b74799404b8dde1bc4125404985661bbc378804b038a11ac2068169009608bc02481c508d601e43ad92630dda1bac37786f10cd60b24169824b0c2a3b549398ebc881b3ccc125c5050c39071637786ed0866124c0b4846b0496071475685ad0819071639381c50951092e29e86cb0da2062c29b41c58a7a044439386cb0dd61bbc37886d1034a17740f488391e821e1c29885410496071455647879a220484557461d973a0ef4656404b8f0e012c6ec822f0dda1bac1598e010cd618541648ddd04a61dc43db87f11bda37c4782861c80971e1c6ec822f0dda1bac1598e010cd61854377843309260b2416c8ddd1bca094c3b887af0f6e4a7c3f884e91b8e016c0258df08f0f0acc223c2d31c01012e22a86ed0dde18742238ded080a10e2024c2b30dda1bac3778005007a010c02580491c0237b46e38dd90cd63ab415f86151be237d46ee84b908aa1e1c22447e3a49a1f8a2d6c03d0b5a1724258892a8b5b3cdc2e484b31255103602d86ed0dde3a7c6ea803d00f21d6c92692b5081a3a8c250843a881b10142598442847f125c495422f8766230411f853d0e4e1b2c3689383174a16b411780db081a14d40c585d6845f1c9c11785b10bad16b639385ad0ba92e9629e8d28881b23042cb8e7d183a0acc29e86eb0de23d3c33a8d851cf61bbc378904911261bb437786f10a0a1514090840d17564da45d250498de241242a28e6ca0931bbc42a8ad29e9f0d0435b4f418dd61bbc3788d1b1752048455c4e7d874e14f44608f411e9e4e0c73e4f4f81960f8a7a0c727045e084c2eb4e7d918208fc73e4f059e0a3cac22d82dd1bd93c16227846505ba37c273ec3e51cb220b273ac5bd190134a636586d10a6e058482d423f8a7a2304393823e91831bc437586ef10720ecc99a42b38566230437790e8856711a4159853d0c7e24449c187270baa41242ee86bb0b5a3d025f4c54527212306159863f08d2230408886eb0dde1bc468d8ba90242047c55c8a1d20ca14f49c186cb0da22fa42988d2581ae467a5f4c53d27062fa48248e7497d314f49c186cb0da214d40af904901b50ace29e93830c7e044437686eb0de24e2c69288c11a5214145f48d41175234c420581211572361415987270dda1bac37780c50186031c119937f076607a466b80a101464bac219832f1e090ace29e86cb0da214c429e93830d9e1b2c1598e75099218ca73acf4f01b6083473a42b38d9e1b2c15986389b0b1c9c9c94be99a4a34a49c5853d0e4e1bb437586f10a7e2fa45f08d9d02424e4c5754be99a521c9c37586f10c9e2fa46d1812127262be2694c6ed0dd61bbc6c24d258dda1bbc692938d0ca2194c6ba4d25a71614f439386ed0dde1bc42a285411a5234949c9840c9a531c9c3788e7d0c9a048455b8d29272708dc2ee538b8dda4e2c9c985450a92286c3268a16a7271bb4377938d272315443288a28a71b1bb43778d130c9a34629c5c6ed0dd61bbc9c5938d1b0b35dc6c2864f1a354e3608f9388a7171bb43758a41148a193c50e53898dd61bc44f1854717514e1e37586ef0de22f14518811715a14e16568811f14d528e62a085491471260634986b49183044439386eb0dde1bc487088c113014e0e36586d100de14da9c0cd6f0d654dfe3938f4f01b603840f4423f847e17725cbc5e50cee191c5cb537d892a48027e7c2e11f9d4de61968b2e9b931bbc6e44307860e15e29bace99114128d600f8a34a6e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ba462048bf8a92153c6b648bda22e31c2459c34909b922c641583bf16e122b661b83cd17ed22a661c83cd17f1229e98e8b24912b27541e289aa91134b1465445439392150a442c3eb146522060b287110a6906d62c481b490570ef41e18b0e900b27c41de89d28d07126c24a901e8aeb16cc640455d80b61bb43778eb48293017c0a4452991720c4a284c46b09c21a0c03c44a7894e186430d8f46894f3b9c30b8ed8887726d4566811f14cd0fae4de907f14d90e7e27288050ad10bf61e68bec83c31c1425341af878229fa0a9c3bf0782293a069c4590a51008e0a981af03c20e7c01182fd1195008e069864b0046054c0d781e1073e18fc42283eb077e234a011c023075e06bc0a980d30e26033c1cf81e1148d0fae4a780d2873f1ed40a991af073e0a820d7c0d3124619440d788cb07860fac06989230ca2250444a88e487d706bc1df88c685df04f417741af835e054a17ec3bf12810bbe2c990e083c30d2446840238046054e06991ef126903c627281190a11008e1778023058a231a011c2ef00460eac1df89508047054c00d80f1011600b4011802f05de4bec2ca808d03c204f4440811101a60fac00d802f0876024404789191112247448a89230a92107c2ba8473224609b417e9191118d0fae0a9801b01e2022c0168023005e0bbc97d85950b1e02340f0813d1102044406991fb1232222448e891f122a231c272919308e620043d38dab1016216c1df893d0ad2460c4868597243a23f2177c0f11056054e1f588df01e2054c44a82ef115a0e8444080cb01920f8c819855d231e24f2177c8951219054e0a988a711590b16045808f20d5054e0a983eb01e200ac00d814111d622a447388f508e60b120a9c3eb01e2034c389808b0056006c04691e105de2214454814111de153c0a988b111e2230c2b148b187d6034c32888e4914f0f041e3890d23ea231a177c91101a6478417780f10e26192c328892323c2022c015801b011a230c0a1856302a6223c45e415382a64182447c2951f610fae1e283ea858b0244045808d058a22cc86181cd205d2096045808d10490fae1f580f10116023444781e1114d223e1b580f10056006c44748a7877a0f0c45891af114d22ce048808b011a0b1482f43eb81a60fac32988bf078a22ca461c5910856057245fc36b01e220aa447c82b02810fae078836b078a20ac45f40f181a618fc1f580f1111e230c47c89670c9626642f493730786236247cc0f11186034c4ca865112cd23862c791b091870fac078888f01a618fc32686530c8e25844b285e926e60f0c465488f81a623e432988e485430a8446f40f187d6237c06480bf01e209348d782a18786231a078c49907d60a8407888b92322223a45cc01b005a21fa150c0f107d6006c01688b9234a0a8245cc49907d6022c047830d111f230c1e183bf11c103c61f5802b003618fc447823d02821ed445c835323c20334065802f00361ad435180f1215122e63768721230a4872447c0c9017e09142c786ed23621bb406480bf048a163c06680cb005e0fa4986872887d7223c44a80c9017e0934122858f21c2044409e80d3121a2464444891d117224f476586f7124e20b41df868b118e47ec1f548b992322224768891c912b0e7c3da488f819202fc447808d1e3e091a447c5892311220645c8023011600bc015801b005a050c0a3858925f521fe1a482a0894f155438f417986921ad2069c0d3076224e2069c0d302f2129c47d41af869246920bcc3b502f20ea41dc887f019200ac0b380bf0116006c0468141048a06bc039888102da05dc84c48819ef641622aec3cd11f905e631f855d02f221fe415863f076a032405f908f049915c631f845d0ae105e61da80c9017e091400d802b02820324440889502f20ea40b341798aaa01cc43f81791f3d21fe045808d035f21fc0d7845d111d220600d802b02820244045808d110206bc1628909078a2212484c3b508ba2504065808b005a085c807803b0752388430a861b056e418a440c8a9076a0ef445840d39102034a483c63f1f91034e069863f120e24243da85e926e6032c05f8359059a3ec2484c9070196022c047802d056e0b5c49582cd124e242449f895705fe231a4abcfcb0c363f1249fcfd90c363f32495c0d30116023c94b41af835e4172484cf730c363db2483c7b5121a022c04783bf0622231a481c5e90e0618e415d89a091a3022c047915481a7234406949018196032448048d191a224e2480c7b507c5188636d862091c740442fc901a91a302fc00d83b90f2522061d48938908f13ac2a9853681a7034c22b89108c0f102425c844a894f181c24cc3a30f690fae49189350c9e2442069c0d31272023c7ec808b076a0ee41d8849905820aec1f58fdd061a3f2c17b8880893318540478fd9003600b47e8825725761ebc95e84991f960a8417a93328933023c7ec825701163dcc17f933287d7032401583a90772059c7ce83b1011e3f6405f808b0c7e0b0415d8fdd061a3f2c17b88d10bf23fac84783eb049a3ee2069c0c9017e00bc015801b11c6240424c80d30c8a0ed41dc83b10752059c7ce888f07d63ee412691e1086d0fae015801b02d605cc7c488471ff1034e0468fa901960324048802b005a0ed41dc83a902ce0adc4838f9d1fa20dfc30c8fe11ffe0fac8c780d31ff6260a24cc0910116) (ReplayFast.packedGroup 6 0x403404286308033111400c414f8c5e01a40128109020a4034042880324ee48640fb9019029e3d8c029900f0d564dda0a7c02500d204148068085254e40740a788ea83ef0c84015d01504ae2392012c109018a04148068025005607e40f681f72046403c80c8aa300a60c948138f63202640743cc814f88b6238a084d01d0212409c2249013020a4034042861f0982080c80781ed1c5a053a222c0150895080e02988fb0f323d8a084c09b0e824064084816307d904261018741203211248098069020a4034042810900661cac39a902303f215ec80f84bb0ace26743ba85a2840740742249013040640542578069020a403404280eb088a409c26484c72046407c0fc899d0f2e1f92222c257095e0414806801d0032187c3db88f10fe207e422290230812131480f4445895e031c22287df08aa3d8c35387928e830414806808503ee11248098069126a200c3df80eb00620bcc80a8257103e0f1c999457ba42e122c2c3857a8d430bcc80a4631a54e4a8c80e861f029f053c225462f89824072224c391203a04240838031056e041480682c708923d8a2cfd025057e4042224ce071c12088c81384c10c2a021438686e90c56409422e82650ebd056e0ad91ad25690a9e22c87771ec5088e3178630840700c4179415f8582404a04dd01d0136404c0af8f6308b212cc2ff861f204e088c8058203201e12cc104900d010a07ac04d901300d21ef43fc82112046171c0af8f6308b2136c24989150d4a26743ba80d701aa1854350872b0b3e15942b3901f255649a4020901a82bf026c80980690446402c2598209201a02140f592a72546030c0af818f0f26015480d8173889a30020afc2232016080c80782112046171c81085db02e611540af8a1482e7088c805820f203212cc0b942238446403c259809b202601a40f580131ec61d0480c820b201a021415392a725461ddc22442a78446403c25980131ec6026c15390128e83088c80784b300263d8c04d901305560a9e30d8654844712cc04d901304020814806832b203105ee16e8f6282ab0c1480a409b83d6026c80780530402081c0aa8f628137253c04d81eb02e2402c104821102ab0b2415d900d204640948088085007e407422e84bf2555026e4a080d5058e0aec7b1901112ae1d8c93b81552032026c8058203201e088c153901505ea1d0204dc2c702aa05ec8118961249e206c80782011e2a026a0aac961249e07ac107820b20163c540aa49618eb6253c4abc957204a0afc9a5901092af01f422e901c860311b425a92aa82f7084c103881b201d05ce810817b1ec607ac029900f02e6402c10482c705ae0b448069013202e4044042806907ea0c020bdd02102ea05ec101900e929f0b1c7b149418582405a49fc2c92049206e16080d5202e3d8c80c83f5057640444bb82f505ee1d0480a46a98d520cda036c2c30596405c13e902480a701b4029902080db0b74812806d203909ee3e1827a855707ec033837f10364a9c3a392f500220aaa40dc00b001a206a49ec6ab064a0c84809901510de404495d91b311e90e668058399203124d6259901c925705a40b8892782ce402a41fc2f7107e25da48fc1fd03f207cc805900d201e37dc2e28f62923b0c947048e070062042c48e86e925f21c3415b491d80620c94317838d056d245625a8e9c921b05ec03e48fd8576404247cc1f10f79067e41a8f0281770e4480540538d9a406c0cf901d01c6014c80880bb0ca9238e29590208eef115c32ac2dd204902e612984b300d6031c26484c72046407c0448655201e07cc95392a3256a113422a901b2042068c05c46a7831e408232ac089096601ac47d92b50fde4a8c90c92a7054a07f40fc837b201637dc80645c591f600fc03d875b249a1f7481384c7256a407a110c0e31ec623ec6ed40bb880e23ec25984430bf2013420387e90ede088480f87f10eca1fbc3bb88fb00f63d8c05d82d7098e405c35686550c2e409c30d9013064e01c43f887652546008c259806b1c1623e47b180e301b607ac95340bb80da4084366901b080e409c13e86a7202e0b3c471406d8046038c47d806d096601ac486800f0812407c48a88fd098e247430d9013064e036c0f582072046171405d8908923b23ec2598448921b243448ad02704fa2422486c8fb0966110c47ec02301c623ec03684b30fde4a8c90c87fd121a0b5c80b88fd09c1243695187fd11f612cc26490230b8a1384484c2d7202d138635684e091fb1714811820701b60c8c19390152026095c30d877091f7116422a844d1ec64084366901a91f3021c80a861b268a404a47ac2f70665238e30b901b11c6114477990730ca923c60438e5a91df4054408900c90df239c43748eb8c3e130495192f5088a005400c48e788b21e62437c2d11ec51f167048e070e5109f63e2886f04fa1f1630b845709661f1495184488fbb11643cc90130576405c22c86ab202200fc03d876324ee0ccc1df8336869706340c88f6308b64082132c1eb04ca403c184818b020a40340fb901907fa3c3c419426583d607b40f981f1201a408c80c931504ca404c19283b307c509961329015203a4c540c68f630322408422d81690696409c194895486970d2c3ee80071c05239600c901c91bf38cc29d48d9889a11647f748d3a22a234696e8f230aa2152c51348cb935e26c42a089ba918f)) (q (ReplayFast.packedGroup 6 0x3d8c05d90130032030405f800f1c12381c1bd8711000e408c297852b2042116c6ed807b00fa4044020807104ba067c80d400780a63d8c25f810503e6403c47d80eb01f6001c6de87b6820b014c7b1806508b2121c00080ea81770064029800f045603a200cc019203902e60f7900e80e3003c04d81690716059a037c37b001e026c0b48151124d006600c80712026014c7b1809b11ce02e422c84b3204e02ec80a808f0646036c037900b021a21d43dc40bb80e2404c0298f63003212cc22c85ff0c2a239c81380b9017640641948105021a402c62c808d201a07e4811814f8e6a4c1a086c00f0136382470381f503fa07bc8069023201e1ca40e985730375041604384b300a63d8c22c87b8817701c48098257010e12cc0298f6308b2019424384b300a63d8c22c8071202602ec15287b724c61d6c03d80071b7902ee0fd900b06f60992038c019065a014c7b1810500e200640298f6301360b24812802308da036c0aa901d04fa409c0a784c9098e0adc811901f06f6043405d815b256a000c3f8876501d50556812901d0c2a12bc0298f6308da0064356809b04fa409c26484c72046407c95287ef25461fc493b87fd0eca13843f5807d0b86403c0b4824d07de4d5a085c2f505b5006600c901681d7116403d40198032057c075861b203903ae0298f6301d601c4809901d08ba0b34808810984a600fc6cb40eb82be03ac81380531ec64074260845d0bfd03ae01180531ec6026c18e80db098e407480f92a50fde4864710803f20220ae480992bb02a9014e484810905ba4094029900b01d6407425984570c3613843fe92a325ea2d0a029c2dd204a014c80781ef203a12cc0e040eb80a6403c2e385c911c6408a05cd01d202603ac80880b9204e239c13e810a81d701ac257886f204e131c264901f2046022420482a72492003c04d81f303fa403c80580531ec64ad43f787f124321d9403e80fb02d203aa05cc32d098e407c2649023054e022425780b91ec600fc2e292ab03e6403a0a7c32d204e131c80f84c920460a9c204808900d612bc12c90112492247c086c1fd03fe0e62075c37b02cd01b6044901e804b06440b385270a5a4bb200cc2d92049004e95f9012801f4074259806d20264074012900b001e403c0f7801302e9003e075818b00da404c80e80252016019c02988fb1ec6121c00787ef0fe248643b280fb02a201f2007d01d11f60434813800f2046132400c900d00664ad4221901f080e15dc244901b093e1f12086d01d00da404c30f80252016066c0f78203201d03ae0369013203a009480580eb204e187c1559019063624f480b40eb80da404c012900b01d60ca41919019202a07ec1bf8ec6821705ec812406d80da0c7c80a8087004a402c0338325203207ec953928301d6042c807859b129d042e0298f6300da0c64082c327204e1f7480e406d80324034086810b004a402c07580311c12381c03690270446062c15b837b0e8e07ec48e901880db01b47b1901d05821f72036c06d2039003e082901d01d6009480592ad0f161fc40a7901303fa06cc221800f0e8d04160a79013004a402c0fe901d06f60b1c15d81b31ec6404401f807b0eca041495587f10c2a076a0d9c2c9058e409422e8f62831700c404386a0829f009480581fd203a053c0bacf63038219520a7c025201607f480e80310336187c30d9027204a053c0438e112029053e012900b03fa0064806810b01d63c243a3816902e205d41bd837f201e1c7480c83fd076d0066012900b03ea021403381f70ef21e140a7901303160dfc80c837b03660064813809b12aa408c1f68025201607d404d872b0b420f8c1fe85c7201d07de012900b029e404c0c5837f20320dec0d98019204e407404d84bf12aa408a0c5c18b203906ce00c9027029e404c012900b203a0ca480c837f031712cc0d94019a03a13040a790130c3e009480581f5010a019c401877924321fc400c414f834e062c0a78025201607d4042901d03ee409c16482c7204a3d8c30b8e6283ef0214012900b03ea069c0c5814f01d600c4193867b056d053e80e8025006213048138327056e0d9c0a7418b831624fa0d9c025201602140fa80eb0e8d062e80e84b30c2a009480581f5010a40741638e631ec5053e27b810e82130b1c80941058d0e405404392aa81f701ec00282a480570dfc1524025a03a04240159027063a405c193901300d20414806832920320c8c80a8257004a0214075814f0ee2186c81282dd1ec607dc0b4834b031601f4807875b0ec21d8c1fa92ef0faa03ec3de877324ee0cdc1e9822505d206cc25c87ac83ef04240159027064e404c0a78323202a095c062831d202e1dc430d9025065240643b4837b01360b4c808830d05ee4d5445383ef07ea3074126900e829f04240159027064e404c0348105201a009406c808501d600cc3d792f524b24a9c0d984b903ed00ae22287af0212053c80b831920260c5c0154445820a4034084814f202e0c5c80a83192026095c01280d901d600cc95e925905d206cc33681f78aca485c80f414fa03a053c80981f71ec60194082900d02120c9480c831f202a0094062808501d6026c2608803103e49dc0e1844507de0fd460c900e888b4d54354859e83ef04240a79013064a0c7c80a901900a6403c1fa9355057a40420a7c14f2046130c0128069020a) (q (ReplayFast.packedGroup 6 0x82c78c43d387a6115446c43d391da117c2358fea87a3162c2af85d4876f107c2a09374873734bc38d40f98aaa03e21ccc1c313190e563908dc887273c8438b43898b1e47021a5c4e511d215ac0889236860b1134182407f8b1e01fa1a0c7a90ed50cce2a291468657162c722431f8416489a18dc54721110c662c685d8860f19a484743058bc2191431142f18a8a2292174c3451f490b9e219843900b6466a16dc2db1b761a046e042db8cf219f46db42bf9b7e371433b8dc28573094c181804526b506d62dd81b4855717c417942a7a7021aea152c4ed0aa6169478f8df30a6509362f490a681cf039c12642a38a6e03f4945427d80be145c8dc814684cb0c9415b421192fe209a07cc4eb1cf2146c02f84370066104c20785310a6e08440c3930102ce03e404087e084b30ca439a8213243e0962130cd130a92285a12cc3290426219a111c17107a1088652f936d1cb1080e38385b30d2a1cda0fcca4b077e29f20fbc3c71645026e262809a837f06e40df820d0af107d602f8f79087107ce00f8031028507c60188035225e203c21c41db9736107c5ce412b827204ac17541c180be2d420d9c43b0366046409089de836728ac08b8bc0816b037c05a41a9a2b64b1c912419b90c21cea0c5c1870e5a4db40b3417b88a605d670992b48207040c7b2415f860e45fa0adce69053618420acc29b25ad043602b80b080a70a6c0298ea506f1000e00184cd021a19443258da8821b13340868db282ab16ac0da410d8bea1334940410b806a0bc2082c8290f961b142fe40fb851e3d5a07ac341130103061a686ba81774bc41bc40b9883e17ea031c42d00c502de2f786328137103c90b407d87b2307203dc0330042050203cc0790232047c5344079959e045c5e14071a6be4772037c4ed0dea3a6c290853d082e1f02036c4eb26e1014e21484310a324b5a00cc36302563a4a00ac721263e0fa2009c6cb01e9004614c813f06f1003e148897a801b12d40ff87bc80171284862400793ce28041e689f080070f543ec840b1a81000649a80012026002c003900b003203140298f630136000c0b8900f071a3c42001c0072016000c05c800300f61d8c93b875b249a001c80581fd2046002c00090130026004480b8015072a0e6c80e800f2022003400c88f50d4a1aac77f9026801f006406080bf00a63d8c0078e091c0e01b480d84631801005600c8003000e402c0fa900d0016000480980130022405c06280531ec6003c04d8015202a20fc47e40159e9608e440840038002404c00980072016014c7b1806523e600e40018041007e1fb480d901106f601e2009c087001b4d1480a4001801a1d6c00087b70fe2014c7b1898720390006000800d0eb6004c152806f020a4072009c0531ec60014075901c801b002c0298f63000e402c0008171201e0ff4032800f1c12381c931800d0f7a07d480681a91e9500360438085001a405480681590549000600580072016014c7b18013202e00541f780010ec21d8c1fe877324ee403c19881ef078e4b9a000c0531ec601dc03d800100e1005600580072016006406280531ec6026c00a807103fa408c80e88e710ce409a03dc007201607bc80780531ec601f447d901c80e3001c805805324263d8a00ac0072016014c7b18087010a02dc80a900d02b2488a009c00b000e402c00c80531ec6039c80781ef24460dec1fd8011010e02144774011800e402c00c80e7201e07bc0298f6300ca25b2005c007201600640298f63203207ec005901701ce403c0b880131282002e0298f6300ca001c805901903f6002c95392f525060054809837f005600449294015802a001c805901903f6014c7b1806500161ef43ad80fb203601c401c803f202201e612c8019018a03040298f63001e0adc30a8fbf203e0afc80e82e7204901c600a8007201640640fd80531ec6019400587bd0eb6003c04d91f31256403c15d80712021002e80c800720160064060800f010e02240069015203e002c808825b264e406c07d875b24c600ac15d90128017002c003900b203201e4809837f1e3a1ecc8d5925280f340640298f6300020b2481286ad08da01ec3b1927707e1005680c8015202602ec03c901b001e021c80a82610112407c00c80c1264e4044005837b000e402c02982c101d201c43ad924f24a501c6038801880f302ec005800106f6001c80581fb0032014c7b1810b202e039c807846302e240dc03c410b8176021c80a80fb0ec649dc16490250d5a042c19940fb80a625247b140bb800e402c0fd80531ec601943de875b0176252480d40bb800e402c0fd80531ec6019400c87bd0eb6030405f800f1c12381c16080e907120e4c036901100e3088480e406d84b2067a00ac00720160a8c80c81fb001e026c388832b073a403437391d900a63d8c003901d1d1611643dc857700d9001e00c80531ec60194007809b000e039c8078015249a24d4038892b071e406480e81f108b21a22038c0bb20260054931807106f61da480a800700a63d8c1828c79202102ee1c88071a03a014c7b184590966099437940158eb6006400380e7201e014c7b18015204214ac80e9023096607cc082401588d62432003d01d000e1d6c92682a70176404c029801924c6003c07484b308860054152837b0611001e0298f63001e026c003816702d20d2c03e400780a6) (ReplayFast.packedGroup 6 0x5c72b491f802e2a8a1a1c0170685247600b919e81b7005c06d4037802e00da48ac01722d1244655c83c51751243e7a29224921b048408c89d69213107c50848fd87822ad20a9c153152a0f1c59348fb91e22a541e28b8891e30ef41e08a5a91df32ec476c3c1157122c665d83bd1751167620f8aaa8af716e4384857b0b3922b600b870b1cb9221600b80d7247d20fe170832d23fd1ffe7a28e988f4b34346a084d71a551e8e2c1883e81731af437c80b918191afe32688ac8d1704c477844b98d8602e212dc25b076a221412dc25b09721a2c94a8b7307862c4447283c514fd1a2e12d8c4b09721afc6298c4518861a2c3a0c5a90b0648743d288028d7f314c35f87a318851afe622841f0e821a2e62490e9076e190c626868b08190ede20f83b70d7a1afc52685fa8e8316a42c1883f246614f46268741189d12e66298c4b04b6211445887ff097221d45f644cd90b249ec20144b98b0e311448887210df24a545b983c316220f143948a7f015a12e47b48c488973005c36586d10b52133425c8e0c8fff22c46298845188a096c62187ff10eb16e490e47ff98a6312c43a8bed0b521be4475853d00fe1ffa475d085114122c6736825b252a311462183a11161239e2a488ac9163312c20f8c53108a2fb437c8f2f189d20de4588a7e8ee70ecc4694569a1d2314a12dc25b0ad22c443b9872101ee2362405c3b313e5096e2b488371016005c8d7849f0442031477c80a505e6096c7de48e58e424604365834911c71e5c8ff825b06430bcc70883210e7115be056912503ce11bc2b748a7877a2e8241bc837076a229a46cc3c316e522c61e28b72914f20dc2b486eb0e4230b48c081ae906f311441b88a598a62116625864d18a120de405856918a6005c62384e512221c841d58b7307860f145888a7f015a46047ba86cb189208f441b80c301ae16d470643ad875a27ca420c0ad06251abe3a993790d5d202e2b487a3985a1c8473680f7035d15a66218c450ad2312c62387a3189d15a62b48c428fbb18fc4224569914a312c6228c4718a6107c2728c4f08e61f74626868b2466229c2cb8123238615a23eec6430e121f723d1c473083e1394420863f11fe14f4091880710021e8c405928514b215a2452c8a51161210620f84731082296475c48b1988622c462247dd88e6107c3ee48cf8b5e233a3eec8410fba3ae2467c0170e0e48c4101873b065248fa458cc4f1896311c6288c5308e6107c272864d1d72422c33a88a6915b421455448a7905a43a2452c3b5110b0ec473648818b2e1d3243acc4b18a62fb462486f9076d21be58883bf1859219e8a8914b0ace4342430cd1b24de34c241fc5a90ba9207e2d487369037107c65648038e123b3c98a91cc8fff160c29e859c8fdf16e429a47eda65607a23f5c03126551f9620384208fbf0a6c18a47dd8b2e49923d6c7ad06f11f6609e8e550dce41b23eac13d1caa1b9c28e47c78b1646c23e2c13d20d91efe2c28e948f6719dc8ae43938c8e0e4a3d6c6e70a411ea62d291cc8f330a3472a43938dee19dc1c94797815a0c5200bc017121d1e2e2c585d48f13178432085fa8f0b017c8dd477994a20f145814777857e450a25ec3210abd034e25e80d31ff91dd63ba8c4309ae31423bac4d309b2318a3b9c3c714fd1dae2c985228ed30f849b642218442297c36c4765a68a0c3a3b1c08d119d002600480808dbf45342269158838f437c81f81c7219513ee3888537130a1b7c37384fa873f11cc1cf457da2d2148227dd1df0af913e639186e909f613e401b45ab8dc616aa0fec14d03de428c0fe90c680e301c404046718e2e214c41d839305ee19c23b0c6f7172d166e52e83bd0b351d7e1e28bde8e8f023c3c4447f88fe2a4a337c4950cdd1d0632186f70f811bce8b691711ea11b167448e3d21f91ab62a28541166d1aae27985348d5301e44dc812113c107de0fb8a9085b71ce46b7873a80ef00f40bb8076857f0b6c15f46a78dce13bc27892611ca91a8620f8fc301711a5610684c523b600cc92e46898db61b9431a467b898e49a2336c6450bc2072a32ac4c7091518ce1ef86968c6313a494492b285fb0bf462a462f8cbe211230fc20526d9185e1a4903c87d716c4440411787d622145698117178d043e0b1810e8bff32bc3288cdc8be30a041478036844b0cc43e382248bdf46e40a445e789d63b4a2e4caeb0c9e2be22e3c5c7270a046408b8bc48b8f28c44dd812113c517161e68b668b57043c17545a3a0e2490c85245a18cce4dca2cfc21d042e2a1a2cec4f30b7216743848df30a69166e1e28a968057094c15c802a8af715cc8e6457799ee0ef45ef45738a5637cc767456b915a32522b0cc3707822a222afc6db0da61b8437391308a9b2e0c1e28a8e8a671b9436d86e10dce099c9a28e110c6906fe0df857e8a5f136426a8d4e82f319a40bc418b81fa062a069c45701a514b6177933080e31c840384173896605ca05bc70d016d149e0cc87fe89c30bd445844258b221092266c5830a99130e1a6830e89831c345a944b98b1a492a250c5851cc1127e3848e74890f13ac9b2420984124812225c4c90bcd112625b920a888b15847704443847649d221dc3db240510b6388929c86cb0d9485c440b81be389a0e8c0df03a1102602e91c887eb16342ee41fb80ce07ec40143f180b6103c250843687ab)))) (q (q (ReplayFast.packedGroup 6 0x15244f9868f090e179c21b9077054e0fd204cc80b0c5e18fc15a8637077a06e440583a70942277c8e5885122de1bd431f82b509821c3c01186750d1a1cc404c83c90b2e4c342dd85ff1eba1a3c37784eb090e154c2f3893d12fe1a6c29a468f995a194466745bb8d1e1a342c18f1f0bb21aec1aa87628373277c31f82b5037218da250ca090ca2280a0dcc9f310160e9c8e5885122de1c4c33a809901ba165c2ff90390372158a157c4870aa610dc2f341b989d61a3431f82b50982008c1be84a1091634d496182af107a06e2225c5b10b76112a50ecb730ca22df250acbab0ca22f8a4f9d25f19cd279e68e86511af1278e5218651143d277e65e865119f521161e28aa49017202c328884493af0ef465c49c9878233b24decc3d077a2e0a4dcc5a52071266e097803691bf0f145f1475f8ebe2a22452c76b153d21961de8898903b3d845df45a78b4e1d32405cc910ca621123eac12d006d1eb61de8b7c802f04b400b477394ca2a7a3b5c3c1078a2e423afc3c516f91cbe3af8ae88d83300c1de8b6a899f133c60146ab89ea25fa2fbd293167515be55983c5174515a6804821f209914e611e90cc8a47107c79744cf878229ca15ecc5300ff133c15e807e899f01bc53f443d882e0e0e2a985e6857b0f141d58b7282671694355407f935e01be099806f00fe0af41c18c490a9e47144f943ad8b2638da1c1c109239621448b78c49189e0eac46c895d188e166439780c10cbe313215ec07f02661dcc037813300fe2fb408486f9070647ac1e483b31892472c428916f10ca207415e4383989231148e5885b0f62085411a8c291d420af62cb8c470b120af4767407f826601bc2c7823d075a04241c1843d10ca165c2a9807e875b04cc03783ad021110f629e85dc875b0e0c62283ad0a92202a1d6c88110c90e0e1e4835326710b0e17786a682670b0c099432f827a0bbc35384ce858721bc736832f0dc21e62099c25b07ca0bf408481330ad2312443285970b32311c2c48ecf057a0ebc73642bd8ac64c5429c41339cda163c4378c4f1ce61b5436e808107e611bc7fa8c4d22ee4d1415e82c3061d02e6056859503c901be629806f106e01bc1d589ae80df0e0c46c8e6d17da02e412d8c4b18a22dcc62a88a5075a0f24037853d087a04cc4f9854f0e92312221ec523015a266a037c3c911aa216c3d88c51087a311c2b7859300de313a21ecc51087a15be08886c104da0d143cb8c432672135c624443d887a1dfc624443d9d4208547788774875b2354428916f0df23b34627438381722fb40848c4b0df2096c62888a5070614f41d683ab05f90e0e09e85930faa1dac13687ac8213096c62a40b998a602e446c8e6d04b6312c6228c5117da2dcc62a88a50dfa0f141ae88d514fe214c4288109188e0e0c29e856f21d10e0e41d88eb1d32310c20b912508de313c33c92848213203427286c925b217dc20b841f020a042462140b998a610f405c89af1896311462883830d7e4a5462146af8cf21aba21ec43d18a515be2d2807e887b229405c825b1896311421e853d0a9243a44f98503846e16942ed443d97da1be462a8c51243623ac4298c431052313c21e890f16210eb64bc8c4e870731142a483ac86b71634739434b981e15244f541098222042205cc3ab017104262ca856e817326bc45280b9075e31144f9854918a502e6437825b05fa0f940849141075e158c2c7828d2202312c6228c530e360e0c429811110523a641bc85f70a060d6c1b1884d0f0a02b405c410984b60bf41f2834b02110e0e38d885305ca23a4623434b8cd60ebc16c82c905a6158c12d82fd10de312c3cb89b9188a314c38d885310a20b9440687d1137a1be41a581111d96342c74c434b8df2163c38683790dce0d6c3728383029a14ec8bb88df0b2e34741a58d22937b303c60a86bf1819042633582c905ba0b4c30a91111fc6042487f42fd85fa30b24dcca131436285c50e86bf142126d65d183c316710cbe6e489ae84b7096c1e2832f16e5096e12d8a7e865f0eac19747ad882e3cc2278c4eb12fd0cbe12d89ae853314843d684f109de0a641438036838f0cbc0e349af835e30b24cec5bd01b5266e2c98e9b0a3a13c43c243ff87fe0b6a4ccc3d91202259a3f6c5b50e751e163f681e684b71c846e4825a8a47164c74d851d0a4613c427784370f0a016c3f64997a0aa100a4cac3db12691e163c2843691b323645884987a62a43624c1c0c9110b03544424981841643ba4b4c329110a066a1a1c5b5068625a44b0473d921a40d21abc3c5155907ce0f9837886870d5c1a14221893e08821a1c34312c21cf22bec3c51555005e00b857c8e8f005c3a34763802e1d8a27dc01709f513e600b84f88b57005c2d54409802e1022353c0170d4d0b6e00b82da8be3005c2f843d5802e0f52153c017054d072600b81c882b3005c0ac4053802e014a05dc0170175056e00b815a83e3005c0f84103802e040a175c01705d525fe00b926a8257005c0954977802e46fa110c0170441067e00b819e92e7005c993496d802e39a24b5c0171a490abe00b82ae8677005c19d4967802e297a4b2c0171d21258600b8e5892af005c97b4955802e3efa4a7c01725a1252600b92f09283005c88d493f802e4b5a49ec01725c524d600b92a8901f005c407492b802e3cf23d5c0170f550d3e00b834e924f) (q (ReplayFast.packedGroup 6 0x4f43ec906d053e0a2a53ccdaf1b5236d4536c6810de5299e1098eee94b33074726882c90d721ac1e28aa094a3083c39d4773877a30e237bc6f90dee308a07dc0a701f50a161a488b30d0e0a34142476b8ed61dca3b2c76505bd28c600f8281248122a64548c9c93af1c2406d8c590b7e14d24bbd36d12c21b62321c64318710d0e39a8342922b35e42a48a42917f2f541e28adc905730241e08a788dd322fc3744139836a13cc75d90c082070ebc34983790272040c15146938dce0d8c945464b8d262df21f6c0c50186031c11c83ed12ed183e5f583bf1611138641584e115f915de2a48ac883e70d840f943978aee183c48a860f0aee194c1cb460f93ae192c30780990e26008c31f8a5100dd275e307864b0aee28c41d581528c9715dc3078a31004618fc4eb864b14a30a54526c9570c1a1b948e7464b8ca215dc3258c8c9463026431f89f391660a341a48687062a0b7c1d7821e93af183c323c3ab03f1183e04c87130c7e191c52882bd0c1e4dcc36e8dc913ad0cae2d2832a93af29442bb8a4d13e60f14518499b8b261da2323c57701321c4c31f860f14a2293415e8a3105220f144f98297068a266c32389d6933715dc4cd4a518aee194c1cb8a4d949a183a14bc797052e0c52307c60f11b127ce5598647156d24561cb864718991da685580ce8c1f15dc3258a5916fd15de2bb800f13e515de3b4857701321c4c15e891514ce0a54307491594da2942145c28b1229183e011863f1282183a536c3ab14cf1da446c4a518ed2054a4f9c76913e524c64988c2a8ed3299c0078a6d0ed22942536c3ab0ca61da44da4a678ed2295e329865119211da63b48a4d8c7e3eba4efce7311664d4c04045b18b620caa278c6ef09e1229e10f82de8ae315c422b84611fd51f4e1e18b0c8ed31da47d882950ed24dbc38987d314991da654483ab0ed115de2bb800f114e277c43748a793be229c528c653149730f41df8b20943b09ac1f649df8756277a4d0c295134128561e68ecc93cf165c96449e3828a00024efc8d9114e194c4da436f86de2d8a3bcc77914ce2942453c577001e229a0dfc583037d229e2bb8fb10e264dbc06782950fbb1f7457e83c514951f761e383c314ad19365b383c3161115de2bb825b0ca619443ee8c90873f047c1cf457781321c4c15e8a6d0ca632443268577143a18fc146834911660c5410f87eda68a0b7a326c3af0aef15dc32689e7142a278c64a80990ca2305c37c811f0a921c6436388530bf20b94948464d8aee2a3c37a8577143a02643898a6d2396214c172864d057a194c51f8bdf1aea047c1e283bd0d8e2ba467b826d068a1e5c94884191ab5193632683490c7e1fb44538a951721229e1de8c368c9b02645fb4577943a15dc50a864d1a66194c6da87ed1ed5193632686511a861fb41de89de8aef287404c87130aee29b445382bd0ca615146ba48a794da1fb42fb88a70a8a0ef45df45f7999e1514659457781321c4c53683b30bee0af432985768bef29b450e83b30bee18fc1a48a9514da2a5e1d98c368bef02642fb4a9597321bca547cbe913e529fe53f8b1a943b28741d580990e2601fc544c65116360264389807f0ca229fe1df8c3684c3241c1304a6d8132299638986510579287604c87130ed20af24f9c099129f1c4c03f49078aa2151451447698ca22874349c3c3163517de5b68c068a2710a44a743979932192c6284297814e226a142cfb505bd02663b48a6501320e84518419f874e158a04cc9070e420264011819f09d61a4c2188429127a1f844b68a2d0a263a5a0cfc099120e1c2c39086ed00461a4c2fb8c1d0b5e34d44f98285052e067c27a83971d1527ce69a863f13e60e3c73f8e8a8bef1a4c04c8a6d06d61da41d38a7f052217da53fc7130ac6026431f8a7f1136016c04c863f0bee0c4c18a83391dd929fe4f98a7d89ee28b23b4c907004618fc3b4849f03921aea349c0990c7e184c30586e50bd6008c14b89070e16058c71583d9052220aa1efc3df0d26499a539c42b0c1529b604c800f14d30e8c4154a5d8b5e1762518ca5d0c8e43b2483ca310ca6191c04c89071899299e1b583c30ef128c6533864b14623142533ca3119322996483809894bf0f0c5a54a5d97ca192c5d34a5987862c724dac9b5170529461e38a68947328e46b8854f145d26d61e18b208bef17dc3238653136917de528864b0bed29465ae8be4852f0a5c14280368d8f1c6442982e50f961b1c1b84a4f8bd617b428f41598a3e05621f5c4eb0aa60faa518c0990c2e28c2526c0cf148d28c604c8713019e0e843e98a468b83084c2e04a2d8e223f92513c43112d927ce011863f101f184c213880e8fdb18fc060406d8aae01b23e9c63f0fa504068de810087c31c2c1f087ec93370ef465a480b8f5a30da3b1d1bd25a51cc61e089b28e1f0f1454446e9946e1504514409981321ba41de83a116f91ba61d18c368c870efc58e4099813219443218c4c8d37160c39440b3803a02ca34cc4eb0a751a3e1be84c502bd06d627981b48d1b1efc9a7837c82bf13b42c2815e8bff24543744581a56237cc2c0451d8dde1ba4392851c8bcf1bbc39184ed0dd107e60fc83c1078e2c3a2ddc0570629147e09f899a89431aec0708482854f1a6428f41b9a6c6147204cc3a30742287440583a70c7e0ad42608023013214f41de84a10a9e) (ReplayFast.packedGroup 6 0xa341a48315058a1bc407d811d0142077c05d856312ee13d435b832913ad21ee1bf87ad01e3052c1cb86f906fe1c5442982e5101621ec54f8a090232143c0788cdd1966106494a8cc490f701bc67983970df21c54428916f10f633ec340856b1e9121ee0378cf3051a1bc4390887b19ee0d2408e87971247339c4918cb290f718a441f846f198a4c6443d489d8df20fe23dcc6f90c4f1e1c4a7456191d611263c38caa87f31e1c12d437f82961be41cb871510a620a40bed02d129d052e0a58799029605f476f43318e4239ca0becae1029601bc1cb833102fa31ac8b6885310761be43e08a2b154505f668a8a6d119d054610e817d0302172c0a884b50f72189c311837f08920fe2198c28d0df2333c2f1871510a620a441d9225082e2c420a5cae1029607e41cb86f902961c5442988290f8a105c9128a7e82970cc42b083970df21c544298829051a1f141778e551e52105c4a7814b12310cc61cb83310df21c542cfc8531052489420b83830f8a167c4a744a595f629b45784331872e1be4146806f06d61294679894d0aa6223444e8cfb01de33dc33e8331221525364a68ce7049214cc65984d309b2331467b859113e60b7423b8e72929b25341468e551e5232cc0a589f0894b0e5c38a88531052489420b83830f8a20ec61a89af0f9a2abc2c884d922d622cc1708e3b08de129258ac15701012c464378b0b997e1f346564b098f9a166a57ccd5b09b2354a4cec5bf13392b8638983ba908b21145ca4adb9c2e360a524cc13182a0e4c52490fc95670b8426e4a898cca27ca527cc1304b6304476d8681182d25064a08c4c949b47ec52647c38dca1f0a022d1090f2e01141608253223d1cf6486873d14b5233e12d8d1c903b20741de88cf173928ae92385e30f82271e136841710dd1ece5158a2f0f661d841c989c714930b8419684dc8f87473c4ab43318bca1d8433b839304aa19c419887c304f1277e332861293670f0453749a387820efc52449a1877a0f0452a496b882e1f1616187c492a70f041df89a28fab164c30891c7221e17ac09d87d492832c443d98c5085170a54145483f8ec220fc1c949039cee230c5278380913b0d24377858b23620f944ef86b68d5b0f941f94011a40e056c30886e5002105668fd8953265e184c21881588a671ab47c9889d19cd0c1633b8304876f15041db41f18da614ca016c02d03e10a2e4a082ef0515033606380cc804f1c9401344ef84b634ca212c4ef084903e638280f88cb31964481417b808205ea0f8c01f03e1044e23681128d4f1a9c9754053a3f6014a0add1fb02b50336066896a919f178c912919d0f9a1e1c20b826d10de2eb243dc47319b921be420928722491ab654f89b3043a2b6a353d2f30d5a152c5a4406f875e1c4c037887b0d4e14f40fc83ad0a861e641df92ca8d4f0e84037860f0df201bc43d88cf072e2b74353879910de4d9c4d08a7e8d4f0e84296813d0d4e183c83686f9082e1f0453f8295128121ee037887b119e3ca4502c9c5077e25a64b485490a8a280a4b4ca050aa232b2467c06f03f121ee037839715ba21ec1368295247629fa43dc06f03f23ca43cc83970742183c37c871510a621ec4bd8a7e90f70e842fa89688f3330c403fc3bf162901be389806f0f32234c03783a1051a003c4678c83001e1c4c03f887b13eb136464848cf872e0e8438d885310521e64467806f15d20e5c912800f0e2601fc4878aa28f33233c03783a1051a003c1cb87130a5a1e6409e85930fb239e420b814b00fe14f438d8853105224624f8cce71247134c66249199232489464184d318b9246664284d318c1233e4f888cf1dbe152457048cf956e003c2b0806f07420a341cb89af0b3e30d426c887b22d5167e4f885510782167c537871b0df2216c3e0878d082e106c557846304e604440c0406f8742003c5848b0b119e1c4c48c854500dd246638989f50aa201ba467cb0b16120a3443d83a1001e0e5c38d885310a245bc48c8c8f17ee324449186f9119e2aca48cc3a1001e1c341cb891912d31c4c57c4919872e31b46378a891232307441685af12d12c2e5848edf15c215244f8c9f1078226a2570cedf001e15841d083970e261c6c570885296130e84581c70d0efe13ac2a982a2935726ac1e389c294e329c41e38b0a95f348440374ae9872e321463683b71d323d146304ae1a42201fa4a0c2ef12812b7661d8ad3877e2c7a4d0c65b13412abe5578c2e956f2a3461d4a89956e33645448c04956f31cc14f8bf0956b2a8c3e04ab38ad63b3464a487b8cbe21ea546c3c115192abe1e08a80868f02941a34aab8156017c256468fa27a3f9c22991388a3f1c34372863c891702ac0afc31502be0c4a1a0c8410f2e057e19c82f282971b9c1ba851e813b057c24580d702961a3a022c49305ea070c056904b008a0d0404e4a21883a106c510487b86921c1e43d87648d1b035c34645ff8e0e1c842ff4907872e286448385450aa2178c0e58a20955315142a88a329547107420d8c56954331cc61883cd17e117fe17585fe952b15142a88a2e92ff1c8c8c484f312fd147e21283610a3e018c4a44a8f8a9615444fb4a898df21c54429883b248e178c93e935526c116f636c85bd12cd28e65bb83c316291bce4e486f31472474c54c49c9959e0f0466a46f393922b8214fc6790de504de09b877e8517))) (q (ReplayFast.packedGroup 6 0xbf600c8551020626ba17cc2f9020622541e083bd13490be600c8551020623ea145c3c114c504965c78a9c82071be400c853d072e1c4c14586f1075a0bf438b885122de0be4252858f02061da4470859f0a8a286c50a8a1e8207129417c82fd0df20e5c38b885122de214c4148713003214f414583ad0de2040c4a78545120e04942cfca33142a28ba252c0190a7a129414542f985fa1be41cb871710a245bc38980190a7a0a2c1d686f10aa215242cf858f05f223843b48d19142a34722cfc0190a7a12961d688d085fb006429e828b075a25a2145c01905fa1294145859f023627622cfc3bd05f913be4ec854113b50a2e37c83970e2e21448b787130dde13bc1de828b13ba266c47089e1142a2792145c397051513be1de910d13b5129600c85511cd90bf617e8804893f0a2c504437f940e152c50142fd8032152461880190a9e154438986f9072e1bbc17c8cb111c2266c38b86f910a245bc65c82fd1d9a32f217cc0190aa2253a14fc35d16e10a2e21e8f2e82fb16543b44151977a13645ce40f18ac64a2a03fc13b025a25b2037c7a112aa4b3a00cc01917f60064037807f02f901be1cb801902a203c4037828d051601fc41583c114f61b147e78392851730246058e890cee1b1442c82e10ea647f4187417d934629c20a8c0f100de006403f839715122fac38d815110a620a41e08a7502fa29da0a8c01900fe03c45f5806f15120e5c1e0859f14ed03c600c807f13422e345b4407f8032183c0788ae100fe01bc00c839710c649fc429883b14922fe45fe883f09aa2fba081cf290de20a3408e8349093e1c8c3cb83e5264901fe00c860f01e201fc00c8ae100de0e5c389810317ee2fc45fa8bf917fa0edc41f8bee81e30064307807f00322b8403783970e260a345448349093e1e5c613927f10a62fdc55a8a4e80ff00641cb8ae100de1f1420b828b072a2fdc61387c0808b49f44bc934121a5006600c829f151a0a7c00c8ad3053e006402283970df21c54428916f0e260544037807f0f860be203fc15100de01fc14f8019008a0e5c37c871510a245bc42980f110c60dfc27788eb0ffe1292277cdaf1b4e385c6d844a59aca358470b8d6686ff360456d8d7a81e30e5c37c871501e2214a17ccca3193e385c64b407f80320544037828b00fd0a7e00c8c3a82a300645c0801925b5011600c804515b9052e6bd8d490cda345a080c101028501160228019156d01161a483970df20064389814b008a01bc146879700fe03f66368c8f11d63182078cae9191d01fe3e28417191e025c64b4045808a0064996404580322adc00c804500de3e5a022c0190e26052c67a8349072e1be438a8853105233f42f08ae1051a1e5c66390850bf625ac6694019808a00640fc4045872e01fc0228ae101e20be40378019078203f40378863094a0a7c54940fd87820bd437c871510ba1eec42d87b10f1a21643a9879d01fa4dcc8c385df0dca105c74981110de62d8c3d98acd116e22d456484d902a103f6162871510a60b9414a87130ac613bc1bf82d90c221f7c37289851d2603f402b896c89df272455684d9159103c617c804515c20e5c37c807f0e2a214c41d801909de190c037839710c645ac16c8ab301e113be38a885305ca1c4c2774643a6e6461c37284171d2604445b18ede89df0a54277856306fe184437186e50dae0a8c749437f882e143c0888e930db61a4a17cc04515c20b1414a801102b210c4214893f0a2e146416e865d1ce503c687e837e80ff0064570804500de2a240fc40798d5201e45174019808a0e5c03f82f915c201bc00c864300de03c2321c397008a01fc17c8ae100de006437c871510b21d4c4318a4b077e2c6426c894080331be438a885310760b9438987c302060a545268019053e0b643cb84dd05c243f469d84d51ac5006600c8295149a0a2c32182d90fbe029c0ad84171d5a048c6f18c7c8c87361c5368d7c85f30e5c03f804515c201bc43d8a4b0c861b141c982f9161d21ee14582950df21c54428916f10a620ec172871305ea29343e1810310f60b6400c828b0fbe137405382e102b6105c75681231bc6338c87e8cde90f7336466a8943128a49f44bc90d3079e4c5a081c28b0ac60a5452682d905ba1f7c081865d0db63a5c0ef8e928f870a54526828b0dda1c24470856305b2040e00c82c505160a543ef8797014e056c897810289df333466a84d919590dfe68088a912f101fe022866500fe45b442982e506fe0a548c388bb082e1b945c5837880ff0114389814b09de0dfc145807e89df0114332837f052a0a2c45d89470f850dfe389804509c2052e3328291149a0eea022c04506fe29fa078c3bf0c8629b4592404581e20dfc43d806f09de011453c829f078236b45768629107e11bc4a684d708e6367c6f18d8c808b13bc43d806f06fe052c27e83970e2619ac022891910c730742d78a5901ae218a48cc563049214cc87a4045808a110e60e85af08864882022c87b00de13bc389866b04b60a341b5837f029613f41cb8563008a13d657c8c9109ae320a277c87b051a01bc1bf80f102960d2427a84ef07822b945368aec89df13bc18a821f0de245b4429882909fa0e5c3cb8433129a1064248811d123113be2778a6d1a5925366af8a6d1ab113d643d828d069222cc0a584fd0e26127c0f98e110d6d127e198849f0e42) (q (ReplayFast.packedGroup 6 0x5445e14129877a25c48d4895880a7014c0fc804f034a04a2029c019009e026c37c83970e2e214c1728129026a1c4c0be8849017606bc2a28052826b01b4389817d1dbd04a609281f9024a04a43dc8a7e825300648e28799024b013c04d8397003204941d78848824b1be409283af101502ee14d837901761b9488e4053822204d409480530a1d02ee14d91fb06f202ec3728928813700641d7809a826f0d8425241258e2e214c41d88290665026e27081370032013c092809b072e093c2ad81ad0df20a9438b429f8b2a0a7a127c04f0b2a0494127829f8e463a5a127c3970032013c04d8125049e01b4007832e849f01b466a883f001e3342092c04f00320e5c14f86f9114a3cbc20b81250aae093a152c9bd0ac2231a14fc019009e0e5c37c829f05490cce2f18f2f138e4672197c6f90e2e2144205883f19be3ddc674429f8df21c5c429883b053e202c2f18f2f145613fc42642a58e2e214c41491c5121e333a0d2c71302f9026e2708617013504de43b8b708137026c1cb8019009e04dc37c88a5024b224c3c388fa81370e5c00c804f026e155c27585910a36105c0d28125065e026c83b41258df204920d2c59109d6146c20b86f9054a049609288a511f6152c3e041378df247140ac81370e2e214c0d28ce719ba3ddc66741a590761c4c66b8a2a82b3156c1fa4137836a023c2db834f0f2e09b437c871710a620a48ce880a809f00640ac8137066607e42ad82370b1e04c470281e3009e0694104834b8ab6140a199c137148e00640ac8137066608dc2c7906f0ab61be41cb8b33165a158438b4333826e291c0ac81370032156c37c8397046e163c83785d70b2e0ccc38b885122de1e0459943338e2608dc2c7906f019e471437c8b2906962c0209bc019075e0ccc37c8137072e1c5c428916f10a620ec00c81590ab6133c29183c1077a166c4b891a912b21e8c5308473001e4804435452382b204dc26783330dda238437c83970e2e21448b788c7235226f2267c617066700641d78332889315144744333826e0e5c0ac80190892133c449859b0df21c5c429882905662192047c08f01160cca267c6f90e2e21448b78853107620a42ad82370b1e363c2eb85970f0220742678d5f205a343a267c6f90e2e214c41482b32455112609b839702b200648e28383099e4314197436f8dda238406743338a520c4209bc153066604dc2cd836f114a23ec30b84d510890dbe44986f9072e148a199c019075e05642c781370df200641cb871306de1da438b855b0b1e08dc8c5885305ca20ec224859f0ac2332c66c8ce5066632f22cfccd5197233241998ce28ac321448b789e722b5102e2058cd4889316942798f390891102e5ca8ce3081633fa224cde3137a483461c436f826e1be41b78cc5089232fa1b7c159003204dc2ad86f9072e10cc1a58ccf172217dc6598419229a0dbc169910486973cbc20d881a826f05641c184170032471409b839721f2229421482a5091e0cbe9ac85b1106202020acc153065e05641a5828b0a9623c21a5c32f02b204942a588fa865f00641d7815900324714197871325c90cbe0ac8019238a2e7a0acc019075e13840a9834b02b20cbc1de828b0b36135c30b8970865f0d2c19744cf8aae1be440b8417077a3cbc44c434b80320ebc1a5440b8bca139437f434b869605641de83ac86970d2c00c91c508150d2e0ac83bd003247148b68853107620a437c8397099e0d2c37c88eb0f590d2e1a58bb2899f471440e415980320ebc2708019075e05642cd88fb09a604920acc1590df200641cb91c5099e0a6c09883790dca1c543088853082e167c17285610246330466d84d3195d167e14d813106f21b843768ec08ac3333465f84d31959133e37c83970e2a21440ac8019099e0a7c2718c3309ca1b242f2800f1871138e3768ec2899f4714618415982a60e5c26786f90e2a214c41481590ac2248a267c019238a0cbe37c8397065d12f611b868a894b1b6c70884bd0e710fd611b83f48943163c3898768893f003c5ea84d91745102e148866501f6226a1d6c77516f50d2e37c894f0f0e2dda143c2870175056e2f185fb09c61b22029c41702b5004602991fb05360044749932308622522197c71510a620a447d8b090ed50bf6250891c82b32c2c6674153875e0062081c4ed25fe0df200cc1030032286408181591416006429e8153078226da0acc2fd0032154408188fd02b10bf608180190a920bf42a88d1685fb00642a881030a7a0eb45c083bd02b3040c65b4153875a4cb2081c153020600640ac89ed0a8a27aa0acc10302a627a40ac83c1134d05660a98103003227a429e83ad13a1054e0a980190aa2040c267415380321544081834b003214f40818551075a1b02081c10302a6281400c415382a6040c00c815912a614f41d682f9877e0ef44df41598206054c4e180190a7a0f0c4ea83ad1355054e08180190a7a15442a7815923a20ef40a9832f16e5056600c85511859040e00c871302060bf40ac82f9078213421bfca9514350be600c896902b30bf417c86f102061be400c853d072e0dfc2c5849f0536240c0ac91b100220b6438b87df10a2102c8b785db000e165c3998a00893f0dfc17e81030df20e5c24f871710a620a41c18417244a1cc224fc37f05fa1be41cb849e86ff0bf4081801906fe0f044d8854b1359) (ReplayFast.packedGroup 6 0x50c3bf851704dd071e20581c6828701dc1c18119823202ec323828d06f21d94160862082330eac1d883af017605dc47783e50232050c22841c79376291450681c7139905de1d5804e817702ec0fc877f00ed02ee1d583b1075e0b4c164817703f2013c1bc86e5057a04641f2853d0c7e3e3c21f86750232324c76f80bb1d3232a437e83e683f305dc03b83ab07620ebc2a9814307ca0af408c852882ef0b2416982d9075605dc1bc836103f20c3c708851e82ef01dc1d783b107562c0c0a183e5057a04642274077876201dc1d5846481ef086c4dd4077875e0ec41d5807705ba0b5c16882c702ee03dc3108e5481ef0af410f80f706f21a2413b804f07e909de08a826b268d03de2b188d303860af41f2821f00a2064c3c980c7064e03dc1fa8a570d16442487a91331046412a0bbc3ab075e01dc16b82d1043e0c540fc407787620eac378807707ca05dc2c9804f11120fcc39441a9899e11047c8417787560ec4287807707620eac2b5407780ee0ec41d583af0de2234c2b184a50cba46044698563057a13e41f282490232183c7f190e3028605dc84040778c2a0ec41d583af05b20b4c16481a90ad6234c2b1865d06d60af407b83e504920464888912721c643fc7f18253007e1dc43d7926305721d3c3ad904304ee01dc9a582f5210205c48f4884f215d15ae2c883e51ce617f41f941a987620ebc0d4856308660f4c15e41a985a618fc1d883ab075e15ac09e87d91caa105c36d82bd009e164c4c386990b2e06a22b5c3b10756143e15e804f1aae45aa1dfc3bf16451146228868e88ff0b3c35d4467955a1674558445188a23f7c22e913488a3119c2288fe088b7284c4848a168287050c1a7445380aa41943c9444f88b6113c229446581de013c1f2856a88b744d47ef845b226d113e232844f1fc1046623f8aa10232143a345c56311a645022b5c8890ad5046608c80068d0743148ab868d0f3d190e89090fb05fe41021dfc3bf187d13e61f2800708164502234d2d5195109fe2348ddf1bcd09e61468340800b09e4002827e8123008401a809109f2479a234cd871322360a22fc64308d2117c22a91488c871b7c230845722891406280830e8bf7128c0af456b8cd6000c3bb450f8ad6222455086830ca2107428788070f4e1e6c42d87150d7a17ea2ebc5d70c8635da341c8890a8a2a82321c419083a35722ebc41b083a352a10ccd570f49085e10c821719dd086e51d821b1419102e2eb840a83ef013c0fb460fa26e3f8c23391408bfb013c44445f78e461a6a2ebc6530ca228fa229cfe308a644ea2dbc6db0dce48522d8c857046e170429d45a391d22b5a0d4cd57049e307c6d18da11b4a06a46ce459f883610745a0459b96ae193c5b243278e4a1c8c040936b064d15fe3909339091a0c7498141ed83da07bc1fb874508e915c67c18033091d15862b39000899f168c0bb817120ad0dbe267846906dd14a6294843f88c610fa294cfdf08b244d227fc4ff0515134626885470aa22b4227fc4ff1e1605ac3fa44a588661292281cd990d5600da27fc16d09fe140a291c46308b244aa28dc6831e4e421a281d06708a641a227fc17702e241442299052899f0dbc22f846b1fe512f64e28b4d0a8e273225cc6e30dca1b5c1518378894b0dbc224449f8426260a224c94f0f490dbe1b7846108c64012220d2431f4510fe2268fe085173e6c231828a881729143278a40851711347ce41ad851606b21facd571ad2134c6d1436fa29a11b47f7434f80be10e21a5c24312c10cbe21983d2864f12b48f34143806600840a140d5818a0354123431d8652287201ec03d00760002152cfdb089a3f72145c4410515034e2b880d2853f124422684ca8537094c15c8770851734dc6a1424f89a635a211bc0d925c106d618e869c835f3f0c3c441ad887e34fa0d2c6410bc21a820bec5af115905664b6893d0fc1054e272908a82a31c2c40f4135905220ec9128e4b2509040e2768103081e15fa098c25b175504a61a482b50cbe229c18a4125864e1ce2027c153009e2fac1de8b66817726cc5f5405397e22fd45fb83b717dd013e0278add009e014c55b406d89e61c243f7405380320ebc029804f2659014e027801900da014c25e8f9680a7013c036858f0032156c6c78d0500a6340c37c839701761c5c428916f001e33f44f38dfa8177013c00c91c519a6331c67a83af083e013c37c839717021c5c4298829013712e496c406d809e0e5c0298d03003247146698ceb0a821be438a885309ae331c0568e670ffe33d4272829f19c1014e02786f900320e5c38991c519a6014c0ac836f198e33d465b854511d5014e0278019238a334c4a886f9072e1c4c67585410e2a214c4148053198e02b40be8e6719ea1b0c2728ce1036a16dc1a7879704da17f2029c6f9009e1c4c1cb8019238a334c67585410e2a214c17288eb19ea32dc3b484190b12048c670404f80320ebc2708019075e01b4027812500a61be404d83970e2e21448b780bb035a04a205dc3bd12e20a2c26c88fa80db0494027801900da04c405d406d8136013c00c812500da014c09a834b077a2e0c5bd84d91cd904d637c83970e2e214c1de885122de0b9409a8237035a3bc40888151178e46a45e1415182a246a45d5844917a105465e68449174d04d61de8135077a054441f849e82a32f5c7bb8bcc826b))))) (q (q (q (ReplayFast.packedGroup 6 0x14149c9b505260f0c85084d716250a4e8838b7a851b0f0c26a8b12850f001427042858a0a144a122c079048a14f41c4804e848b08ec03c858f0dda09144708279009e433c394828381020c741a2815684f3138c03c424580f2013c11e8279048909ee1e18b1e84f3163c52e4265800a26d2122c079009e08f41f783970df21c5442887d122de08ec00289b5048a0d741c283c30eb23b940228b1e848b2e048668ee48477128403c41c788760bca0d9cbc3219a2f1a08dc3c514dd03960728314813b08c41a5407b80f6027203cc1f307de00142fa871304360bd44c482e9001e0d141c3868705be0ecc3328265028a046c4698563047601e47c6907920fa41d401f825304f60cda08dc26503e6086c4c48387068a003c174868705be19941d98005072e1bb42fb811b00f2071c498871510a60b940d983c50b462b3a0d9cbc311d22f3208dc00503e6086c174800f04ca0ecc1708713036628643b0811b078a13442b7411b82362f020d9c0050436003c0f982e905c20ecc13286ed0bee0e5c38d885305ca09145c0876103662f044748bca84cb09940f9821b13120e1c1a2800f05d21a1c16f866504ef00142a6426583e6086c4c48387068a003c174868705be199410e800504770b8411d82e1048b0f1443c8761151508ee5c0876117aa135c5da421d868a003c3768ed70bee1f1c86780ef1629086e00287dc841f0e64561412389aa14bc26c81231a8907ce002887083e3064429d410d8a02043406282f2838f0dfc54a85491a3107065548d1d0a92287a0dfc5450245069641a825d1ba503565f98bef03e203545fd41558e42099c190413f87b61a5a092c8cb0a9e15da07ec39701f90356239862881930354201401182463542002c3b107420ebc002872100221c340aa83ab0de203240d281bf06ea04fc10d800f00ee07043d08124827f001400881550de213ac097813f10be24e42ff41bf8756004400280c9034a055410d828d001e0de41b0824504f204920d2d2330e9616fc7c283e28193001439083ab183a223441880c301920ddc0d281f32622086c1ad810d0625069624f8c1c8193001460e83ab1062083c064820b0e42004437881a505060a4c1b985ab0a0506960028c1d075620c42db83788317016c0af4011876200420b3c523054900460b38011048a165410d828d04f20b143cb801f006a0a1c16c8957069e3a3a0b3c15500220914177813d0586018c212893f051a08ea0a9c45305bd04e67be92b703c904de069825a824b0fd412d40f58d06413c0df406d8bae2182008c3a1000a1c241d780110b7204e4008821d074200141d783b10756071c036812510c6158a008c1550762087414683a1000a00441d78277149a110c49c813706c60dd407a81670316324c65289ff193631946508c7f18e222f4320815283170d8c1b0828d000a1c242c987850142087c0d286990672267209bc3af04ee0ec40aa83a1000a004410e8443051a29341bc8e550316044465289ff192622f409b41a582020b7a0c5c349031503d645980f50abd049600883a10509040615b8265024900461d080050022087408082d305b2062e19881df062904de64d8c65034a31c2080c21d00220b6416983a1000a1c841d786f10e1204dc0c586650b7604020c5c3b10cd6004410e813705b20b4c1d08005075e0ec43ef909f00ae02c430880c7097229642b14137874200141ba86f109d63e54198818b0a2a2612008c2d307420014008821d116604dc1bc42179836085a078ca35106a17ca008c2d3074200141d783b1075608741bc801110c60d8c36d86e701e100461d880110cd509de1d8824582aa0eac03b423b87560efa10dc3ab043508761d583b1043705541df4217a6021cea0b3c16726024db20fcc0af01c30384974415d802a0202017c02f087205720fbc55b1b1d07c69668bf480db16e4384806d14a2066a0e3c5850af505de336894e82ab0eac1d0804e82871be4475412b8ca6253a002c3ab0762013c1df812b000a223c544412b800a0ec41d5804f111232841df834911660b845ff8c9319521bf44368675213611a2075c21701d6087457140eb941a085c55340519e16118c31d400587620eac0278ca507560f9402882950762013c4448155057e03bc88181430bea0dac09582f5149a001416e874f1fd21d7401f80eb227d055602883ab0762013c00783be82870eac1d8804f19520eac1f283b1009e22240aa80ef057e04ac0bb814311ae21a441d88ed0c92450c16c84dd05c243f46504177809e30fa0aac05107620eac00781f68287013c1e08af28257013c1df4119883e139479a92988177055406d407795220f0461f405187620eac2328077075e0ec41d5861501760b7410f82d705a20b1c08c858f009e01440f4837907ca0af4444823b03e21e4c18680550256166c23086428257444c894910105364112028c0510f2602fc211812b2165046605d82d105ae0ebc10f82dd028605dc08c91f082ef0eac1d883af01760b7416b82d1058e013c0a1888907ca23bc10f837906c61a2413584231bde09140b3902b038e172484190b102d643920a1c3af01760b7416380510f26108c31b40bb80ee02ec79486f100ee050c1d583b1009e22241f283f322f210ca0a1c3ab0762013c1f282bd111214a208cc1f106f102ee1d583b102ee23bc03b81190176) (q (ReplayFast.packedGroup 6 0xf0c0e34045808a0ecc00280790266083c03d82250e2e214c41d8177078a025c5738ae5157e45f456a4097878a089438b8853105221442c5853d012e056c8ce409795de10f404b41778266083c112871710a620ec03c8005076601ec5c0817717ba2ecc8be8bc882ef083c0028b8102660094112871710a622342f181771e5d08964468c26841f01141d9800502ce07f643e8549066d059e4e9854916ed04ce002802500f224c438b885302ce1cba022c21b05ea001401283ef00f2011437b871510b21e7439781fd078a2b940998ae683fb1c5442c879d17ba2e04099c6770bca1b141c9862504ae0942022c02500f2086c09982f5000a1c6c4298167111a1c6c42c879d10a620a400283ef008a0f140fe894e82b70db40ad41fd984e07f479783050f9a2b020fec4d5041d0116613871b10a245bc42c879d10a620ec4148b811e5e38fc613894f06c20c14479804482ef20ec5ba82c30641059e4148167078a2bc40bb8ac482cf2f940bb8bb68267001403c875f000a1c6c42982e502660f1443e8295150104ce5bb82e5052a2dd204ec351067e1ed406d4025872e0d4c012865f04363ef41d9821f0ec900961a980050266170c1f7807904360bd48d784c31f7a0ecc10f82930e42223412d81450866390c04e83432626100c2ed85d9006209a41ee831f0e4e009427f828b02ce01440fe822485270ecc1a98e430cea0a4c29e8359080617741e4858b22ea07021acc23104861d1c058801d06d10a4e7218675184e1c5414983c906e50a4e4298829000a45d414980f506b10dce1a9933f048628c4708436986123a3209cc6910e6a24044b285d882670e5c1a9821b09863ef41d9821f0266197c3f641338766160c39187290d9604cc09c85a9100504ce2c1853d0266169498a8ece86c742845bd41038b0a040a15bc5bf089504e610d83531f7a0e1c1d982f50d4a001403c895d0bee051421982b70526045c6e58e411c8e010409c8d4d25190ade2fb807912ba10cc1d98005028a253c15b870f24722efc5d984191c8d0ade03c894f184e1c544298005056e484443e435b90520d841e1835a86c32eec5f3866d02610d6e5af8b3f0cda2d1a1acc00517ce00145dd866d17550d2e91292991b710ce60f281e901fe4152122cc831922135c62e40f5878a2a4a05dd1950b4e02ea03dc58b09da01ec07a8244813720a404d4337878a26a2198ce430cea2cba159c7cd05662e72178cbaf01bb40a406e42bf90522e0491285e310761f3415f8ba6858720ec2a682bf8cf219ba15bc07916ea2ddc178894e850b0f0c1424295883e141c475429391be2bb2142cb55168e0edc5a7409b883e026a0e3c9cf161a2d1c5a78549028504e620f841b119d048e389883907861a9a065c293050502fe1b4925a80f3004400782be80230adc03c87211b920adc15f80bf00221c4c06586110dc64644198819f1459032e15b82bf00f202fc00886ed0e2644bc8c8815f014e067c390870b1b2a44bc1c584fa80f30adc03c80110e26033c065859301de0a546e484e32322048c86786dd0dc202043ea8517050a055c98f813922ce071a14ac713056e02fc06782948247164c6e484e3219e020498f898107d1032e03c8713017e0adc0678011000a0e5c06588d30ac61c6c42982e509c2138c87389bd1cda048c20b861106621b8c516415d8e264cda065c3a7002102fe15b858f2156004415b833700f202fc8c887d5085210c4275871107d6154c9858a2d02b902fe00882b705860cdc8e280790e220e0c1f5877f090e154c4dc90c5025a057405f80cb07d21e4c1ac884701020e2c3f0860307220b7a0aec42902ba056219bc011056e163c03c800509c20cdc30886dd1d2d0cde27190cf0b1e44bc8dc833726521e140538435082210b40ae8e96866f1bb40b0855b22ca057c05384fa866318442f6896d014e057a190d37d17cd0b162c78e968587128415b42bf80f20a1a086c057021908763fb821c857b0f1454042b98e22160c3d4857313710ade03c81f280ff1b8c03f906c855b10c42148158854b164c00e813b0f090a4e82a80b381663dfa13dc27b17010a0e11e858f241d06ce0d98b8084f302046e4424580f61efa11dc5030dce14ea0e3c2ad21b906e62758e790372071a10ec77f090e13ac2a981c7945a050206ac6ed0bed01e61d1801180f21c4c00880d5009e266c12281c717fa2fbc26b8bf4838f266c10e40d5802201e411d81c7048a138c5fe800f01aa2fe20e3c079009e1c4c7ea82450986071c067423b80f2013c376858f047609e412287292362433c14142458022024e002864c802301e41cb86ed0e261be41228293009e09e40088593133646c438b88530f92003c174898909320b8404987d5082e0a9415b87610572317a15bc2b718c10a9637c871710a245bc64f8c9918fa321c653868101b9004613c804f07de0a4c17a82450df200141cb800f05d2257c4c482e101260b0c21d871710a620ec15280110c22177c15f876126c219cc15e84731b250afe5c088431ce231b42728c7a8023003c17a8397082e214c17287c9057e0042161c2f3225e443a15fc761057a127423984d71b150af6492885122de25d46b18d551a8e150402242b9893a11cc26a8d1e8023210c15b80111a910ade3528d3d1a4d0a966318c5109a6321a149c245009e00144af8292852b) (ReplayFast.packedGroup 6 0x32a01cc07b01ea00e411a809d042a03ec08a87090e76165c09186f90c99048e4108362822b0ff401cc3b300f61c4c46980f500a603ec09189010b2a004c03d80bb0e421ca401c80a30e36214c08a8675026a09ea08ac5bd0e6d00e62ca83ef03861c4c08a81e501fe4d240a380390ac623446fc8e6b04463a9a091c07b0bea100c16c83b305ae1c4c4a7856304dd03ee07a805300f603ec0918235015a26241368133024a214a099c8d50e361c5c37c8250824b20a48ce8b81020a27ec636412381ea014c07d80cb815a165406540fda65212b207dc0fb07de09ec07e8ee5041e089207ec07b01ea08d404e805300f603d413d859501fa309c38a8853039640c207dc0fb04f626d409183c917b23b92091c07b024603ec4da827b0e36133433c8ee481f703d4029807b01f603f62ca87130766197c09185631eaa3d4c39440fb86a6100c11b9307206102763898543078613bc2a4854f177901ee029807b01ea1d342d485b30b6a027499c899901463dfa03dc0f500a6165403d80ad047a032e1d988c9131101ee03d83ef01960f0c58f82251649032e07a85f500f608f44398b810c4e06ca03dc0f500a608f418c83532062096499c405380f6014c07a83b30a7a0e242fa812480a701ec02980f501f6032c62d85f518c6136412d40fb80f6014c38d885301f604cc26b8853105217d407e8c84826720a42fa8c9f01fb1f3412d40fb81ea032e2c7823d14b901ee0658c6700a6032c65384d700f6322c065c0cb01f617d426c894e81f7014c63180cb0bea056a065c07b18b6014c03d8c87190a2354429883b0dea4d0a03dc07b01ea02ce2a9838880f703d403d834526720ecc05940bb8e5a06c40f140b38bea253c1e480f50e9a165c4ad81c10e36214c9088c7280f703d403d8dc912ba1d348f6808104264794065407b81ea46543a6859700f60d4419f828301660f2c05d809680f703d41d993391afe01ea059c20d1109025e14180b323b101ee03d809680a7014c07a839501f5014e09980fb0c5e03d407e87b507661c4c2fa825b11a6014c37c871510a620a40fe8139233a09b4288822082731c4c469871510a60b94414814b083a23ac9488a2480a717d402941338bea1c4c07d80fd0766096c46985630272197c32686f90e2a214c41481fd0786167c912813283fb20a45c082b324222eb209cc5f508662a8c8a640fd81ea03f407d413396b619b45a240fd86a64ce42c78139105903ee07e80f506a603ec4ae8dc916de020411b931f02ae07f435140fb9dca17d407d894f11aa214c414813307862c7c3e68b1282672dec2698b7481f703d41d9835301fa4ce40998dc901f6055c8f282370f264c1c134c65f07ad04ce07e80f506a64ce48ca83ed0506082c19580ca81fb04cc07a83b30e26158c2fa843301fa03ec047894f07da1e4c1e9413381fa03d41a69339076617d404783ed046e04cc12bc2d3018104ce1a69339047a163c261931107aa48a207ec3b304ae04cc2fa894f0e26234c37a85f501fa2a8c797425781ea0ecc1a99195267209a41f682370506082c06d8329064a095c32f863684af309c12b426981ea0d4c99c83c91102256a099c2850265095e2fa835b03822282128cc210a96305a098cb7b0a822dda07ac00510e203d408dc6510bea253a07ac0050262046c2c886ef04a246c407a8b86839719d409a411b8396263412885f5023621f444e80f4839726342fa81cb16ee1be41fc8b8704a30014128821b11aa2164357854d069a0cc2128c0051319089646a8853105246742f1883b16422bf48ea936104e20942107c8d510a620a41e18b810bc646745c186f50cf219c20e5c11b16cd04c62fa80050261071e20e81be8263071c09882bc838f2dd4098c397038e0f140e5802504da083c38b88531052180420d8130841f1be45b341fd8cbe03020e3c397004a09b40fe811b0df2071a0fec39714aa1be4012826d038f071c38b41cb804a09b446a81c790a620a4300841b129d0436086815e82ef107c2864025800a21c403c802502850496547825a804b0ecc0028025024a221c2a7833713a504961cb8125000a01e412d871b131a214c2f1882903960af45ba4143800a1d7a092c125000a01e43af4125824a05dc2a5807902860e944a74143824a05dc2a78337028505de0a180251105050e09280050286152c5b94143800a00944434125872e049407a8125000a2e1a092c02502860f1454381251502135c13b4125804a050c1e28a87243621448b7812506a605dc4ae80dd1579050e0028b750286486c4298005057d050e90d885122de0494002802506a605dc0a18bb082ef001401280790746221c0adc4d3129d050e4ae82f0824b0ecc092413397b62f1c1db8bba824b0e8c1cb8133004a0f145438713024a001403c871b10a60b940a1923915962afc54c841908cd050e3898025078a04945438079078a050c55d84d31559050e38d8853073648442334133872e00144398005004a01e40998bd31766134c5d04133800a050a04ac275012a40ea095ca231452106450b40459442116a012c3a3000a04cc0128079008a1c3c0958bde8267011403c8a64808b04cc222813316060112099c3b30265050e0b38b7711d62dd2099c00500f21d7c09983c5023607f443e8143150104ce0028b7513a6239c5bb409793ca2f1c4738bba80f7))) (q (ReplayFast.packedGroup 6 0x16601d83190b1a1bb42fb87290906003c18580590d7500ee33286bb059a00ea02ec05d028100ee0028665200600ec75741ed800a0d4c523403b8ba6173c01d41b38cc6423a09fc6ed049901663048657095a01640fc41218b2a048206dc243046204fc10180da80ff29cc21588c300fd06c62e389e28317087c0c540c9806203220cfc3a3013903fe02b80ff03aa05020c1c9270b52207c194873a82e70f0c25e414f8992053a07dc0050281011e0b98047093603ea0abc05703b2060c1d591b6827b124c01241279ca639443944121815a1872064c29100f101de376800f052201dc309932f0bf61ca203bc031001e048403b8223019101de01881270cce01da093c1210bda199c148800f0062088c6e8919103660324027819f14f903262f6834505d24c4417983b301910486148800f0dda18440908126826709a47c641278e52128c18a4123801e088a090c345006207ca007c7210dba1c8c007861705224dcc077861101fa0204005811985b20c5207ec2d902ad01be0f6847680631bb4056803123021b7401382910c2100c60188229046601bc1488595015a079c8da88410f2e24ac24287eb02bd01be01887a1084e16548d0812704a21e5c16c81b0806300c401a8033004201ba018c005052203f4018834081fb02b48da8119119a165409084850f4210ac12f80fd0fd6079a090c6ed1d86388a08cc6ed04ee07f496080ad0dda460486d8326816b2e4c8ed40958b2604f414c404387a217542c685db0b1e22443b390d7065e096a01dc5d50b1e41dc2ed8043004a089409080950076048c00080b52112126c08c40b5824602d4358803b024202542ed90770baa163c0218025044a160c3c58b6f0a3634242a48a110482206402741238bb617542c79077008600943c587d6823315f45cd40b5a0ee17542c780430232009201ec4c7248a12243058035004221fa01dc121012a176c83b85d50b1e010c0128225016a160c3c586a50b8617bc219867b0002182401e8397212242547c8803b0966125c28485491a1100f600090971f1a424c6eb803d047d04862ea858f20ee010c01280b50f160484219860904dd048683b85d50b1e010c01280b505a60dba04ac78b0baa176c2c7812114b62e7404a890c8243163c1ab858f0e7a025612088fa8087010c04a866902330b3435d40b5859e0b5204ac0b50f1641dc04a85f500da010c13685d50b06163c2ed811902423edc75483c515b10486403879b0c0218fc35d8e7b069a04ca05ac095008609b42ea85830f1641dc5e78bb9178a02d427281231701025602185d50b1e02545f08a6b078e0a4458240b58f1617542c781190bb502562ea858f012a17542c7878b1f6e17542c780b5078a2ae205ad0770baa02d42c78419078a2b1a05ac0430baa163c3c585db1cf63edc09983c5048203044dd8ab9028a171c304831a812b0f14575404380861994743860c80870254358908f0baa163c83b85db012a0d2405a86b10f1610cc02141198b8e090473d4095a0ee1e2c2ea858f0b061aec31f86690cbe025421982dd07a502565d48d311a1a2ae468d8d211a72048408c404388be277c5d48d311a1a2ae459e806d012900ee01d80431f2106660cc851726510a0e389809900260eea04bc0970fb904ce09990b485031bb413bc7212301056e1a2829102b509d617191fe84e30e5c8ea426988b2423212bc20307c218cc06d4251853a0a2401b424f8dae1b9495c422581be3f4a0c5c1e903ca03fc9a4406180c2062a111c6ed22f108861cb8716843308141038890842328f44f783cd140d069e0f481a703cd083e215861283fb0d14148879680230e0400841cb8b1617620d9c96d0c0a122a0d8d32f006e0a7440741a78402039a0bbc5f10619056e3cb807882972a6c5c240cb86ce032a0a3ca2700fd04e6301807e826b2554254413389ce294a098d25b091d049620e8bac82473cb40bb411b84221e2208acb85078a2a42088cb8507862c8a087c2191b46093c6a0410584ce1402051c0a3090503ee3f187e4819713dc08740a985564d1499d402f814e0a9200dc01b005d0276009804e80f702b42ca8ef103ca03fc99487a080a71dcc5bf401785020a3c00b85f0807315047b881308027001408d80f500a6004c37780390b5a02b4065807b047a3b5c05480270139032e05682571f7901ee07a80530b2a004c37791b10266214c03d84171052489407a80530b2a004c3778039015a032c0f381a705621ca2065c111015a2e047b3810480f703d402987a1007303d403d823d007204cc42988290196105c912827a8197014c009827300f603d40ec80530b2a12b203dc01301ea02cc03d409d823a027406582d90afd032e08e83d7013b2bfc3c9407b8072004c02980f500f602748e280a9104a0fb46e8879304d1027601c8133013a0f24772820f22ea09ec33c8b2080f703d40098053238a02a441280390196105c03d83ed1ba225743c9802707ae0b64005931a80f701ec8bd8132819700e407a801300a64714054882501960fb46e8879306a64c3c20140cb802603d402985f5129e471405480390e2619ac0658039184e03d40298595002635ac04e87148197478c3c980d2815304ec054409d84f63b941078b210cf2133203dd299244a0d2c1078b5a807303d41ca801381ea014c07d80390b2a004c85f88e307fe) (q (ReplayFast.packedGroup 6 0xf5a026c015051e01346e884eb05161bbc0268f010e2200541d3801107520abc21b80510a42081402b840901f60e8c116405780220a2c02687e10bbe005413683a9025e04b41d18e7b0132142c3b54051874e164c02880fb025e0a22028c4eb05161bbc0268f010e2216142c9801504ba01440458fd3006e030c91380ca80a30054275828b0dde013478082b50e22097416691a50622017c01b404d802a1b7438882bb05a618e200ac7f7074613ac0268015075241b4145837904e6056200ac057009a1dfc1d480150b22164c0128129021d005600a870700221bbc028821f07e21ca405e838d0101014600a805706260c5c054401580ae013400884eb00a21c94290811906f6018439083f10102005407e88c104d5018617a83ef068a0c3c18a9345043e11f423c848d245a3c72028c05105b20c3a028d19100ae0a2c3f0862b09d61bbc1b2805f09e20b64145804d0efe0ea43888315043e016c05380ab013e0094988839d255e314c201805080bf1c440b193110739015e145804d00220ea438884eb0dde015c3358349061e0c54030815500bd0186392852107460fc404091d701f9017e38884eb0dde1f8413385f3004220d4212906d01c202c202bc05f1ba20134275805f00c600441d4813f00ad017e145804d06f20ea4275805f00c203040334061809a00441d4828b146a025402b8061027d025638886ef01e21f82033d06d02b1017e026877f00220ea4145871109d61bbc00180570fc203c48368025021d015e275872507ae148402a80e48083000c335825b008206b40779161092a454a023c0d3035a011c826404d80ae017c388804d09d61bbc85e8536809b017c072809506f611e42488475009a019c07b8035080a057c99080d107ee205407987830e86094c12a847d268a120207bc72301ee469c04082130ead03de3888698812b1c4427585170a6d017e8c8801105161c4427586ef02c6025428b805f01ee20d421b803704ce21040dc40f78e4604c4207933c812b00441d4809501ee03fc3928105003e2aac08641058dba03941eb8391267604fa07fc0f702c61c4427586ef01fe051c07d40ff820a043207bc09502c613ac938813b0a5603fc07b81311b9104fe149800282634c0404040f781ca0e0c008828b0e221bbc09f80ad02620a7c23c849101ee0f5a09fc59302ca0c5410481e501cf100407340ff8276164c0b2816300220a2c38884eb0dde1c8c2f3897f0af20df47dd92570305025616c8163027e04ec27592710a5603949808391012a0bd418a815701fe372406884cb0d0a4a6c1f9848d08ee01bc25f937a827f04fc02bc01f00ae057a0acc0251cf5051e2c88aaa827f058c07d40118516003c3f085eb05224644127816302b20ab4309801100ae0462008c28b001e1f840b082912322093c0b182ad0bd60564243814702ca17b4275813f075200440af8c53043e027c12383a300a303ac028424f8516003c3f082910bda13ac09f83a9130a154c14a897d0022093c9888fc7021d093e145800f0fc20584148829908620394301824f0ec90a6614584eb001e04fc148829500223a4c8c883a90faa0e8c73d42958516003c3f089850a2a3a5a0b0c1610aae2612082c01f02090a4e1a480e50ec90a2e1d1835f10e2164c3708dcc81cb087c072879285130e8c43840f78bf2312a075c0eb01ed06e61d38005028a145c28c81b8850b16e42c092a0832b0014390819510e109de1b88a39023e0502134c0130dd1097e12f810789d64a2c083853684a301a43de4107820e13dc019801d04a23a0a12fc23f0289094628e8603054d09363f6830c84870b4c16686b8847f13ac151421984324d1a11dc6691f5d08ce5c08397233902561778094846333e45f0404789fa454c023915e8083096c00181ad01de19ac8af91530966300420387e925461dbc3fe84db0b8608c427e8421008e01042b442318ac6234c8b140d5800a03540a04229800a0eea0a0c9ff000a08a40a089f8845327fc00289d30786201419b815b1381001e375858d211e46c44b783a9076a0b7400386ac80bb0ddc02e42258f22188a023c44d008d02d639180b484471c3411d41f183e2158a102cd6b11a501de148807700f1080e332932f02f238447e341f98cca03020f6c1ed191207e40d9c00516f60f1454381b3186a056c1b141f9800a2dec7b881ed1912001464183a303f107f608f86a083f32dec0098f7083db0ed461a81b3800a0ef45bd418384ce0c4a0a8c897232e06cc385815103060ae20a8c1b302a2131c6f141cb939a2c1408f8b4c836730741028741105a0ca41f1416f9cee01e20a0c141002620120a0c3a3100903561da88048077035401d40afa43a21c201dc665007501667dc816b1f3900f60b789d88077423c02c81cb007602bc91081ed00b2001435986bb007a06cc01d80af2442072c2ec858b0b8e05140a081f9122100f686790c5007907e684a846d1f1507b600281ed03f20e6423983c5177107e61e28bce83db2bdc56c8473158d072e02c807905220504376839707ae047410d41b38ab602bc01d85da828319940578059007611fc30686130bd601540e58434815f40f40d985af019e185c0f640598cca00ec02c88970b1a3eac18c91e105f901660d980cf00b23ec40a080e100ee10bc057414180b200ec18c8fb10b1a12a426286650fcd) (ReplayFast.packedGroup 6 0xec12d4063812e163c026871303ee08a201dc0bf012e001404787210b1e3a5c0a8803b037a10cc99480ad0f0900ee01d8721012e163c0478e970e260014050815107c2018c12b866b0b5e363c0698d35043e149c3c240bf8b1e07da050c58f22ca49e2047c04d050d00ee04b807d01420f7c1f087090aea00ec0a88005011e24d2050c005054205f404bc04d03e501f6027804d814201dc0508005009a0a043ee404d817e0134002807d018e035c04b407d814202fc01d8a59014217a403e80bf00f21c2432d821b05761d3439a863480fb028405f803b00fa1ed403c8709000a1ce407580db21ed03ae0da93390fb901f603e80bf800a02fc3ee409f81da027a05fc3b3014201e405f83d9072a09b44af8397000a234438d8853075a1f2c389827706ba193205fc0a100f21c2439d90f70b2e0ecc10a8395072e234444581b2814302841ee936c81430e8c00980eb01e20e8c00980bf009a0014050839701f2085411a823901ee1b64384873b0b2e1d1c00b888b131603ec16d91fe81f72dec6c48d53146e366c1cf8c6881f31d44050c0bf0746028411a80050026013407c8017017d03de00b8268814303c41d18013017e42fc05080c701ee02b412289611c8503e65fb8b7d18ee31ac4fc86f91eb903de1a283db0622494418a40a1817e0cec4b380a101d20b4428840f1817e01348ca823d01e203dc3a685b30676265420140f787ba1d22078c3a301e103ce0098142817f00141d18014809b16e40a88713009a1c2427981f10b99013602680bf243a03c600980eb800a192a05fc875081a03ac05f8587050215ea075c709050902fe38486ed000a1c8405f865481c3374403c40d181c20d4c06840e18cc61aea068c203050d032e2cc81ec818b136463440af970214e43ee405780ae02bc446809911aa00140088ee4815f015c00880af018700141b140af81321c6c2a580570022001446c405781321c6c02b83a3000a057202bc0c30b5e001404c871b0a7a015c05740c381321c6c46a83a7038102f636786ed038900a60148250816b00a40fd40b3805223e2006c029001902c601492aa815700a418040a980524c5a04fc0291fad026e0149212812b00a44044091805247da046c0290669022e01491f88113310c04d8c44810f0c6448f86b6810b076c20d81248107082c1068890808715642d7804280cf00145bc405f80be2de2031c0c5018e24d2030c11f0d8d017e1e18b1680bb017417f83031dd5017675982fb1d6d015e2c78d8e808f02b497e403785221f72014c05d077a00a401b890b008e004c48286f900ae0882014c0050052017c47b803700ee1cfa02fc95f1215015e485802900ae214c490883b1c7e24b202bc85300ae07e4499405780ae1bb44068085011224cc462893b007607b42b6891b1d860f1c4554057800a3e84406808501120e5427189171c6a246a014c90b008e00dc009892100be01747cc802900ad017e46283c300bb001446e40478746242a014c0470051015e3768031023a244c028c4d703d900de01b80050ef62372023c0890106021c39180d100a238740238e2880a3034491a8723015a014498882f3010203648f3405181a21d1404480871cbe3bd49c786951df5011e7c080b4805300a40684037876a24da017c005133d005e00b8593005e079c05080ad238a13ac83681e30022040c862883304f100be6e491c5009a0044275802f0aa6145c39186d50b6202043d08570805f1b5415140178b2600bc0ea81cf002e43240138050802f47140088229016647140088229005e075444f8345002e04b4046804d006e47fc0bb830d05760b4416984c10006011c28b826f0891011e0778046806f47140088229005e0d140e7804d1c62100a00bc349005e04b400b81d500220c444088dc9016a0202017c057005e00cc01b801792ba0d3400b403789d641b40178429084a015c2c9922f0efe0044224810f002613d2017c4eb20da164c917877f006e00bc21b8769052201e4087402f8022015c01b834509d641b4936853d0b2648bc3bf801f014e42742188055005e07a419e830d042a0bcc06c824d21aa18fc2bc8597021e027438d885b0f62172c641403780ae0d14275883d015a0234026801123fe01047188037036e37447c0808080af00442c9922f238a08a2026c7210022013402885930aaa23fc38480050772097a028cdd11d2e03e2026c721009a37441ca8025052200440268395013a050a026c395000a0452020d3510629005e9958996802b004c3af40118746015c026801500220ea4145871109d61bbc1698017059a01040d28051004e000c1f892de808300541d48011009a0014169804100ba0142020c0570b260a2c1d48011002a0e9c169800507060814168826d0fc2177c0698c4b00c222c200bc04d002a00441d4828b0e2213ac3778017034a0144166805e802f015c2c9804d074e005400883a905161c4427586ef070641b429689932582076400b82cd0082105413a809080830b4409b80d30d46090c02040618132142a02ec099193608c432288b080af0e8c1d386ef09d61c441458011002a01341d48057034a0e0c3f0825d1f76177c3b1805d1d0614f4168824904da0b34169805f00c203ac285853280c343cc7e090eb02f643c202fc6bb0005015e002821d04920b44169847700a20264075405185a2)))) (q (q (ReplayFast.packedGroup 6 0x1c9c37686eb0dde1bc4168821f03160c542e38085036238e4720830305ba0b1c000812702a6166a00fc01d001a008c37586ef0de2038c0ce82d103261e4c10f801f00aa0b7418a80010396017419182ec8003008c18a87270dda1bac0938e391c82391c00085f906062d5a00ec00d00461c9c37786f10072012410a819d05a200740158193043e0b7418a8e2f1e263b24093830300c900ae3778039001a01cc37686f101320a0c0448d7914862f8c612811f03021e3c85d401d8cea01ac8b983c9001a0124168819d01c61e4c10f801d05ba0b1c0478189072e008c7178f131d923b8c0158e6e811f003401186cb0da60dec04c822f073901ae29e806b0d961b4429840898dda1bbc378828304c101ae33a859700d60e5c42a406b8046003402482d101c6081c3a3830f033a1bbc01c86ed0de201ac48a828301120b7404b40898072273c2a48b4e80d7008c006804905a2038c1038747061e067437780390dda1bc40358f0d1d8a3bdc17b82dd16b20a0c7a9406b809217440354065939e2d3c08f8b0680930e5c044804900ca165c37780390cea003442a808f03460b747a9408f801a1c9c37786f10316045a044c00d0e4e02240cb839705ba049a044c063001a008c39386ef0de2087c168818b027a021472080011c720b7409386530c61021600686ef0de2065c0a2406580ca1b2c368853100d7003437586ef0346158a032c7270bb1006e22a8062801b0034031846b001a018c22a8df0801b006c6f88063001a11346f6400d803637e400680650a56373a032c6ed0dde10cc00d8df100d6008c0448065010a023c02d855d0d6e10e41698dd91bea12c40118de5001a022435280910216378447a814f24ee02d46f44091801a0224352802305ea0d1c187809103d61d1a047c01b1b8e1bb437784330926008c6f280890d4a1c9c254840f18ea023a042c0230d760222032c02326120222014c46300c5006e031801b08c6018c37686ef0866031a00dc0630036118c0638062803702ac79d80230dde1bb4393801b001a022437586bb0d6e00a42b1852b02d2399403284a91e6e12c41648ed91296026c78d81ef123e037c74f40658dde022401186b70d76018c00686ed081e15741a78c751c4a468c724824b1d3e03a403240298112008c35b86ef0dda1c9c00d8063001a174474f80291e6e103c2ae834f18ea03a47128e490496019648f81cd010900a600685d11d3e170c04480230d6e1bb437781bd0e4e006c24980650d4a1bc423784b123320b9c3fe87fb0ff2101494187f3016611ec78d8565123e084c05181bb0a5605247428e6512c6212a006c00d1be200a46f680b1889a018a014c0b1001a37e405f8dcf032237f425a80890d4a1c9c37686eb0dde158c21981bd0b861764249930109be08ac6f487f91bba07fc014400d81121a9437686cb0dd61bbc3688065044e0334031845908c6031c21981bd092614c479f8563260212d42e18f1b001a137a066c2270d961b440c88530801b00343fc40c79e5611646f640bf829a089a058c6cb0da214f4058814d0a6902c6393853d0baa1bac37780951b9e01246e5818711a5025623580628113018c058808900461bb437580951bba02fc6f680c705be376433582530c2a1dc414d87b71b8e1fc42ae8df10c0e37d2063c0951be2115c22340bf812a11346f840958112116476c809505a6044a04ac0b10112008c37686eb05be19ac125861508b211ac93987af25ea498c94f875b269605fc0b486ed0dde1bc421981bd03ea124c2748e491c4a3cec0b6855d1cca3cdc295930109623cfc04a8f1a812f008c7898ec905ee3bf2044c09705920222058c0231bca3c1c055c45900c5025e04b80a188da018a04bc06308ae37c2047c6311bb10176011805d1c3e385417b8e1a810b008c7838f1b1d3e208c712402d80c61c9c37686ef1c0211347998433037a00b402a81348047008c36786cb05b20b0431c40238dda1bac011866b00461bb4375800305ae022201fc4d900c5008e16b82c10d961b4c375808506a60b6404780231936050404b88af0142380401f80ab01ae0594737839d02e21eac75540ab9c021b440e484af019a3d64745838f1e4a07fc15480b081430d4c04282c10dd60b6404780231936025c45780a11bba00fc36986d11db2129c22e81751dba131c0e482b7258502861a9808505821bac16c808f0046326c04b88af0c3602840b2838f039203346f8803f1e363cfc0ff80aa81431bac0478c9b0c32186c160808506a60d5416c8023115e1b2c369839d1e8e247c1134097812e0b34758861b1d7d025e1668ec8811f0d4c04288af01320b64044c2a900c502161a983a706921bac378804f1661008e1a486ed0dd61bc401188b911b63b22031c085076a018a042c0051cd9018e0028063010a20da031c0630bea0422042c08900c6314c04e805710a620a41cb8c4f244a1bd441d800511b20ccc00b80848113018c629809d00ae214c4148397189e1bd441d800511b20ccc00b808880c7001441b8c53000a23640648c4a801f003c1624039812e023c0648039013a013401dc005101500e601c80c9011d00e6047803b009a0014031899f137a00e40504063811e00ec026800511ca07b44058099133e0edc03140a18132267c40586bf0736105c3d0806396ea0ef4617403b812e018c390858f1d2e) (q (ReplayFast.packedGroup 6 0x1060208287006f08ec01b4041876a00da01dc04d087100e63348036804f1c840138100806f001400940198b72000a009c0650026015a00ac00500c9004e1a691af0026005400c9255014a0ff404340198026005403080c1001e013c1d5933f048200ec0a28066802b07e40278041018201b41a686b70cea030431f81f900120b843e7800a8027013c0fc83ef076605042b188d3002a070c0098049003201042198039006e077c0eb821f0ed900e61a6912d00c60fbc17a8fbd208e0b447f78075102500561d583b3009e234c2b1806303f200ec0a28e4f00320054844843309463ef41688132802b0eac0318009083a00e41e2801480db0b4c261404f809e0eac02540098012324a032c0090295015e00481108097002408a4041801201b201dc0090b8d00e60048bc480570024654402580123192011c009194900560048ad080173284004c00b0012032402b82868013015c0128009000a0052005c21b0012002c0088009801201dc01d804b001201dc02083bd004a2a5a004c009004601041d98b2a801301941bd8008804701cc032837b00820d7437c8039000a0f0c1de871910a21f441c283971dca09ec011802b136901960208a69012501060208065000a00943af406580ee086c020c0050072010403280c91dc9010603280c9000a28e40378065008200145c18b8100e201ce2a2806280e3472c428916f0dea032400282711d9a0cb41e4933909c101be002804100d72e0c034c03f16f50196002802516f900ee012803a80af0ecc025c3a3001101060028039004a2df438980ce804b009402080170095013e0098dc8809703d401280110081009604e80050132015c4298829004a09b48ce83a31f2d00961d1805710a60b9403180250006071c01740258096013c012404b80c6019404e805710a60264020806b00de005c0348c6d083a012a037c06b10f20192035c065078a027402b88531076178c0208099105246741369225082e21bc031902d00222a0a034c26d0f2e0d1496d406785ba11c2032c19f000a027402b8853105208cc136883b170201042f18099244a105c4378870808f15e40014041833e0a1a009c00f0e421c8c392800300820d143cb830f002608d41d28403046e38c42e091e703c6065c3ed401380820d1418a80a701ca01041a2830f268a0c54053879705ea0fbc246847d00d2004c0378403260619fc04540138e460fbc1fe81d101020fdc8f391ed125e004a020c3b305a20a44023808100c601041f8829e80830d14040872300820c441718f8101b225cc3d091e6808f1c9439182f507de0ff419c83fb057602ec03780ad091a06ac98182590d0a011c3528b6f011a12ec316404783561c841f7869f002712bc045400f801e005c1d9858f047a0ed41d18005008e004c219818b00da124400c40618b1a006202fcfa70ace3fb202ec3d300c501562698062803f007c09040018002088a027c0011d850136000934c809300048c0403780023642016c0011b29009e00082628033000439440098016002400280130e26018c00c8167052205ca00cc00b00720024136802b000a004c03180190ca6009c5c14019801600241368005002600641488a39007200b437a86f90fa500b638980610281009e615829114be01841e189ca8033004c004829100560014005801900c62e0c01c84d916f602bc772400b8026002c0048005006d002e00980c9238a002c0318005072e01f40278027005a2e044e985511dca00ac002927d12f20cb43be83ac805b009c031800b0519009e01582648017004c03f82d30013004c03c802d001205bc10788c3027100260098079005a00c4015800500c600241b184d913690026000804f00fa0e5c08e823d0bee1b5436e80030c22105c013804900161d340408071063a299c13f80090c7901262a28755037d00b6009802d02de1b74070402d802600ac0168079000a018c02487dd02460312024ce19170500b600980630056001403e897b184e0e5c2a2871510a620ec027802d17061de41e282e915ea2bc457d82e1223100b64bd804f00f21f7409182e905c200b45c083c509b22b7a016c5450d8a136445f402b8026257c0274013813a004a00ac0171601004e01d83ab0026192c1d580150092004c1d98f87005a07b48e5885122de018c01589f4809303cc1cb802d0b1e08f41a2933907923c5c4ad4047800208f40239181015a02e491a930521ee057a016c04d00263252015c001069a03747618003800600ac6194003876a000a015c3bd00cd000e0338f6f000631dc0cf8c7e80472354428916f0dea3b34138915b079e02a2001cc7f0006056c002805e803f193c031401d89aa018a006c41d00c5000e0028a85078a2de2000c00100461adc031800d0dda1bac00f907b000611547a1400d800200340118055001a0b7400e8001001a01cc37686eb0056063c10f907b00063d0c168802c8057000400686ed0d9e1b2c375802a803b000400686ed0d9e1b2c375804900ba0074015cf530056000a02ec00100461ada02ac2dd0d69012600e800120f6008c35a800d0e4e1bb437586ef0de2018c0018f5f1cde3d0c25b844d1e6606f436681991d56049c0b5809e803f000400f402b858e18d200fc00d0d961bac16580bc803b0b740064001801a00040d1818d0d961b4429b4001803e018c00e800d0046) (ReplayFast.packedGroup 5 0xdac05380a88003003c00040138026018c0508f8880273e440559090800300ac0d08001012e0212000c02b012e004405c8001005610cc0d086cd013602fc0118048800300ac0d08001040e00ca000c02b0342026c00280010b2a000c0e981dd00da007c16b82d1062a02a2000c0050056068404d80130166000401082010067027c00b4021800a004c04d8f5b00e9000601880350066008426080b706120004160918c80eb01e400f821f03cd004e008809b00263de47ad80790026064c00f405d93a60be402e4023804648f49b5405d878601d200bc05d00ee005a048c11f005d015601f8055011502061de80808087010c04a801b1fc1013e0278b8680873f8c055913a80570244049401580560052004c043001103160158f968183034400440838106002205fc02b132501860158061001102f6015819480a700ac0294007800e002205dc307001100f6015803c8173196400440b580560842059c02b030902c60158870815f00ac40540ad805626f2054c02b09c1029e0bc8008814b00ac0cd40a38056231a04fc02b268d02768478008813700ac960409991fe002204bc5590011024e38f800881231c0c004408f8e020022046c02b1985022e0158cc8811300ac552408780560f92042c02b049102060158a0e80ff00ac681407d805633fa03bc71d001101d601589c280e700ac676405f8056341a02dc02b19e1015e0158bea80a300ac61b40138056004a027c02b0b8a2dc2025c3b9001100c61d48008805f00bc015c3b5001100a600681ae804b199c0044017802e028403980631fd5005e00b8ff301623ff2011c3d700e6124200fc01f00460284039805e804702840398ff0803f01d40148866802f00a40559148802b00246f58b2d077a33dc14888a30b4200c414b8413086a3ecc02d81a68027073c124400f8cc2002600280570012005a005c0cb22b500261b5804b0012008c39080488013004c00a804f001e002401880248013013c0048013002a003c01240098012013c0158013003e002a027c36b00ad00960f684d70049008e03b801500fa009402080510045005e002804e802300140088057002e012c008c3b900fe1c142aa8011077208fa03fc55503c21c140838011800a0ea4008805680fb00141da800f00950116022812a80f3019c0234077800a015a03ad0070ac23eb202cc0a100c60162009c0050025018e22b806280e7118403140718a8e018a037c53f00c501b62b291e680d315948ec40038b12000a033c4f300050196391800280c3010c10c40138026008a000c2eb000101162fa8044809f013c0098b82809f012c032800f00d100ee00287210075))) (q (ReplayFast.packedGroup 4 0x26025800913ed006600980710c7e005402589f9003e1bec00685e10f12209c00d8224802f012c4fe400b80161cac018804f002e01dc04382dd0085002e0058b7b0012028a005c0170072002a00bc0a9006e000a00ac0c1004a000e02580d5000a004400a80910005005604e806a800702740014013802200ba001c003000a01aa005c03f1705000e1de80030062015a001c3bd00060274009805f007e016a001c011005e002c4008071002200bc04e816911d24a440068003007e07b2001c01106d615340018014801702741de836b016202b4062879522de002c33c915b00ca019c0018597008e11bc74b928500a1004e02580050162005c00c80210956004c0088031011e42ac01d401380220264011852b0062023c00b8019004212ac01d80050b2a09f444d82d10522004c02e40238022005c00c8021095600c40478721004616548dc802d042e263a011c08f002e0064010800503c600446ff932880430044004861f01ce01840008017013200c40028721011e02940268525004e0b7c63a80bd16c1006601080830062023c00c80a480431c8402480110106005c8dc8068802f005c168821f05ae0c5400280210012030a010c03f1369007602a808d003a01ca009c01300b206a200fc005003e1a045c0401f877a1a0433e867500fe) (q (ReplayFast.packedGroup 3 0x3c03e4009803a00dc0544007800e01040014007800e01dc16e80190cba00e40058009077a0f1402480888013001c01c8015192200440048007003200e431f800b0bc2006c01781fd011500260038039002d001e00c803900ee1854004872b003e004c0038011002a012c219804501de453a003c0230026002403b82dd0032197400a80210e5600c4025800d0236001c01f80b480470044009804b0079004e00980150032002c08f8029015d0086024875e801300640058009002a02ba00dc3bd00150026008802f001a1e2441787a72522006c01f80088037012c04040198072012c005801300e201bc00b80190102) (ReplayFast.packedGroup 1 0x1400583bd0162001c000800301520044025807a800700243528003001e001e00380528013001c00480bb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39580 : (runProg 6 (evenMask 217) (s39580,get4 s39580 0) p39580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h29 h30 h40 h64 h84 h92 h93 h99 h100 h104 h107 h117 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39580 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,Z6872,(R u1 Z4 1)⟩,⟨(R u71 Z733 71),(R (R Z4825 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u92 Z1649 92),(R (R Z5430 u29 29) u93 93),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6022,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z189 u100 100),Z3984,Z7141,(R Z189 u100 100)⟩,⟨(R u84 Z891 84),(R (R Z4968 u29 29) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1897,(R (R Z5565 u29 29) u93 93),Z1897,Z1897⟩,⟨Z2836,Z6260,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),(R Z4322 u100 100),Z7537,(R u65 Z421 65)⟩,⟨(R u30 Z1087 30),Z5202,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2140,Z5646,Z2140,Z2140⟩,⟨(R u121 Z3045 121),Z6492,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4584,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1361,(R (R (R Z5336 u29 29) u93 93) u117 117),Z1361,Z1361⟩,⟨Z2347,(R Z5783 u117 117),Z2347,Z2347⟩,⟨Z3422,Z6735,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3760,Z6897,(R u65 Z23 65)⟩,⟨(R Z780 u8 8),Z4849,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1734,Z5493,Z1734,Z1734⟩,⟨Z2633,Z6060,Z2633,Z2633⟩⟩,⟨⟨Z287,Z4038,Z7198,Z287⟩,⟨Z915,Z4986,Z915,Z915⟩,⟨Z1957,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1957,Z1957⟩,⟨Z2876,(R Z6324 u99 99),Z2876,Z2876⟩⟩,⟨⟨Z459,(R (R Z4399 u29 29) u93 93),Z7652,Z459⟩,⟨(R u71 Z1169 71),(R (R Z5232 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,(R Z5685 u100 100),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6588,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u92 Z591 92),Z4726,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5357 u100 100),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2426 u43 43),(R Z5848 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3471,Z6761,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7001,(R u1 Z39 1)⟩,⟨Z803,Z4892,Z803,Z803⟩,⟨Z1771,(R (R Z5520 u29 29) u93 93),Z1771,Z1771⟩,⟨Z2667,Z6126,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),Z4116,(R Z7300 u99 99),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5007,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1996 7),Z5600,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),(R Z6376 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z487,(R Z4424 u100 100),Z7792,Z487⟩,⟨(R u84 Z1215 84),Z5258,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2254,(R Z5705 u100 100),Z2254,Z2254⟩,⟨Z3318,(R Z6644 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4770 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5377,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2451,(R Z5869 u117 117),Z2451,Z2451⟩,⟨Z3545,Z6791,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7064,(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z4944,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1830 40),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u84 Z2701 84),Z6192,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z363 71),Z4264,(R Z7454 u99 99),(R u71 Z363 71)⟩,⟨Z1023,Z5039,Z1023,Z1023⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z5628 u117 117),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨(R u121 Z2960 121),Z6440,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4492 u100 100),Z7842,(R u107 Z529 107)⟩,⟨(R u121 Z1270 121),(R Z5307 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2281,(R Z5743 u117 117),Z2281,Z2281⟩,⟨Z3355,Z6712,Z3355,Z3355⟩⟩,⟨⟨(R Z699 u94 94),Z4796,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1598,Z5406,Z1598,Z1598⟩,⟨(R u57 Z2509 57),Z5982,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z6849 u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,Z6883,(R u1 Z11 1)⟩,⟨(R u71 Z742 71),Z4832,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5438,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,Z6032,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3996 u29 29) u93 93),Z7148,(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,(R (R Z4973 u29 29) u93 93),Z897,Z897⟩,⟨Z1919,(R (R Z5570 u29 29) u93 93),Z1919,Z1919⟩,⟨(R Z2850 u23 23),Z6272,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u65 Z428 65),Z4352,Z7562,(R u65 Z428 65)⟩,⟨Z1108,(R (R Z5208 u29 29) u93 93),Z1108,Z1108⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5653 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6508 u99 99),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z577,Z4650,Z577,Z577⟩,⟨(R u92 Z1369 92),(R Z5340 u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u126 Z2384 126),Z5817,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,(R Z6741 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R Z6910 u99 99),(R u65 Z27 65)⟩,⟨Z785,Z4862,Z785,Z785⟩,⟨Z1746,(R Z5505 u117 117),Z1746,Z1746⟩,⟨Z2640,Z6080,Z2640,Z2640⟩⟩,⟨⟨Z291,Z4060,(R Z7220 u99 99),Z291⟩,⟨(R (R Z942 u20 20) u23 23),Z4990,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5586 u29 29) u93 93),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2885,Z6340,Z2885,Z2885⟩⟩,⟨⟨Z469,(R (R (R Z4405 u29 29) u93 93) u117 117),Z7703,Z469⟩,⟨(R u71 Z1175 71),Z5236,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2221 107),(R Z5690 u100 100),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6600,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z606,(R (R Z4737 u29 29) u93 93),Z606,Z606⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5361 u100 100),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2430,Z5854,Z2430,Z2430⟩,⟨Z3491,(R Z6772 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z7018 u99 99),(R u1 Z43 1)⟩,⟨Z807,Z4922,Z807,Z807⟩,⟨(R Z1790 u43 43),(R (R (R Z5525 u29 29) u93 93) u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2672,(R Z6142 u99 99),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z324 71),Z4204,(R Z7325 u99 99),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5014,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u71 Z2023 71),Z5605,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6394,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z491,Z4437,(R Z7801 u99 99),Z491⟩,⟨(R u84 Z1221 84),Z5270,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2258,(R Z5713 u117 117),Z2258,Z2258⟩,⟨Z3324,(R Z6652 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u30 Z655 30),Z4777,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1553,Z5391,Z1553,Z1553⟩,⟨(R u40 Z2472 40),Z5956,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3550,Z6798,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R Z7075 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),Z4949,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1835 40),(R (R Z5544 u29 29) u93 93),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u84 Z2710 84),Z6212,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z386 u104 104),Z4276,Z7464,(R Z386 u104 104)⟩,⟨(R (R Z1049 u23 23) u29 29),Z5044,(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨(R u57 Z2093 57),Z5633,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2964 121),Z6448,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z546,(R Z4506 u100 100),Z546,Z546⟩,⟨(R Z1282 u93 93),Z5314,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5750,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,Z6716,Z3373,Z3373⟩⟩,⟨⟨(R Z704 u94 94),Z4800,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1603 u93 93),Z5415,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2535 121),Z5994,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z6855,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,Z6887,(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R Z4838 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5448 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),Z6042,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4006,(R Z7156 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z4977 u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1923 u117 117),(R (R Z5574 u29 29) u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2859,Z6292,Z2859,Z2859⟩⟩,⟨⟨Z440,(R (R (R Z4376 u29 29) u93 93) u100 100),Z7601,Z440⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5223 u29 29) u93 93) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2166,(R Z5665 u100 100),Z2166,Z2166⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6524,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u92 Z582 92),Z4666,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u92 Z1375 92),Z5346,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u126 Z2391 126),Z5829,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z6746,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,Z6928,(R u65 Z31 65)⟩,⟨Z794,Z4866,Z794,Z794⟩,⟨Z1758,(R (R Z5511 u29 29) u93 93),Z1758,Z1758⟩,⟨Z2657,Z6100,Z2657,Z2657⟩⟩,⟨⟨Z295,Z4072,Z7263,Z295⟩,⟨(R u84 Z948 84),(R Z4996 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5591 u100 100),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2911,Z6350,Z2911,Z2911⟩⟩,⟨⟨Z478,(R (R Z4410 u29 29) u93 93),(R Z7715 u99 99),Z478⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5245,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5696 u100 100),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6620,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z623 u29 29),Z4744,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5366,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u107 Z2434 107),(R Z5859 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,Z6780,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z7045,(R u65 Z63 65)⟩,⟨Z811,Z4934,Z811,Z811⟩,⟨Z1821,(R (R (R Z5529 u29 29) u93 93) u100 100),Z1821,Z1821⟩,⟨Z2680,Z6162,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z328 71),Z4232,Z7375,(R u71 Z328 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5019,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u40 Z2036 40),Z5612,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u121 Z2952 121),Z6408,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z499,(R Z4456 u117 117),Z7815,Z499⟩,⟨(R u84 Z1225 84),(R Z5288 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2262,(R Z5728 u117 117),Z2262,Z2262⟩,⟨Z3328,Z6672,Z3328,Z3328⟩⟩,⟨⟨Z680,Z4784,Z680,Z680⟩,⟨(R (R Z1574 u23 23) u29 29),Z5396,(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,⟨Z2487,Z5964,Z2487,Z2487⟩,⟨Z3572,(R Z6811 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,Z7080,(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,Z4953,Z873,Z873⟩,⟨Z1876,(R (R Z5549 u29 29) u93 93),Z1876,Z1876⟩,⟨(R (R Z2741 u54 54) u61 61),Z6228,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),Z4292,(R Z7472 u99 99),(R u1 Z395 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5048,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z5637,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6464,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,Z4526,Z551,Z551⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5327 u29 29) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2323,Z5771,Z2323,Z2323⟩,⟨Z3384,Z6723,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4813 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u30 Z1608 30),(R (R Z5421 u29 29) u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2548 121),(R Z6002 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z6860,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z6892,(R u65 Z19 65)⟩,⟨Z771,(R (R Z4845 u100 100) u117 117),Z771,Z771⟩,⟨Z1723,(R Z5484 u117 117),Z1723,Z1723⟩,⟨Z2620,Z6052,Z2620,Z2620⟩⟩,⟨⟨(R Z269 u8 8),Z4022,Z7173,(R Z269 u8 8)⟩,⟨Z907,Z4981,Z907,Z907⟩,⟨Z1931,(R (R Z5578 u29 29) u93 93),Z1931,Z1931⟩,⟨(R Z2872 u117 117),Z6308,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z453,(R (R Z4384 u29 29) u93 93),(R Z7614 u99 99),Z453⟩,⟨(R u71 Z1161 71),(R (R Z5228 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,(R Z5669 u100 100),Z2180,Z2180⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6572,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z587,Z4700,Z587,Z587⟩,⟨Z1384,Z5351,Z1384,Z1384⟩,⟨Z2404,Z5836,Z2404,Z2404⟩,⟨Z3447,Z6755,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z6942,Z35⟩,⟨Z798,Z4886,Z798,Z798⟩,⟨(R Z1762 u100 100),(R (R Z5516 u29 29) u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2663 u99 99),Z6114,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z311 7),Z4084,(R Z7275 u99 99),(R u7 Z311 7)⟩,⟨(R u84 Z997 84),(R Z5000 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1990 7),(R Z5595 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6360,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4416 u29 29) u93 93),Z7774,Z483⟩,⟨(R u84 Z1209 84),(R Z5253 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5700 u100 100),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R Z3259 u128 128),(R Z6632 u99 99),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z646 u93 93),Z4748,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5371,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u107 Z2439 107),(R Z5865 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3517,(R Z6786 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,Z7053,(R u65 Z67 65)⟩,⟨(R u65 Z840 65),Z4939,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1825 40),(R (R Z5534 u29 29) u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2694,Z6176,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),Z4244,(R Z7416 u99 99),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5034,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u40 Z2047 40),Z5616,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z2956 121),(R Z6422 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4474 u100 100),(R Z7828 u99 99),(R Z518 u43 43)⟩,⟨Z1232,Z5302,Z1232,Z1232⟩,⟨(R u107 Z2274 107),Z5738,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3341,Z6702,Z3341,Z3341⟩⟩,⟨⟨Z689,Z4789,Z689,Z689⟩,⟨Z1586,Z5401,Z1586,Z1586⟩,⟨(R (R Z2504 u104 104) u128 128),Z5974,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3610,(R Z6822 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3947,Z7103,(R Z163 u8 8)⟩,⟨(R Z886 u20 20),Z4961,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1888,(R (R Z5561 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2827,Z6240,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z404 1),Z4304,(R Z7505 u99 99),(R u1 Z404 1)⟩,⟨(R u30 Z1078 30),Z5054,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2126 121),Z5641,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z6480,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,Z4546,Z561,Z561⟩,⟨(R Z1339 u94 94),(R (R Z5332 u29 29) u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2342,Z5778,Z2342,Z2342⟩,⟨Z3390,Z6731,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4820 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5426 u29 29) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2576,Z6014,Z2576,Z2576⟩,⟨Z3689,(R Z6865 u99 99),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z6878,(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R Z4826 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5431 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2589,Z6024,Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3986,Z7143,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z4969 u29 29) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1898,(R (R Z5566 u29 29) u93 93),Z1898,Z1898⟩,⟨Z2839,Z6264,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4342,Z7538,(R u65 Z422 65)⟩,⟨Z1088,Z5205,Z1088,Z1088⟩,⟨Z2145,(R Z5647 u117 117),Z2145,Z2145⟩,⟨(R u121 Z3046 121),Z6500,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z573,Z4628,Z573,Z573⟩,⟨(R Z1364 u28 28),(R (R Z5337 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),(R Z5785 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z6737,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,Z6898,(R u65 Z24 65)⟩,⟨(R Z782 u8 8),Z4853,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨Z2634,Z6068,Z2634,Z2634⟩⟩,⟨⟨Z288,Z4042,Z7199,Z288⟩,⟨Z917,(R Z4987 u117 117),Z917,Z917⟩,⟨Z1968,(R (R (R Z5583 u29 29) u93 93) u117 117),Z1968,Z1968⟩,⟨(R Z2877 u117 117),Z6326,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z462,(R (R Z4400 u29 29) u93 93),Z7661,Z462⟩,⟨(R u71 Z1171 71),(R (R Z5233 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,(R Z5686 u100 100),Z2188,Z2188⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6592,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u92 Z592 92),Z4734,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5358 u100 100),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2427 u43 43),Z5850,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3472,Z6762,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,Z7005,(R u1 Z40 1)⟩,⟨Z804,Z4893,Z804,Z804⟩,⟨(R Z1787 u43 43),(R (R (R Z5521 u29 29) u93 93) u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,Z6128,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),Z4192,Z7301,(R u71 Z320 71)⟩,⟨(R u84 Z1002 84),(R Z5008 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z5601,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z488,Z4429,Z7796,Z488⟩,⟨Z1217,Z5260,Z1217,Z1217⟩,⟨Z2255,(R Z5706 u100 100),Z2255,Z2255⟩,⟨Z3319,(R Z6646 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z652,Z4771,Z652,Z652⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5379,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,(R Z5871 u117 117),Z2454,Z2454⟩,⟨Z3546,Z6792,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7069,Z88⟩,⟨(R u65 Z851 65),Z4945,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1831 40),(R (R Z5539 u29 29) u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2703,Z6200,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z365 71),(R Z4266 u100 100),Z7457,(R u71 Z365 71)⟩,⟨(R (R Z1044 u23 23) u29 29),Z5040,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z2083,Z5629,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z6442,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4494 u100 100),Z7851,(R u107 Z535 107)⟩,⟨(R u121 Z1271 121),(R Z5309 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2294 u100 100),Z5746,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3357,Z6713,Z3357,Z3357⟩⟩,⟨⟨(R Z701 u94 94),Z4797,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1600 u93 93),Z5407,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2512 57),Z5984,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z6852,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z6884,(R u1 Z12 1)⟩,⟨(R u71 Z745 71),(R Z4834 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),Z5440,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2607 u118 118),Z6036,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3998,(R Z7152 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z899,(R (R Z4974 u29 29) u93 93),Z899,Z899⟩,⟨(R Z1920 u117 117),(R (R Z5571 u29 29) u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2856,Z6280,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4371 u29 29) u93 93),Z7563,(R u65 Z430 65)⟩,⟨Z1114,Z5209,Z1114,Z1114⟩,⟨(R Z2160 u58 58),(R Z5655 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3057 121),Z6512,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u92 Z578 92),Z4652,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1370 92),Z5341,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u126 Z2386 126),Z5818,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z6742,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z6923,(R u65 Z28 65)⟩,⟨Z787,Z4863,Z787,Z787⟩,⟨Z1755,Z5507,Z1755,Z1755⟩,⟨Z2643,Z6088,Z2643,Z2643⟩⟩,⟨⟨Z292,(R (R Z4067 u29 29) u93 93),(R Z7241 u99 99),Z292⟩,⟨(R Z943 u23 23),(R Z4991 u100 100),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1975 u118 118),(R Z5587 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u40 Z2888 40),Z6342,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z472,(R (R (R Z4406 u29 29) u93 93) u117 117),(R Z7705 u99 99),Z472⟩,⟨Z1177,Z5237,Z1177,Z1177⟩,⟨(R u107 Z2222 107),(R Z5691 u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3211,(R Z6602 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z612,Z4738,Z612,Z612⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5362 u100 100),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2431,Z5855,Z2431,Z2431⟩,⟨Z3493,Z6775,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,Z7032,(R u1 Z44 1)⟩,⟨Z808,(R (R Z4923 u29 29) u93 93),Z808,Z808⟩,⟨(R Z1791 u43 43),(R (R (R Z5526 u29 29) u93 93) u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2674,(R Z6144 u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z325 71),(R Z4208 u100 100),Z7351,(R u71 Z325 71)⟩,⟨(R u84 Z1006 84),Z5015,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5607,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2949 121),Z6396,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z492,Z4442,Z7806,Z492⟩,⟨Z1222,Z5274,Z1222,Z1222⟩,⟨Z2259,Z5715,Z2259,Z2259⟩,⟨Z3325,Z6664,Z3325,Z3325⟩⟩,⟨⟨Z657,Z4781,Z657,Z657⟩,⟨Z1559,Z5392,Z1559,Z1559⟩,⟨(R (R Z2477 u46 46) u64 64),Z5958,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3564,(R Z6799 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,Z7076,(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,Z4950,Z859,Z859⟩,⟨(R u40 Z1836 40),(R (R Z5545 u29 29) u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2713 u100 100),Z6218,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z387,Z4284,Z7466,Z387⟩,⟨(R Z1070 u93 93),Z5045,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5634 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6450,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,(R Z4508 u100 100),Z547,Z547⟩,⟨Z1288,(R Z5315 u100 100),Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),Z5751,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,Z6717,Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4801 u100 100),Z705,Z705⟩,⟨Z1604,(R (R Z5418 u29 29) u93 93),Z1604,Z1604⟩,⟨(R u121 Z2541 121),Z5996,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z6856 u99 99),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,Z6888,(R u1 Z16 1)⟩,⟨(R u71 Z751 71),(R Z4839 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5449 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u118 118),Z6044,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z247,Z4010,Z7159,Z247⟩,⟨(R u84 Z904 84),(R (R Z4978 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R (R Z5575 u29 29) u93 93),Z1924,Z1924⟩,⟨Z2860,Z6296,Z2860,Z2860⟩⟩,⟨⟨Z443,(R (R Z4379 u29 29) u93 93),Z7603,Z443⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5224 u29 29) u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2173,(R Z5666 u100 100),Z2173,Z2173⟩,⟨Z3071,Z6526,Z3071,Z3071⟩⟩,⟨⟨Z583,Z4670,Z583,Z583⟩,⟨(R u92 Z1376 92),Z5347,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u126 Z2393 126),Z5831,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z6747,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,Z6937,(R u65 Z32 65)⟩,⟨Z795,Z4867,Z795,Z795⟩,⟨(R Z1759 u100 100),(R (R Z5513 u29 29) u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2660 u99 99),Z6104,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z296,(R Z4076 u100 100),(R Z7265 u99 99),Z296⟩,⟨(R u84 Z950 84),(R Z4997 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5592 u100 100),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z6354,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z479,(R (R Z4411 u29 29) u93 93),Z7728,Z479⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5246,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z5697 u100 100),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6622,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4745,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5367,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2435,Z5860,Z2435,Z2435⟩,⟨Z3503,Z6782,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R Z7046 u99 99),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),Z4935,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R (R Z5530 u29 29) u93 93) u100 100),Z1822,Z1822⟩,⟨Z2683,Z6164,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z329 71),Z4236,(R Z7377 u99 99),(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5020,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u40 Z2041 40),(R Z5613 u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2953 121),Z6416,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z514,Z4464,Z7817,Z514⟩,⟨(R u84 Z1226 84),Z5296,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2269 107),Z5732,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3335,Z6694,Z3335,Z3335⟩⟩,⟨⟨Z682,(R (R Z4785 u29 29) u93 93),Z682,Z682⟩,⟨(R (R Z1577 u23 23) u29 29),Z5397,(R (R Z1577 u23 23) u29 29),(R (R Z1577 u23 23) u29 29)⟩,⟨Z2493,Z5968,Z2493,Z2493⟩,⟨Z3579,Z6812,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3915,(R Z7088 u99 99),Z141⟩,⟨Z881,(R Z4954 u100 100),Z881,Z881⟩,⟨Z1879,(R (R Z5550 u29 29) u93 93),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z6232,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4293,Z7477,(R u1 Z398 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5049,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5638,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3018,(R Z6468 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z553,Z4532,Z553,Z553⟩,⟨(R u92 Z1316 92),(R (R (R Z5328 u29 29) u93 93) u100 100),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2325,Z5772,Z2325,Z2325⟩,⟨Z3385,(R Z6724 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4814 u29 29) u93 93) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1609 30),(R (R Z5423 u29 29) u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2556 u117 117),(R Z6004 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,Z6861,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z6893,(R u65 Z20 65)⟩,⟨Z774,(R Z4846 u100 100),Z774,Z774⟩,⟨Z1724,Z5487,Z1724,Z1724⟩,⟨Z2623,Z6054,Z2623,Z2623⟩⟩,⟨⟨(R Z270 u8 8),Z4024,(R Z7181 u99 99),(R Z270 u8 8)⟩,⟨Z908,Z4983,Z908,Z908⟩,⟨(R u40 Z1937 40),(R (R Z5579 u29 29) u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2873 u117 117),Z6316,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z454,(R (R Z4391 u29 29) u93 93),(R Z7615 u99 99),Z454⟩,⟨(R u71 Z1163 71),(R (R Z5229 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,(R Z5670 u100 100),Z2183,Z2183⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6574 u99 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z588 92),Z4704,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1385,(R Z5352 u100 100),Z1385,Z1385⟩,⟨Z2415,(R Z5839 u117 117),Z2415,Z2415⟩,⟨Z3449,Z6756,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z6951,(R u1 Z36 1)⟩,⟨Z799,Z4887,Z799,Z799⟩,⟨Z1763,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1763,Z1763⟩,⟨(R Z2664 u99 99),Z6116,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z315 7),Z4094,(R Z7276 u99 99),(R u7 Z315 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5002,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1992 7),(R Z5596 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z6368,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4419 u29 29) u93 93),(R Z7778 u99 99),Z484⟩,⟨Z1210,(R Z5255 u100 100),Z1210,Z1210⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5701 u100 100),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R Z3260 u128 128),(R Z6638 u99 99),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z647,Z4749,Z647,Z647⟩,⟨(R u92 Z1443 92),Z5372,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2440 107),Z5866,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,Z6787,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,Z7059,(R u65 Z68 65)⟩,⟨(R u65 Z843 65),(R Z4940 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R (R Z5535 u29 29) u93 93),Z1827,Z1827⟩,⟨(R u84 Z2696 84),Z6180,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z333 71),Z4248,(R Z7427 u99 99),(R u71 Z333 71)⟩,⟨(R u84 Z1015 84),Z5036,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u40 (R Z2052 u8 8) 40),Z5625,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨(R u121 Z2957 121),(R Z6424 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4482 u100 100),(R Z7829 u99 99),(R Z519 u43 43)⟩,⟨Z1235,(R Z5303 u117 117),Z1235,Z1235⟩,⟨(R u107 Z2275 107),Z5740,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3351,Z6704,Z3351,Z3351⟩⟩,⟨⟨Z691,Z4792,Z691,Z691⟩,⟨Z1588,Z5402,Z1588,Z1588⟩,⟨(R (R Z2505 u104 104) u128 128),Z5976,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3611,Z6831,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3963,(R Z7121 u99 99),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z887 u20 20),Z4963,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1893,Z1893⟩,⟨Z2828,Z6244,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z405 1),Z4308,Z7531,(R u1 Z405 1)⟩,⟨Z1079,Z5055,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z5642,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z6484,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z564,Z4562,Z564,Z564⟩,⟨Z1341,(R (R Z5333 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2344,(R Z5779 u117 117),Z2344,Z2344⟩,⟨Z3412,Z6732,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u92 Z1637 92),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6016,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3690,(R Z6866 u99 99),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,Z6879,(R u1 Z6 1)⟩,⟨(R u71 Z739 71),Z4828,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z5433,Z1659,Z1659⟩,⟨Z2590,Z6028,Z2590,Z2590⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3988,(R Z7145 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z4971 u29 29) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1899,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1899,Z1899⟩,⟨Z2842,(R Z6266 u99 99),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z424 65),Z4347,Z7542,(R u65 Z424 65)⟩,⟨Z1103,Z5206,Z1103,Z1103⟩,⟨Z2151,(R Z5649 u117 117),Z2151,Z2151⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6502,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z574,Z4638,Z574,Z574⟩,⟨(R Z1365 u28 28),(R (R Z5338 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z5786,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z6739,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,Z6899,(R u65 Z25 65)⟩,⟨(R Z783 u8 8),(R Z4855 u117 117),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1743,Z5498,Z1743,Z1743⟩,⟨Z2635,(R Z6074 u99 99),Z2635,Z2635⟩⟩,⟨⟨Z289,Z4046,Z7200,Z289⟩,⟨(R (R Z938 u20 20) u23 23),Z4988,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5584 u29 29) u93 93),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2878,Z6328,Z2878,Z2878⟩⟩,⟨⟨Z465,(R (R Z4403 u29 29) u93 93),(R Z7698 u99 99),Z465⟩,⟨(R u71 Z1172 71),(R (R Z5234 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2216 107),(R Z5687 u100 100),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3198 126),Z6594,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z594,Z4735,Z594,Z594⟩,⟨(R u92 Z1426 92),(R (R Z5359 u100 100) u117 117),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u107 Z2428 107),Z5852,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3488,Z6764,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7007,(R u1 Z41 1)⟩,⟨Z805,Z4901,Z805,Z805⟩,⟨Z1788,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1788,Z1788⟩,⟨Z2669,Z6136,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4199 u29 29) u93 93),Z7303,(R u71 Z321 71)⟩,⟨(R u84 Z1003 84),Z5009,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2018 71),Z5602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6386,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z489,Z4431,(R Z7799 u99 99),Z489⟩,⟨(R u84 Z1219 84),(R Z5264 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2256,Z5710,Z2256,Z2256⟩,⟨Z3320,(R Z6648 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z653,(R Z4772 u100 100),Z653,Z653⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5380,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u40 Z2459 40),Z5872,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3547,Z6793,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,Z7073,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),Z4946,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R (R Z5540 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u84 Z2705 84),(R Z6206 u99 99),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4268 u100 100),Z7459,(R u71 Z366 71)⟩,⟨(R Z1046 u23 23),Z5042,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2089 57),Z5631,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6444,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4496 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1276 121),Z5310,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5747 u117 117),Z2295,Z2295⟩,⟨Z3359,Z6714,Z3359,Z3359⟩⟩,⟨⟨(R Z702 u94 94),Z4798,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1601 u93 93),Z5409,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u57 Z2518 57),Z5986,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,Z6853,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,Z6885,(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z4836,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),(R Z5443 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2608 u118 118),Z6038,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4002 u100 100),(R Z7154 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z901 84),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1921 u117 117),(R (R Z5572 u29 29) u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2857,Z6284,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4372 u29 29) u93 93),(R Z7581 u99 99),(R u65 Z431 65)⟩,⟨(R Z1123 u94 94),Z5221,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5661 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6518,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u92 Z580 92),Z4654,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1372 92),Z5342,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u126 Z2388 126),Z5827,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,Z6744,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R Z6925 u99 99),(R u65 Z29 65)⟩,⟨Z788,(R Z4864 u117 117),Z788,Z788⟩,⟨Z1756,(R (R (R Z5509 u29 29) u93 93) u100 100),Z1756,Z1756⟩,⟨Z2646,Z6092,Z2646,Z2646⟩⟩,⟨⟨Z293,(R (R Z4068 u29 29) u93 93),(R Z7258 u99 99),Z293⟩,⟨(R u84 Z945 84),(R Z4992 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5588 u100 100),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u40 Z2897 40),Z6344,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z473,(R (R (R Z4407 u29 29) u93 93) u117 117),Z7708,Z473⟩,⟨Z1182,Z5241,Z1182,Z1182⟩,⟨(R u107 Z2225 107),(R Z5693 u100 100),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3231,(R Z6604 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R Z620 u29 29),(R Z4739 u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u92 Z1432 92),Z5363,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u107 Z2432 107),Z5856,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3498,Z6777,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,Z7036,(R u1 Z45 1)⟩,⟨Z809,Z4924,Z809,Z809⟩,⟨(R u40 Z1819 40),(R (R (R Z5527 u29 29) u93 93) u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2677,Z6148,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z326 71),Z4210,(R Z7370 u99 99),(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5016,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u40 Z2031 40),Z5610,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 Z2950 121),Z6400,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,Z4448,Z7813,Z493⟩,⟨Z1223,Z5275,Z1223,Z1223⟩,⟨Z2260,Z5716,Z2260,Z2260⟩,⟨Z3326,Z6666,Z3326,Z3326⟩⟩,⟨⟨Z663,Z4782,Z663,Z663⟩,⟨Z1560,Z5394,Z1560,Z1560⟩,⟨Z2481,Z5960,Z2481,Z2481⟩,⟨Z3568,Z6806,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,Z7078,(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,Z4951,Z864,Z864⟩,⟨(R u40 Z1837 40),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2735,Z6224,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z389 1),Z4286,(R Z7470 u99 99),(R u1 Z389 1)⟩,⟨(R Z1072 u117 117),Z5046,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2115 121),Z5635,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6452,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,(R Z4510 u100 100),Z548,Z548⟩,⟨(R u30 Z1293 30),Z5321,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5768,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3378,Z6718,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4803,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u93 93),(R (R (R Z5419 u29 29) u93 93) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2542 121),Z5998,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z6857,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,Z6889,(R u1 Z17 1)⟩,⟨Z758,(R Z4842 u100 100),Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z5451 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6046,Z2613,Z2613⟩⟩,⟨⟨Z267,Z4012,Z7161,Z267⟩,⟨(R u84 Z905 84),(R Z4979 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 Z1925 40),(R (R Z5576 u29 29) u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2868,Z6300,Z2868,Z2868⟩⟩,⟨⟨Z446,(R (R Z4380 u29 29) u93 93),(R Z7605 u99 99),Z446⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5225 u29 29) u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2175,(R Z5667 u100 100),Z2175,Z2175⟩,⟨(R (R Z3092 u58 58) u64 64),Z6528,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z584 92),Z4684,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1378,Z5349,Z1378,Z1378⟩,⟨(R u126 Z2394 126),(R Z5832 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z6749,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R Z6939 u99 99),(R u65 Z33 65)⟩,⟨Z796,Z4882,Z796,Z796⟩,⟨(R Z1760 u100 100),(R (R Z5514 u29 29) u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2661,Z6108,Z2661,Z2661⟩⟩,⟨⟨Z297,Z4081,(R Z7272 u99 99),Z297⟩,⟨(R u84 Z952 84),(R (R Z4998 u100 100) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5593 u100 100),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6356,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z480,(R (R Z4412 u29 29) u93 93),(R Z7769 u99 99),Z480⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5248 u100 100),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u107 Z2238 107),(R (R Z5698 u100 100) u117 117),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3257,Z6628,Z3257,Z3257⟩⟩,⟨⟨Z629,Z4746,Z629,Z629⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5368,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2437,Z5861,Z2437,Z2437⟩,⟨Z3505,Z6784,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z7049,(R u65 Z65 65)⟩,⟨(R u1 Z817 1),Z4937,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1823 40),(R (R (R Z5531 u29 29) u93 93) u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2689 u20 20),Z6168,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4240 u117 117),(R Z7379 u99 99),(R u71 Z330 71)⟩,⟨(R u84 Z1012 84),Z5030,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u40 Z2042 40),Z5614,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2954 121),Z6418,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4467,(R Z7820 u99 99),(R Z515 u43 43)⟩,⟨(R u84 Z1227 84),Z5297,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2271 107),Z5733,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3337,Z6696,Z3337,Z3337⟩⟩,⟨⟨Z683,Z4786,Z683,Z683⟩,⟨(R Z1578 u23 23),Z5398,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5970,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3606,Z6814,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z156,(R Z3927 u100 100),Z7091,Z156⟩,⟨Z882,Z4956,Z882,Z882⟩,⟨Z1883,(R (R Z5559 u29 29) u93 93),Z1883,Z1883⟩,⟨Z2825,Z6234,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z401 1),(R Z4300 u117 117),Z7484,(R u1 Z401 1)⟩,⟨Z1076,(R Z5051 u117 117),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5639 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3019 57),Z6472,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z555,Z4533,Z555,Z555⟩,⟨(R u92 Z1317 92),(R (R Z5329 u29 29) u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2334,Z5776,Z2334,Z2334⟩,⟨Z3386,Z6727,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4816 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R (R Z5424 u29 29) u93 93),Z1614,Z1614⟩,⟨Z2560,Z6006,Z2560,Z2560⟩,⟨Z3666,Z6862,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z6894 u99 99),(R u65 Z21 65)⟩,⟨Z777,(R Z4847 u100 100),Z777,Z777⟩,⟨Z1726,(R Z5490 u117 117),Z1726,Z1726⟩,⟨Z2629,Z6056,Z2629,Z2629⟩⟩,⟨⟨Z272,Z4026,Z7189,Z272⟩,⟨Z909,Z4984,Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5580 u29 29) u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6320,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z455,(R (R Z4392 u29 29) u93 93),(R Z7616 u99 99),Z455⟩,⟨(R u71 Z1165 71),(R (R Z5230 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,(R Z5671 u100 100),Z2185,Z2185⟩,⟨(R u92 Z3117 92),(R Z6576 u99 99),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u92 Z589 92),Z4707,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1393,(R Z5353 u100 100),Z1393,Z1393⟩,⟨(R Z2423 u43 43),Z5841,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3469,(R Z6757 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R Z6964 u99 99),(R u1 Z37 1)⟩,⟨Z800,Z4888,Z800,Z800⟩,⟨(R Z1764 u100 100),(R (R Z5518 u29 29) u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2665 u99 99),Z6120,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z4104,Z7290,(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u84 Z999 84),Z5004,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),(R Z5597 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6370,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z485,(R (R Z4420 u29 29) u93 93),(R Z7780 u99 99),Z485⟩,⟨Z1212,(R Z5256 u100 100),Z1212,Z1212⟩,⟨Z2242,(R (R Z5702 u100 100) u117 117),Z2242,Z2242⟩,⟨(R Z3261 u128 128),(R Z6640 u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z649 u93 93),Z4750,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5375,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u107 Z2444 107),Z5867,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3521,Z6789,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R Z7061 u99 99),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z4941,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R (R Z5536 u29 29) u93 93),Z1828,Z1828⟩,⟨Z2697,Z6184,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4259 u29 29) u93 93),(R Z7437 u99 99),(R u71 Z361 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5037,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5626,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R u121 Z2958 121),Z6426,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4486 u100 100),(R Z7830 u99 99),(R u107 Z523 107)⟩,⟨(R u57 Z1239 57),Z5304,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2278 107),Z5741,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3352,Z6708,Z3352,Z3352⟩⟩,⟨⟨Z693,Z4793,Z693,Z693⟩,⟨Z1589,Z5403,Z1589,Z1589⟩,⟨(R (R Z2506 u104 104) u128 128),Z5978,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3613,(R Z6832 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3974,Z7124,(R (R Z166 u8 8) u20 20)⟩,⟨(R Z888 u20 20),(R (R Z4966 u29 29) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,(R (R Z5563 u29 29) u93 93),Z1894,Z1894⟩,⟨Z2830,Z6248,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4316 u29 29) u93 93),(R Z7532 u99 99),(R u65 Z415 65)⟩,⟨(R u30 Z1081 30),(R (R Z5194 u29 29) u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2136,(R Z5643 u117 117),Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z6486,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4578,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1355,(R (R Z5334 u29 29) u93 93),Z1355,Z1355⟩,⟨Z2345,Z5780,Z2345,Z2345⟩,⟨Z3413,Z6733,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4823 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u92 Z1638 92),(R (R Z5428 u29 29) u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6018,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,(R Z6867 u99 99),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,Z6881,(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4831,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6030,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3990,Z7146,(R u7 (R u1 Z206 1) 7)⟩,⟨Z895,(R (R Z4972 u29 29) u93 93),Z895,Z895⟩,⟨(R Z1918 u117 117),(R (R Z5569 u29 29) u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2849 u23 23),(R Z6268 u99 99),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u65 Z427 65),Z4348,(R Z7548 u99 99),(R u65 Z427 65)⟩,⟨Z1105,Z5207,Z1105,Z1105⟩,⟨(R (R Z2157 u46 46) u58 58),Z5651,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z6506 u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u92 Z575 92),Z4645,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1368 92),(R (R Z5339 u29 29) u93 93),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u126 Z2382 126),Z5787,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z6740,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,Z6900,(R u65 Z26 65)⟩,⟨(R Z784 u8 8),Z4861,(R Z784 u8 8),(R Z784 u8 8)⟩,⟨Z1744,Z5502,Z1744,Z1744⟩,⟨Z2637,(R Z6076 u99 99),Z2637,Z2637⟩⟩,⟨⟨Z290,Z4056,(R Z7208 u99 99),Z290⟩,⟨(R (R Z940 u20 20) u23 23),Z4989,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5585 u29 29) u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u40 Z2884 40),Z6334,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z467,(R (R Z4404 u29 29) u93 93),Z7701,Z467⟩,⟨(R u71 Z1174 71),(R Z5235 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2219 107),(R (R Z5689 u100 100) u117 117),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3205 126),Z6596,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,Z4736,Z599,Z599⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5360 u100 100),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2429,(R Z5853 u117 117),Z2429,Z2429⟩,⟨Z3489,Z6771,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7012,(R u1 Z42 1)⟩,⟨Z806,Z4921,Z806,Z806⟩,⟨(R Z1789 u43 43),(R (R (R Z5524 u29 29) u93 93) u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2671,Z6138,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4200 u29 29) u93 93),Z7304,(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5010,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u71 Z2019 71),(R Z5604 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6392,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z490,Z4432,(R Z7800 u99 99),Z490⟩,⟨(R u84 Z1220 84),Z5267,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2257,Z5712,Z2257,Z2257⟩,⟨Z3322,(R Z6650 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z654,Z4774,Z654,Z654⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5381,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u40 Z2463 40),Z5954,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3548,Z6794,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,Z7074,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),Z4947,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R (R Z5541 u29 29) u93 93),Z1834,Z1834⟩,⟨(R u84 Z2707 84),(R Z6208 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z368 71),Z4272,(R Z7461 u99 99),(R u71 Z368 71)⟩,⟨(R (R Z1047 u23 23) u29 29),(R Z5043 u117 117),(R (R Z1047 u23 23) u29 29),(R (R Z1047 u23 23) u29 29)⟩,⟨(R u57 Z2091 57),Z5632,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),Z6446,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,(R Z4504 u100 100),Z540,Z540⟩,⟨(R u121 Z1277 121),(R (R Z5313 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z5749 u117 117),Z2310,Z2310⟩,⟨Z3372,Z6715,Z3372,Z3372⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4799 u29 29) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1602 u93 93),Z5411,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u57 Z2521 57),Z5988,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,Z6854,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,Z6886,(R u1 Z14 1)⟩,⟨(R u71 Z748 71),Z4837,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5444 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6040,Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4004 u100 100),(R Z7155 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z902 84),(R (R Z4976 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1922 u117 117),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2858,Z6288,Z2858,Z2858⟩⟩,⟨⟨Z436,(R (R (R Z4374 u29 29) u93 93) u100 100),(R Z7598 u99 99),Z436⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5222 u29 29) u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5662 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z6520,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z581,Z4662,Z581,Z581⟩,⟨(R u92 Z1373 92),Z5345,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u126 Z2390 126),(R Z5828 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3439,Z6745,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z6926,(R u65 Z30 65)⟩,⟨Z791,Z4865,Z791,Z791⟩,⟨Z1757,(R (R Z5510 u29 29) u93 93),Z1757,Z1757⟩,⟨Z2652,Z6094,Z2652,Z2652⟩⟩,⟨⟨Z294,Z4069,Z7261,Z294⟩,⟨(R u84 Z947 84),(R Z4995 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,(R Z5590 u100 100),Z1977,Z1977⟩,⟨(R (R Z2900 u54 54) u64 64),Z6348,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z476,(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z7714 u99 99),Z476⟩,⟨Z1197,Z5244,Z1197,Z1197⟩,⟨(R u107 Z2228 107),(R Z5695 u100 100),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6616,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z621,Z4741,Z621,Z621⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5365,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u107 Z2433 107),(R Z5857 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3500,Z6779,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z7037,(R u65 Z62 65)⟩,⟨Z810,(R Z4925 u100 100),Z810,Z810⟩,⟨Z1820,(R (R (R (R Z5528 u29 29) u93 93) u100 100) u117 117),Z1820,Z1820⟩,⟨Z2678,Z6156,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z327 71),Z4226,Z7373,(R u71 Z327 71)⟩,⟨(R u84 Z1008 84),Z5018,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u40 Z2035 40),Z5611,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z2951 121),Z6404,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z496,Z4452,Z7814,Z496⟩,⟨Z1224,Z5276,Z1224,Z1224⟩,⟨Z2261,Z5725,Z2261,Z2261⟩,⟨Z3327,Z6668,Z3327,Z3327⟩⟩,⟨⟨Z679,Z4783,Z679,Z679⟩,⟨Z1572,Z5395,Z1572,Z1572⟩,⟨Z2484,Z5962,Z2484,Z2484⟩,⟨Z3570,Z6810,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,Z7079,(R u71 (R u65 Z125 65) 71)⟩,⟨Z869,(R (R Z4952 u29 29) u93 93),Z869,Z869⟩,⟨Z1871,(R (R Z5548 u29 29) u93 93),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6226,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4288,(R Z7471 u99 99),(R u1 Z392 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5047 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z5636,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6460,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z550,Z4524,Z550,Z550⟩,⟨(R u30 Z1305 30),Z5326,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5770 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,Z6719,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4806,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R (R Z5420 u29 29) u93 93),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6000,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z6859,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3755,Z6890,(R u1 Z18 1)⟩,⟨Z770,(R Z4843 u100 100),Z770,Z770⟩,⟨Z1712,(R Z5453 u100 100),Z1712,Z1712⟩,⟨Z2619,Z6048,Z2619,Z2619⟩⟩,⟨⟨(R Z268 u8 8),Z4018,Z7167,(R Z268 u8 8)⟩,⟨(R u84 Z906 84),Z4980,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1928 40),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2869,Z6304,Z2869,Z2869⟩⟩,⟨⟨Z452,(R (R Z4383 u29 29) u93 93),(R Z7612 u99 99),Z452⟩,⟨(R u71 Z1158 71),(R (R Z5227 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,(R (R Z5668 u100 100) u117 117),Z2177,Z2177⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6532,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z586 92),Z4688,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1379,Z5350,Z1379,Z1379⟩,⟨Z2401,(R Z5834 u117 117),Z2401,Z2401⟩,⟨Z3446,Z6751,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z6940,(R u65 Z34 65)⟩,⟨Z797,Z4883,Z797,Z797⟩,⟨(R Z1761 u100 100),(R (R Z5515 u29 29) u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2662 u99 99),Z6112,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z308 7),Z4083,(R Z7274 u99 99),(R u7 Z308 7)⟩,⟨Z969,(R Z4999 u100 100),Z969,Z969⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5594 u100 100) u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6358,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z482,(R (R Z4415 u29 29) u93 93),Z7772,Z482⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5251 u100 100),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z5699 u100 100),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R Z3258 u128 128),(R Z6630 u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z632,(R Z4747 u117 117),Z632,Z632⟩,⟨(R u92 Z1439 92),Z5370,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u107 Z2438 107),(R Z5864 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3506,Z6785,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7051,(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R (R Z4938 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1824 40),(R (R Z5532 u29 29) u93 93),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2693,Z6172,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z331 71),Z4243,(R Z7404 u99 99),(R u71 Z331 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5033,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u40 Z2044 40),Z5615,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2955 121),Z6420,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4472 u100 100),(R Z7827 u99 99),(R Z517 u43 43)⟩,⟨Z1228,Z5301,Z1228,Z1228⟩,⟨(R u107 Z2272 107),Z5736,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3339,Z6700,Z3339,Z3339⟩⟩,⟨⟨Z687,(R Z4787 u100 100),Z687,Z687⟩,⟨(R (R Z1579 u23 23) u29 29),Z5400,(R (R Z1579 u23 23) u29 29),(R (R Z1579 u23 23) u29 29)⟩,⟨(R Z2503 u128 128),Z5972,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3609,Z6816,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3931,(R Z7100 u99 99),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z885 u20 20),Z4960,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,(R (R Z5560 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2826,Z6236,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z402 1),Z4303,(R Z7494 u99 99),(R u1 Z402 1)⟩,⟨Z1077,(R Z5052 u117 117),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5640,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3020 57),Z6478,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,Z4542,Z557,Z557⟩,⟨(R u92 Z1328 92),(R (R Z5330 u29 29) u93 93),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2336,Z5777,Z2336,Z2336⟩,⟨Z3388,Z6729,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4819 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u30 Z1620 30),(R (R Z5425 u29 29) u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2570,Z6008,Z2570,Z2570⟩,⟨Z3672,(R Z6863 u99 99),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z6895,(R u65 Z22 65)⟩,⟨(R Z779 u8 8),(R Z4848 u100 100),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1729,Z5492,Z1729,Z1729⟩,⟨Z2632,Z6058,Z2632,Z2632⟩⟩,⟨⟨Z285,Z4030,(R Z7195 u99 99),Z285⟩,⟨Z910,Z4985,Z910,Z910⟩,⟨Z1955,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1955,Z1955⟩,⟨(R Z2875 u117 117),(R Z6322 u99 99),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z456,(R (R Z4396 u29 29) u93 93),Z7628,Z456⟩,⟨(R u71 Z1167 71),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,(R Z5682 u100 100),Z2186,Z2186⟩,⟨(R Z3118 u128 128),Z6580,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z590,Z4722,Z590,Z590⟩,⟨(R u92 Z1421 92),(R Z5356 u100 100),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2425,Z5842,Z2425,Z2425⟩,⟨Z3470,Z6760,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,Z6990,(R u1 Z38 1)⟩,⟨Z802,Z4891,Z802,Z802⟩,⟨Z1768,(R (R Z5519 u29 29) u93 93),Z1768,Z1768⟩,⟨Z2666,Z6124,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z318 71),Z4112,Z7298,(R u71 Z318 71)⟩,⟨(R u84 Z1000 84),Z5006,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1995 7),Z5598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),(R Z6374 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,(R Z4422 u100 100),(R Z7781 u99 99),Z486⟩,⟨(R u84 Z1213 84),(R Z5257 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2253,(R (R Z5704 u100 100) u117 117),Z2253,Z2253⟩,⟨Z3317,(R Z6642 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z650 u93 93),Z4768,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5376,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u107 Z2446 107),Z5868,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3524,Z6790,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7062,(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z4942,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1829 40),(R (R Z5537 u29 29) u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u84 Z2699 84),Z6188,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4260 u29 29) u93 93),Z7442,(R u71 Z362 71)⟩,⟨(R u84 Z1019 84),(R Z5038 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z5627,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨(R u121 Z2959 121),Z6428,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4488 u100 100),(R Z7832 u99 99),(R u107 Z526 107)⟩,⟨(R u121 Z1265 121),Z5306,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2280,Z5742,Z2280,Z2280⟩,⟨Z3353,Z6710,Z3353,Z3353⟩⟩,⟨⟨Z696,Z4794,Z696,Z696⟩,⟨Z1597,Z5405,Z1597,Z1597⟩,⟨Z2507,Z5980,Z2507,Z2507⟩,⟨Z3619,Z6848,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3976,(R Z7138 u99 99),(R u84 Z181 84)⟩,⟨(R Z890 u20 20),(R (R (R Z4967 u29 29) u93 93) u100 100),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1895,(R (R Z5564 u29 29) u93 93),Z1895,Z1895⟩,⟨Z2833,Z6252,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z418 65),Z4318,Z7535,(R u65 Z418 65)⟩,⟨Z1082,Z5195,Z1082,Z1082⟩,⟨Z2138,Z5644,Z2138,Z2138⟩,⟨(R u57 Z3033 57),Z6488,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4582,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1358,(R (R Z5335 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2346,Z5782,Z2346,Z2346⟩,⟨Z3417,Z6734,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4824 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R Z5429 u29 29) u93 93),Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),Z6020,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,(R Z6868 u99 99),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39580 ok39580)
