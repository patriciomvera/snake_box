import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35568 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 1008898682219397160) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 8634112170965712289876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772442819) (lf 8560145016600784257046) (lf 15772442819) (lf 15772442819))) (node (node (lf 221195) (lf 981890277923356683) (lf 221195) (lf 221195)) (node (lf 57727112241161) (lf 7822284277342989189172) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 1103489670241091596) (lf 6375989319) (lf 6375989319)) (node (lf 60480320978986) (lf 7969849215037097885734) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10805715081) (lf 1117012563415990362) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 12885721152) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 7674593206973476683784) (lf 52232775721031) (lf 52232775721031)) (lf 679987)) (node (node (lf 10404368996933625331722) (lf 8855392004271011168284) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1405189058732654632) (lf 131955757547606) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101305051) (lf 7674566187574735667212) (lf 15101305051) (lf 15101305051)) (lf 3162391))) (node (node (node (lf 1597573) (lf 10469212171) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 8633886968994110799916) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 1080981565830103126) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407277777123) (lf 8191120065332397817882) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293082253) (lf 14630469643) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402121) (lf 131953475846196) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 1103496267982045206) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 8191327237512327004198) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 1117021359509012586) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 954868680830386240) (lf 106114751766697) (lf 106114751766697)) (node (lf 135804653068439) (lf 7453367386077380771848) (lf 135804653068439) (lf 135804653068439)) (lf 16712130791)) (node (node (lf 17594132365324) (lf 9150620974244193681436) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581121) (lf 16643981412) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 7305676342096147333132) (lf 6510338127) (lf 6510338127)) (lf 3227941))) (node (node (node (lf 4630618117) (lf 1080956277062172683) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 43985633099844) (lf 1035951066443448416) (lf 43985633099844) (lf 43985633099844)) (node (lf 9076870068535266394310) (lf 8191327234213792120864) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 253963) (lf 16643981319) (lf 253963) (lf 253963)) (node (lf 10994736874783114616842) (lf 9150539922645040398388) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1080987069898653840) (lf 1103496270666399806) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192058063) (lf 8560181070686570725444) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10537312389) (lf 8633850931400998748188) (lf 10537312389) (lf 10537312389)) (node (lf 434227) (lf 1008911876358930496) (lf 434227) (lf 434227)) (node (lf 14564384981) (lf 5534689831825006821388) (lf 14564384981) (lf 14564384981)) (lf 16376496348)) (node (node (lf 4228128799) (lf 8633886966795087544360) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 8486484170782192386124) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 8191264172823892541452) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244337))) (node (node (node (lf 319495) (lf 981883680853491723) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 9150548925446248644652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1103463281693196296) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282160193960349040680) (lf 7674728330355460833316) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1695903) (lf 1053958868151468039) (lf 1695903) (lf 1695903)) (node (lf 130304007577771) (lf 8634085131775761973300) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043744303020015894674) (lf 6124994647185017716744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 8560289168072744091736) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14563860629) (lf 9150449837458353291292) (lf 14563860629) (lf 14563860629)) (node (lf 1098977826827436180) (lf 126457528238156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 50033282596890) (lf 5682272791614206427148) (lf 50033282596890) (lf 50033282596890)) (lf 3211529)) (node (node (lf 14966579351) (lf 11275108392) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 8855401042256591503444) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 8781532965983954173972) (lf 123709890896033) (lf 123709890896033)) (lf 3293511)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 12953329809) (lf 1053934678895788072) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 9150666041026793046100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 8781650060673777647638) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269899) (lf 1053947873035026439) (lf 1269899) (lf 1269899)) (node (lf 2751766537) (lf 8486367063997741006900) (lf 2751766537) (lf 2751766537)) (node (lf 14027448519) (lf 1103512759985618956) (lf 14027448519) (lf 14027448519)) (node (lf 131407411962059) (lf 7453367402570055188518) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14027071633) (lf 1053965465221333003) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 136352327729216) (lf 4228243495) (lf 4228243495)) (node (lf 423386749323591702) (lf 8781397851398063046664) (lf 423386749323591702) (lf 423386749323591702)) (lf 2007251)) (node (node (lf 14698127515) (lf 981870487385358364) (lf 14698127515) (lf 14698127515)) (node (lf 12013887643) (lf 126458467762266) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 7453223273088327909388) (lf 15101305045) (lf 15101305045)) (lf 3162395))) (node (node (node (lf 1204363) (lf 1116978478555529244) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 7527136367765052981292) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 9150666042126304673878) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407277777095) (lf 7305658338692754096160) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479093893) (lf 15033524320) (lf 112710479093893) (lf 112710479093893)) (node (lf 128104984289417) (lf 8043699249423435006004) (lf 128104984289417) (lf 128104984289417)) (node (lf 12396716473473078771728) (lf 1103478676466827296) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 8781695105466144456742) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 6641584557038233780252) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 9150539929242110165056) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571222) (lf 8560181037701221892104) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2039929)) (node (node (lf 86322065875085) (lf 8264916056523206393896) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362477601) (lf 131957099724906) (lf 4362477601) (lf 4362477601)) (node (lf 105784551419033653416149022) (lf 8191120057635816423436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 11543085067) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 8486421102795223040044) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082885) (lf 8634112177562782056544) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 6494001601647080685604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385055) (lf 981896874993221643) (lf 385055) (lf 385055)) (node (lf 15771984035) (lf 8486466143189543338036) (lf 15771984035) (lf 15771984035)) (node (lf 5704933443) (lf 1103503968992739416) (lf 5704933443) (lf 5704933443)) (node (lf 131957436268750) (lf 8191327254005001420868) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 14295670933) (lf 7822230220953321111580) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 1053947873035321408) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 6124985642184786214924) (lf 136904298930389) (lf 136904298930389)) (lf 770110)) (node (node (lf 6375596059) (lf 7527136365566029725736) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 8634085144969901506636) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 8560262104693537964044) (lf 53332690018337) (lf 53332690018337)) (lf 3178809))) (node (node (node (lf 1368199) (lf 98962757812235) (lf 1368199) (lf 1368199)) (node (lf 126455112851590) (lf 8855419034664868462636) (lf 126455112851590) (lf 126455112851590)) (node (lf 8707800064226900869260) (lf 1103490769484300296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 8560289139485441769508) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473613) (lf 1117009263874179083) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 1053941275965554740) (lf 97318390243469) (lf 97318390243469)) (node (lf 48384216547396) (lf 8559964864919107715080) (lf 48384216547396) (lf 48384216547396)) (lf 132507191877809)) (node (node (lf 10805747849) (lf 123155772080156) (lf 10805747849) (lf 10805747849)) (node (lf 319511) (lf 117661971955796) (lf 319511) (lf 319511)) (node (lf 121510733439179) (lf 6272586616372495335436) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 53330676293663) (lf 136350717116456) (lf 53330676293663) (lf 53330676293663)) (node (lf 954875284410613892) (lf 8634058127770183745620) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1013431976714698912) (lf 8781650059574266019860) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 7084360466799689891884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99739700883462732043010058) (lf 8634058128869695373398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57181383196708) (lf 7231862351899992031258) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 42334217707533) (lf 1116998269764829248) (lf 42334217707533) (lf 42334217707533)) (node (lf 7046832169) (lf 112162266251316) (lf 7046832169) (lf 7046832169)) (node (lf 14966972619) (lf 1103478675661520916) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458690250) (lf 7674737338654227218470) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1543675923) (lf 128649974808587) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 8265060184905422045248) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 8560054936911655288840) (lf 122610110881943) (lf 122610110881943)) (lf 2023603)) (node (node (lf 8043492070650799079562) (lf 8634085118581622439964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11946770586) (lf 15033204832) (lf 11946770586) (lf 11946770586)) (node (lf 14832803997) (lf 6272640659568023879692) (lf 14832803997) (lf 14832803997)) (lf 3326235))) (node (node (node (lf 1597587) (lf 810740295393411083) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456714) (lf 1035947767908565082) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 128108608413863) (lf 7969786161343779700768) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7526974222789667537028) (lf 15436144742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044928033423917192) (lf 9150503893848021368884) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353741) (lf 1103500666699710496) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211047) (lf 7969849220534656024624) (lf 7584211047) (lf 7584211047))) (node (node (lf 46731190509573) (lf 756690506016423964) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030800529) (lf 8634040102376557953088) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777753) (lf 8781559980984648679432) (lf 1777753) (lf 1777753)) (lf 1121531563521933528)) (node (node (lf 720662262378037388) (lf 98967321215016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953567408) (lf 8486457149184428113996) (lf 12953567408) (lf 12953567408)) (node (lf 123710025162959) (lf 7453277316283856453644) (lf 123710025162959) (lf 123710025162959)) (lf 3162411))) (node (node (node (lf 11074117765) (lf 1035922479140667399) (lf 11074117765) (lf 11074117765)) (node (lf 810742502202319010) (lf 8265096202707324796972) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 121509793849541) (lf 1080990361923141732) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500755045) (lf 8191102056431446442020) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 1080976068271767563) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 8265123228703135580212) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 5682227753418909384712) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913489) (lf 8191264204709729747014) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 8633886960198017777692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8855491103254022799424) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 7231790286609372577804) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195139)) (node (node (lf 10805829787) (lf 864783494143279144) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1117004865827799116) (lf 15235375299) (lf 15235375299)) (node (lf 53332622901280) (lf 7305649324896429572116) (lf 53332622901280) (lf 53332622901280)) (lf 3309881))) (node (node (node (lf 1188959098322862084) (lf 1116991671687872523) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2751782949) (lf 9150593961442522431532) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 1103463281961631756) (lf 1695823) (lf 1695823)) (node (lf 131957033582760) (lf 7305703377987562766374) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5435957257) (lf 1053959969609433174) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 8855491096656953032756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 6493992579054663139336) (lf 119311307530437) (lf 119311307530437)) (lf 132506789224625)) (node (node (lf 87970997764232) (lf 131951865233436) (lf 87970997764232) (lf 87970997764232)) (node (lf 991285) (lf 128657088397396) (lf 991285) (lf 991285)) (node (lf 122610245066907) (lf 7453178237092054122508) (lf 122610245066907) (lf 122610245066907)) (lf 3293453)) (node (node (lf 10625756967207516225552) (lf 8265096200508301541416) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736546106338197510) (lf 8486511196778003169364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913040483) (lf 7231862349700968775702) (lf 6913040483) (lf 6913040483)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 1105931) (lf 1106053) (lf 1106053)) (node (lf 3422855203) (lf 8043591158634331406380) (lf 3422855203) (lf 3422855203)) (node (lf 99740291233317385788735498) (lf 8855446079352376918102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61029942616103) (lf 6494019610548032061466) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 14228185172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92919941079177) (lf 123157382692916) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845519) (lf 1103492969312894996) (lf 16040845519) (lf 16040845519)) (node (lf 1071985919098699946) (lf 8560199068592405823526) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 136347495727115) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191848) (lf 9150503900445091135552) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 122609976631447) (lf 7674638242969750470664) (lf 122609976631447) (lf 122609976631447)) (lf 1108019663920054450)) (node (node (lf 18143888187405) (lf 1053928081826021404) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592287) (lf 136354475212896) (lf 4362592287) (lf 4362592287)) (node (lf 53332690034775) (lf 7969741114352389636108) (lf 53332690034775) (lf 53332690034775)) (lf 3277089))) (node (node (node (lf 872488965) (lf 954855485616750603) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 123156845821996) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 9150621008329054142554) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 7969876233336327274528) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 15704342539) (lf 139275) (lf 139275)) (node (lf 58827026571307) (lf 954862083760619572) (lf 58827026571307) (lf 58827026571307)) (node (lf 1080987069898670284) (lf 1103496269055787046) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7449960495) (lf 8560289146082511536176) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537312403) (lf 94568469331996) (lf 10537312403) (lf 10537312403)) (node (lf 1080961228892078224) (lf 981890278594658368) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769429) (lf 8560262102494514708488) (lf 66526963769429) (lf 66526963769429)) (lf 136905574121688)) (node (node (lf 990879889489035404) (lf 8043591156435308150824) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 8265105227498765598796) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973774) (lf 7453367388276404027404) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309867))) (node (node (node (lf 13221798021) (lf 12080701492) (lf 13221798021) (lf 13221798021)) (node (lf 810742502202318980) (lf 9150539918246993887276) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130305886871693) (lf 9150639029324633423974) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642341) (lf 7453277329477995986980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302667) (lf 981901273039798283) (lf 1302667) (lf 1302667)) (node (lf 24741830492172) (lf 8855419039062914973748) (lf 24741830492172) (lf 24741830492172)) (node (lf 14430134467) (lf 7231754255613330292744) (lf 14430134467) (lf 14430134467)) (node (lf 62129789796432) (lf 8781650087062056714310) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14429708439) (lf 7822284264148849655836) (lf 14429708439) (lf 14429708439)) (node (lf 29140413874196) (lf 117661435084876) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033349713947) (lf 7969660049559096819724) (lf 50033349713947) (lf 50033349713947)) (lf 3293443)) (node (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 8043744303011894837332) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 8560036929110215540756) (lf 123710025179345) (lf 123710025179345)) (lf 3162439))) (node (node (node (lf 11342585993) (lf 12885426187) (lf 11342585993) (lf 11342585993)) (node (lf 26940786663433) (lf 9150620983040286703660) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 1103472078054785036) (lf 7449747535) (lf 7449747535)) (node (lf 1925227) (lf 8191147093527231856678) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 119853479051275) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 116561118134336) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 6494001586253917896712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1085498367650955440)) (node (node (lf 118757994446984) (lf 9150503880653881835548) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362510377) (lf 123159664394326) (lf 4362510377) (lf 4362510377)) (node (lf 999920078253867162) (lf 8559982881516640485388) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260687)) (node (node (lf 15100813471) (lf 9150548923247225389096) (lf 15100813471) (lf 15100813471)) (node (lf 118211393151171) (lf 1035944469373681748) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181492323) (lf 8191102048734865047574) (lf 7181492323) (lf 7181492323)) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 8634085125178692206632) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 9150621005030519259220) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772442787) (lf 8191291199919214952470) (lf 15772442787) (lf 15772442787))) (node (node (lf 352267) (lf 1008911876090232843) (lf 352267) (lf 352267)) (node (lf 3288670245) (lf 8043645206227906461748) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 1103496267310956556) (lf 7449731143) (lf 7449731143)) (node (lf 60480320782378) (lf 8191210143922015158310) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 11879456905) (lf 1117012562409111563) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 7969741112153366380552) (lf 48934106488855) (lf 48934106488855)) (lf 6577340466)) (node (node (lf 10404368998033136959498) (lf 9150539909450900865052) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259563) (lf 136353804124246) (lf 12819259563) (lf 12819259563)) (node (lf 14832853205) (lf 8191075021639542636556) (lf 14832853205) (lf 14832853205)) (lf 3227927))) (node (node (node (lf 1204359) (lf 1008892087498440732) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 8855247897879028072492) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 1117010363385938006) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108608643271) (lf 7453376403172240179226) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479126669) (lf 15033171975) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121808009) (lf 136351522422836) (lf 97318121808009) (lf 97318121808009)) (node (lf 12396644407632502292496) (lf 1103475377529241626) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177901) (lf 8560262118987189125158) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 1117021358502264843) (lf 12013723795) (lf 12013723795)) (node (lf 97318390276241) (lf 8486457142587358347328) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804116066455) (lf 7674728314962298044424) (lf 135804116066455) (lf 135804116066455)) (lf 16712130775)) (node (node (lf 88521223397525) (lf 8855491083462813499420) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592305) (lf 128658296356966) (lf 4362592305) (lf 4362592305)) (node (lf 6510338079) (lf 7453250294686092181516) (lf 6510338079) (lf 6510338079)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 1116985074618007563) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552483) (lf 136350985551916) (lf 95119098552483) (lf 95119098552483)) (node (lf 43985633099788) (lf 1053965465221365856) (lf 43985633099788) (lf 43985633099788)) (node (lf 9076870068535266394278) (lf 8560262115688654241824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385035) (lf 16644104312) (lf 385035) (lf 385035)) (node (lf 10994736874783047434250) (lf 8043744285419708792884) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 1103509464806129726) (lf 1728595) (lf 1728595)) (node (lf 131407411994831) (lf 8560199085085080240196) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12147990677) (lf 9150359765465805717532) (lf 12147990677) (lf 12147990677)) (node (lf 3557187619) (lf 8634085138372831739968) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930391) (lf 5682263784414951669772) (lf 136904298930391) (lf 136904298930391)) (lf 7449862207)) (node (node (lf 6375612447) (lf 8855247895680004816936) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 8634058123372137234508) (lf 13624713411) (lf 13624713411)) (node (lf 1004422578034032798) (lf 8560199054298754662412) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260721))) (node (node (node (lf 581639) (lf 1008905281637974068) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 8265123224305089069100) (lf 127004935774371) (lf 127004935774371)) (node (lf 121509793800333) (lf 1103469878763061256) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282196226605860044840) (lf 8191237164420267802660) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 927828394321723526) (lf 1053958870097805396) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 95119232770189) (lf 8855446060660679245876) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369477) (lf 6493929528659879837704) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107185) (lf 8781650096957661364312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805764233) (lf 112160655638556) (lf 10805764233) (lf 10805764233)) (node (lf 134152566636692) (lf 128656551526476) (lf 134152566636692) (lf 134152566636692)) (node (lf 423388398255423514) (lf 6272568601973985820684) (lf 423388398255423514) (lf 423388398255423514)) (lf 3227913)) (node (node (lf 14966841503) (lf 126455112319016) (lf 14966841503) (lf 14966841503)) (node (lf 116561924366530) (lf 9150548947436481200212) (lf 116561924366530) (lf 116561924366530)) (node (lf 123709622460577) (lf 7674755343157132083220) (lf 123709622460577) (lf 123709622460577)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3309935) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 1116985074618499112) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 8265123247394833252438) (lf 1663051) (lf 1663051)) (node (lf 57181383442500) (lf 8781695096670051434518) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1400971) (lf 1053947874981527616) (lf 1400971) (lf 1400971)) (node (lf 7046766629) (lf 8633941016587685855284) (lf 7046766629) (lf 7046766629)) (node (lf 14966989007) (lf 1103464382010146836) (lf 14966989007) (lf 14966989007)) (node (lf 131407411962027) (lf 8191237165519779430438) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027202705) (lf 1080987063388209163) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 7822338327135587500096) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 6494019600652427411464) (lf 119311441748167) (lf 119311441748167)) (lf 2007219)) (node (node (lf 120407194820755) (lf 8634058096983858167836) (lf 120407194820755) (lf 120407194820755)) (node (lf 12752142506) (lf 128657491050586) (lf 12752142506) (lf 12752142506)) (node (lf 15101305037) (lf 7674584201973245181964) (lf 15101305037) (lf 15101305037)) (lf 3195163))) (node (node (node (lf 1335435) (lf 1116978477548142603) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 8043645201829859950636) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 8634085152666482901082) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407277777063) (lf 7453232291282698944544) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835717) (lf 1106020) (lf 112711552835717) (lf 112711552835717)) (node (lf 792726454291169416) (lf 8265060178308352278580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085573325) (lf 1103489671583268896) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856929895) (lf 8560172049193664806954) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 7084306414808068325404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 8043744292016778559552) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 7674755336560062316552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121032793)) (node (node (lf 121506572230805) (lf 8486276985408123666472) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738289045536) (lf 136355146301546) (lf 35738289045536) (lf 35738289045536)) (node (lf 123710025195735) (lf 8560054939110678544396) (lf 123710025195735) (lf 123710025195735)) (lf 3260711))) (node (node (node (lf 11074084997) (lf 954857684640038923) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 8633995055385167888428) (lf 95119098552453) (lf 95119098552453)) (node (lf 121510062301387) (lf 8855473106447699329120) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870067985174806694) (lf 7010510435711887654948) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 1008918473160097803) (lf 647199) (lf 647199)) (node (lf 1053936882281627786) (lf 8634040095779488186420) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5704933395) (lf 1103509466953613406) (lf 5704933395) (lf 5704933395)) (node (lf 131957436235982) (lf 8560262135479863541828) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 99516339626117) (lf 8043591149838238384156) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 1080969471202197568) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 6272559594774731063308) (lf 15101272277) (lf 15101272277)) (lf 7382745150)) (node (node (lf 4228112407) (lf 7822284270745919422504) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 9150593979034708475980) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 7674566191972782178324) (lf 53332689952801) (lf 53332689952801)) (lf 3211577))) (node (node (node (lf 1630343) (lf 1053941277911760948) (lf 1630343) (lf 1630343)) (node (lf 126455045701766) (lf 9150566939844758159404) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132620) (lf 1103492968507588616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915945) (lf 6494019617145101828134) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957261) (lf 981902375571374166) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577765) (lf 1080962874132430900) (lf 130304007577765) (lf 130304007577765)) (node (lf 48384216547348) (lf 6272586614173472079880) (lf 48384216547348) (lf 48384216547348)) (lf 132507057856721)) (node (node (lf 14563942549) (lf 10469802012) (lf 14563942549) (lf 14563942549)) (node (lf 4228177943) (lf 123159530176596) (lf 4228177943) (lf 4228177943)) (node (lf 121510733439131) (lf 6493947545257412608012) (lf 121510733439131) (lf 121510733439131)) (lf 3178765)) (node (node (lf 53330676293661) (lf 8043699242826365239336) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561924366468) (lf 8855419056655101018196) (lf 116561924366468) (lf 116561924366468)) (node (lf 1013431976446263456) (lf 8560009908611962896406) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 98967589650476) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 8855419057754612645974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 7453223280784909303834) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 1116998268757737483) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727649128457) (lf 116560312827956) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714443) (lf 1103486372243030036) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458690218) (lf 8191246172719034187814) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812111379) (lf 131950455947364) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 918839883811356736) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 7231916385199915925512) (lf 135804250415303) (lf 135804250415303)) (lf 1859795)) (node (node (lf 1286173) (lf 8855446047466539712540) (lf 1286173) (lf 1286173)) (node (lf 104465551409306) (lf 126458870415456) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832738461) (lf 6494001588452941152268) (lf 14832738461) (lf 14832738461)) (lf 3178785))) (node (node (node (lf 1597603) (lf 864783491727163403) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 116559775957036) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634058123378647646346) (lf 1053962166686482522) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407143526599) (lf 7969849211738563002400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046280383705464964) (lf 15435874315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044931881915957384) (lf 7896161325630509187124) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 123709085556881) (lf 1103503965234642976) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211023) (lf 7969885249331675054128) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 8633832917002489233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 8855401031261475225664) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348821) (lf 7969930263337716285448) (lf 53332287348821) (lf 53332287348821)) (lf 136905708437736)) (node (node (lf 990879889489084564) (lf 7527082322370501181480) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953567392) (lf 8634031101774372962380) (lf 12953567392) (lf 12953567392)) (node (lf 123710025162911) (lf 7674638245168773726220) (lf 123710025162911) (lf 123710025162911)) (lf 3195179))) (node (node (node (lf 13221601413) (lf 1116987273641295883) (lf 13221601413) (lf 13221601413)) (node (lf 774711505958748292) (lf 954857685714108460) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130305886871749) (lf 1117019159478976612) (lf 130305886871749) (lf 130305886871749)) (node (lf 57731273498665) (lf 8560036937906308562980) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187975) (lf 1117004865827602443) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 981883681524891700) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 6124949611188743929864) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913457) (lf 8560199086184591867974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 9150395794262824747036) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 9150639008433912496192) (lf 3557187621) (lf 3557187621)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139)) (lf 3227907)) (node (node (lf 10805829783) (lf 8633941009990616088616) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 8855473095452583051340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332622835744) (lf 7674584206371291693076) (lf 53332622835744) (lf 53332622835744)) (lf 3326265))) (node (node (node (lf 9740061023700435124228) (lf 1116991672963498036) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 1035922479141126188) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 1103464381473275916) (lf 5436465227) (lf 5436465227)) (node (lf 136355080093864) (lf 7453277330577507614758) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 3288604689) (lf 1117010364392734806) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 9150639001836842729524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237829) (lf 7453223270889304653832) (lf 121510599237829) (lf 121510599237829)) (lf 1085498367919587536)) (node (node (lf 972865490509791368) (lf 136349911810076) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 532521) (lf 131955623329876) (lf 532521) (lf 532521)) (node (lf 122610245001371) (lf 7674539165976971395084) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 10805829789) (lf 954855486690852904) (lf 10805829789) (lf 10805829789)) (node (lf 12027736550504384708614) (lf 8634085149367948017748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181475939) (lf 6494001593950499291158) (lf 7181475939) (lf 7181475939)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 123154362793995) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 8264952087519248678956) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 9150593984532266614870) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273252903) (lf 7305676349792728727578) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447402149) (lf 12080414772) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 1103496267847827476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177963) (lf 8781559997477323096102) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403094675) (lf 1053968765702455398) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 7896161332227578953792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 7969786148149640167432) (lf 118211661586583) (lf 118211661586583)) (lf 2040053)) (node (node (lf 17594132414484) (lf 1080949679992897564) (lf 17594132414484) (lf 17594132414484)) (node (lf 516143) (lf 15435874404) (lf 516143) (lf 516143)) (node (lf 6510338139) (lf 8191102043237306908684) (lf 6510338139) (lf 6510338139)) (lf 3293473))) (node (node (node (lf 1409359877) (lf 1008898681950502923) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 11543543852) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 8855491117547673960538) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 8191237162221244547104) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 15704612970) (lf 253969) (lf 253969)) (node (lf 58826892337187) (lf 8486457135990288580660) (lf 58826892337187) (lf 58826892337187)) (node (lf 1008921229322190992) (lf 1103492971191943216) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 110620845065368920025317422) (lf 7674728344649111994430) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147925139) (lf 7527046286976412385308) (lf 12147925139) (lf 12147925139)) (node (lf 1080969475564863632) (lf 8634058116775067467840) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1549304248956297302) (lf 8781623031379431981064) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 2007277)) (node (node (lf 1302559) (lf 8264952085320225423400) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 8486466156383682871372) (lf 4765294659) (lf 4765294659)) (node (lf 8265145767599913156766) (lf 7453376395475658784780) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326251))) (node (node (node (lf 1105927) (lf 12080021515) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 8043744281021662281772) (lf 3154452519) (lf 3154452519)) (node (lf 121510062301381) (lf 9150666050922397696102) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454227497) (lf 8560081973902582349860) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695883) (lf 1008922873824018516) (lf 1695883) (lf 1695883)) (node (lf 26391299260428) (lf 9150566944242804670516) (lf 26391299260428) (lf 26391299260428)) (node (lf 14430134419) (lf 7453115184498247565320) (lf 14430134419) (lf 14430134419)) (node (lf 62129789796400) (lf 8191291228506517274698) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 963857191810515078) (lf 8043645193033766928412) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99517816152213) (lf 119860458373196) (lf 99517816152213) (lf 99517816152213)) (node (lf 51683154083914) (lf 8191020978444014092300) (lf 51683154083914) (lf 51683154083914)) (lf 3318163)) (node (node (lf 12819095707) (lf 117659019165736) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 8265105231896812109908) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179297) (lf 7453250299084138692628) (lf 123710025179297) (lf 123710025179297)) (lf 3211591))) (node (node (node (lf 756683911430455428) (lf 12886040640) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128487) (lf 9150638997438796218412) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 1103473177566429196) (lf 5302214727) (lf 5302214727)) (node (lf 61030076801099) (lf 8560081975002093977638) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715085) (lf 1053962168632688730) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 117660629778496) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 7231871349203642138632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1085497268139327664)) (node (node (lf 118757994430600) (lf 954848889621086236) (lf 118757994430600) (lf 118757994430600)) (node (lf 8120705077) (lf 14362116182) (lf 8120705077) (lf 8120705077)) (node (lf 999920078253801626) (lf 8781343810401557757964) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293455)) (node (node (lf 123708011454623) (lf 981877084455125032) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007486173379) (lf 1053958868151599188) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772475619) (lf 8560036930209727168534) (lf 15772475619) (lf 15772475619)) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 9150593959243499175976) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035945575395639430) (lf 8855491114249139077204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1053968771877191842) (lf 8191327228716233981974) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 614411) (lf 105562176782400) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 8265006135112823734324) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1103503963892465676) (lf 7449862223) (lf 7449862223)) (node (lf 58830449360938) (lf 8560145025396877279270) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14026940553) (lf 123152013983755) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 128655746220096) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 8191102041038283653128) (lf 52232641470535) (lf 52232641470535)) (lf 2023669)) (node (node (lf 10671595675) (lf 963856088875843612) (lf 10671595675) (lf 10671595675)) (node (lf 12819259547) (lf 123159932829786) (lf 12819259547) (lf 12819259547)) (node (lf 14832853197) (lf 6272631652368769122316) (lf 14832853197) (lf 14832853197)) (lf 3277079))) (node (node (node (lf 1335431) (lf 85770967482396) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 9150395803058917769260) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 8855491115348650704982) (lf 120410416439491) (lf 120410416439491)) (node (lf 128108608643239) (lf 8781559990880253329434) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552868493) (lf 15033491552) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104984289445) (lf 7822338320538517733428) (lf 128104984289445) (lf 128104984289445)) (node (lf 12396716465226540220432) (lf 1103492969715548186) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906480301) (lf 8560289140584953397286) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 1117024657037197323) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833321) (lf 8634031095177303195712) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571270) (lf 8560172030501967134728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577781975)) (node (node (lf 88521223397517) (lf 9150638988642703196188) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592289) (lf 131956831289446) (lf 4362592289) (lf 4362592289)) (node (lf 6376087639) (lf 7674611223571009454092) (lf 6376087639) (lf 6376087639)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 864785690750451723) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063587) (lf 7896125292435443646508) (lf 99517145063587) (lf 99517145063587)) (node (lf 42336164282380) (lf 1080987063388242016) (lf 42336164282380) (lf 42336164282380)) (node (lf 8781695141208057757862) (lf 8781650066171335786528) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647179) (lf 16643981323) (lf 647179) (lf 647179)) (node (lf 11611234467) (lf 8265105214304626065460) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 1103500669920936016) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268774) (lf 7969930296323065118788) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14295474325) (lf 98966515908636) (lf 14295474325) (lf 14295474325)) (node (lf 3557187603) (lf 9150593972437638709312) (lf 3557187603) (lf 3557187603)) (node (lf 15101272279) (lf 5903624713299868942348) (lf 15101272279) (lf 15101272279)) (lf 901214)) (node (node (lf 2080595991) (lf 9150395800859894513704) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 9150566957436944203852) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 8781559983183671934988) (lf 1843297) (lf 1843297)) (lf 3309873))) (node (node (node (lf 1122439) (lf 98962757812231) (lf 1122439) (lf 1122439)) (node (lf 92370185240710) (lf 981879283478380588) (lf 92370185240710) (lf 92370185240710)) (node (lf 8707854109071898132676) (lf 1103478674856214536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196226605860028456) (lf 8781532974780047196196) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1187857) (lf 1053958868151468043) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 9150593965840568942644) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734814781461) (lf 7305586267904576503816) (lf 46734814781461) (lf 46734814781461)) (lf 132507192074449)) (node (node (lf 14563942551) (lf 116558702215196) (lf 14563942551) (lf 14563942551)) (node (lf 516135) (lf 131955086458956) (lf 516135) (lf 516135)) (node (lf 122610379350219) (lf 6051225687487578062860) (lf 122610379350219) (lf 122610379350219)) (lf 3260681)) (node (node (lf 8191210140627843104918) (lf 128654135607336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112163408068740) (lf 8265123246295321624660) (lf 112163408068740) (lf 112163408068740)) (node (lf 1013431976714764496) (lf 8191291198819703324692) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3342703) (lf 286731) (lf 286731)) (node (lf 15101075617) (lf 8634112146776456478760) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 981902373222563926) (lf 58829979623499) (lf 58829979623499)) (node (lf 57181383442468) (lf 6272613645666841002010) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1663115) (lf 1053947873035026443) (lf 1663115) (lf 1663115)) (node (lf 57727112224777) (lf 8855301945472603127860) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730831) (lf 1103469879568367636) (lf 16040730831) (lf 16040730831)) (node (lf 131407411765419) (lf 8560172046994641551398) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7674638256168252833928) (lf 1117015861950873696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 7896125303430559924288) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 7453250292487068925960) (lf 122610110881991) (lf 122610110881991)) (lf 2023651)) (node (node (lf 14698143899) (lf 9150566931048665137180) (lf 14698143899) (lf 14698143899)) (node (lf 12752142490) (lf 131956025983066) (lf 12752142490) (lf 12752142490)) (node (lf 15101304989) (lf 8191093036038052151308) (lf 15101304989) (lf 15101304989)) (lf 3244315))) (node (node (node (lf 1597579) (lf 774711497837576203) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 8633941012189639344172) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 8855446081551400173658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805324288199) (lf 8560036935707285307424) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552966797) (lf 819211) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044931881915957412) (lf 918833286741590068) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 132505178595533) (lf 1103492970118201376) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211051) (lf 7674755355251759988778) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 8265105220901695832128) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798002144061472918) (lf 8191264170624869285896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8121024600)) (node (node (lf 121506572230797) (lf 9150359772062875484200) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691323553) (lf 136355548954736) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 8781415867995595816972) (lf 123710025195727) (lf 123710025195727)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 1008900880973791243) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063557) (lf 8855355984270085161004) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323595) (lf 9150621011627589025888) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 7231871364596804927524) (lf 1908841) (lf 1908841))) (node (node (lf 647215) (lf 112156897542155) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 8855401024664405458996) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1103512766159634536) (lf 6107619411) (lf 6107619411)) (node (lf 131407344877774) (lf 8781695121958818873412) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108525670533) (lf 810733701544968220) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466531) (lf 1116998268758032448) (lf 1466531) (lf 1466531)) (node (lf 16711885013) (lf 6493920523659648335884) (lf 16711885013) (lf 16711885013)) (lf 3162371)) (node (node (lf 6375596055) (lf 8043645199630836695080) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1035940071327170636) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 8191075026037589147668) (lf 53332287299617) (lf 53332287299617)) (lf 3227961))) (node (node (node (lf 1122313) (lf 1053941275965161483) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 8486511174787770613804) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 1103496267042521096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 8560054953404329705510) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731785) (lf 1008923973335646294) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 1116991671688265780) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734747664404) (lf 6125039683181291503624) (lf 46734747664404) (lf 46734747664404)) (lf 132507057856689)) (node (node (lf 14563844233) (lf 126454307012636) (lf 14563844233) (lf 14563844233)) (node (lf 532533) (lf 14227898452) (lf 532533) (lf 532533)) (node (lf 121510733373595) (lf 7231817308207136849932) (lf 121510733373595) (lf 121510733373595)) (lf 3195149)) (node (node (lf 10625612834976808796176) (lf 8633995053186144632872) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 9150566961834990714964) (lf 1630279) (lf 1630279)) (node (lf 1013430876934635680) (lf 6125057705276382412822) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3342667)))) (node (node (node (node (lf 548899) (lf 85770966892555) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 7822230229749414133804) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 9150566962934502342742) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 57731273482311) (lf 7453232287984164061210) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 42334217805837) (lf 13690830855) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766601) (lf 117659824472116) (lf 7046766601) (lf 7046766601)) (node (lf 14966972615) (lf 1103489670777962516) (lf 14966972615) (lf 14966972615)) (node (lf 1071986469458493610) (lf 8560181054193896308774) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812127763) (lf 131948912345099) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 8486421113790339317824) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 7305703361494888349704) (lf 119311441649815) (lf 119311441649815)) (lf 1859763)) (node (node (lf 18143888236557) (lf 9150593952646429409308) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 128657893703776) (lf 1564735) (lf 1564735)) (node (lf 8265136760400524181660) (lf 7231871351402665394188) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 11275395112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 117659287601196) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 1080983764853358682) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143526567) (lf 8191210140623480274976) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980976582794) (lf 15436177510) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044931881915941000) (lf 8043735278220454035508) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 132505178579089) (lf 1103509462792863776) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210991) (lf 8191327243009885143088) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801122309) (lf 6641602571436743295004) (lf 46732801122309) (lf 46732801122309)) (node (lf 864788446778294416) (lf 9150548936441364922432) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 66526426882133) (lf 8781587002582412951560) (lf 66526426882133) (lf 66526426882133)) (lf 136905708437720)) (node (node (lf 990879889489084556) (lf 7822230227550390878248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624206496) (lf 9150539935839179931724) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245099727) (lf 7969786150348663422988) (lf 122610245099727) (lf 122610245099727)) (lf 3244331))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 11074183301) (lf 11074183301)) (node (lf 810740302977712260) (lf 8486457131592242069548) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 112713566560397) (lf 1117021358502264932) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 7231889378995314442276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302673) (lf 963886877550231636) (lf 1302673) (lf 1302673)) (node (lf 26391299309604) (lf 8486484157588052852788) (lf 26391299309604) (lf 26391299309604)) (node (lf 14295916691) (lf 6272523563778688778248) (lf 14295916691) (lf 14295916691)) (node (lf 62129856716849) (lf 8781560015069509140550) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836371475) (lf 105563585773596) (lf 47830836371475) (lf 47830836371475)) (node (lf 3557187605) (lf 9150666030031676768320) (lf 3557187605) (lf 3557187605)) (node (lf 52232909905995) (lf 7453151215494289850380) (lf 52232909905995) (lf 52232909905995)) (lf 3252619)) (node (node (lf 12819112095) (lf 9150449844055423057960) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 53332220182560) (lf 8191093040436098662420) (lf 53332220182560) (lf 53332220182560)) (lf 3350935))) (node (node (node (lf 1188972292462395396) (lf 12885426183) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727112241189) (lf 1053936877919043628) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 1103466580496564236) (lf 5436465223) (lf 5436465223)) (node (lf 1117024664621465768) (lf 7674638259462424887334) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5436088337) (lf 1008926169741606923) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 9150666023434607001652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 8560027915313891016712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1085498367919587504)) (node (node (lf 118757994446996) (lf 918820092602056732) (lf 118757994446996) (lf 118757994446996)) (node (lf 991297) (lf 136353669906516) (lf 991297) (lf 991297)) (node (lf 120410684874907) (lf 7969687071156861091852) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 123705863954589) (lf 9150539916047970631720) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854511622) (lf 8855446078252865290324) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6778806339) (lf 7231871356900223533078) (lf 6778806339) (lf 6778806339)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 9060515851) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 810742497637990444) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 1035945568885309526) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029808136231) (lf 7453250302382673575962) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 86321394720901) (lf 14362402902) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318121824393) (lf 126455917625396) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 1103503964429336596) (lf 1712209) (lf 1712209)) (node (lf 15906726093) (lf 8191291208715307974694) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 1080992562489983082) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491159056) (lf 8043735284817523802176) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653068487) (lf 8560081958509419560968) (lf 135804653068487) (lf 135804653068487)) (lf 2007253)) (node (node (lf 17594132414476) (lf 1116978477548732444) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953575583) (lf 15704342628) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 8560036924712169029644) (lf 6510338135) (lf 6510338135)) (lf 3326241))) (node (node (node (lf 2483101701) (lf 92365687947275) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 126455380754476) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 9150639022727563657306) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 8191291205416773091360) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 16107233392) (lf 385041) (lf 385041)) (node (lf 10994466657705893576714) (lf 8634031088580233429044) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1080978823360118928) (lf 1103509463866605616) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192090855) (lf 8191246185913173721150) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295408787) (lf 7822194192156302082076) (lf 14295408787) (lf 14295408787)) (node (lf 1080969475564830864) (lf 8855419045659984740416) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709622509781) (lf 8560289124092278980616) (lf 123709622509781) (lf 123709622509781)) (lf 2007261)) (node (node (lf 2214846491) (lf 810740298614734888) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8634040108973627719756) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973726) (lf 7674755338759085572108) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3178801))) (node (node (node (lf 73735) (lf 12080734260) (lf 73735) (lf 73735)) (node (lf 6912548903) (lf 8265105209906579554348) (lf 6912548903) (lf 6912548903)) (node (lf 130306155323589) (lf 9150666053121420951658) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738601) (lf 7674701308757696561188) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302663) (lf 116557293060180) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 1008905279289163828) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 7674476113383164837896) (lf 14698569923) (lf 14698569923)) (node (lf 62129789599792) (lf 8781695125257353756746) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 10805764245) (lf 864776897073512476) (lf 10805764245) (lf 10805764245)) (node (lf 134152566751396) (lf 123158993305676) (lf 134152566751396) (lf 134152566751396)) (node (lf 51683154083866) (lf 8559955859918876213260) (lf 51683154083866) (lf 51683154083866)) (lf 3350935)) (node (node (lf 14966579355) (lf 119858042454056) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 963886875201421396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025113761) (lf 7231979442191768993812) (lf 123710025113761) (lf 123710025113761)) (lf 3227975))) (node (node (node (lf 1138699) (lf 954868679756480523) (lf 1138699) (lf 1138699)) (node (lf 2751782921) (lf 105565196386356) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 1103478675124649996) (lf 6375989323) (lf 6375989323)) (node (lf 61030076604459) (lf 8781442903887011250214) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 1053962166686400523) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 7305658325498614562824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 811091)) (node (node (lf 1269787) (lf 8486457122796149047324) (lf 1269787) (lf 1269787)) (node (lf 8120606761) (lf 126458199326806) (lf 8120606761) (lf 8120606761)) (node (lf 990912328639266970) (lf 6272613637970259607564) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326223)) (node (node (lf 10805813393) (lf 8486484150990983086120) (lf 10805813393) (lf 10805813393)) (node (lf 127008023044291) (lf 1080980466318475348) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007363) (lf 7969786155846221561878) (lf 15504007363) (lf 15504007363)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 1035920280117870632) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035945575865442438) (lf 9150639019429028773972) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731139264581) (lf 8560262110191096102934) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1155211) (lf 105559827677195) (lf 1155211) (lf 1155211)) (node (lf 57727649128485) (lf 864790091213045812) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448523) (lf 1103509461450686476) (lf 14027448523) (lf 14027448523)) (node (lf 130307900137643) (lf 7305793449980110340134) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11879587985) (lf 1053965467167572064) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 131954281152576) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 8560036922513145774088) (lf 52232641372183) (lf 52232641372183)) (lf 2007267)) (node (node (lf 10537361555) (lf 8634040082585348653084) (lf 10537361555) (lf 10537361555)) (node (lf 12819194011) (lf 14630551642) (lf 12819194011) (lf 12819194011)) (node (lf 14832853149) (lf 7010501415318493364236) (lf 14832853149) (lf 14832853149)) (lf 3326231))) (node (node (node (lf 1597575) (lf 1053928083772227612) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 129206509461699) (lf 9150639020528540401750) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726957799) (lf 8191291202118238208026) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293049477) (lf 15033171979) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447385737) (lf 7896125296833490157620) (lf 128104447385737) (lf 128104447385737)) (node (lf 101553901350691461298487312) (lf 1103472079396962336) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1080994218401956012) (lf 8781650069469870669862) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12013756563) (lf 6346436651858344083484) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 8855392024062220468288) (lf 106114751766673) (lf 106114751766673)) (node (lf 8191327264458147414166) (lf 8191246156226359771144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136356019618006)) (node (node (lf 121506840682651) (lf 94569274638376) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356162593) (lf 136354877866086) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376087583) (lf 7969759128750899150860) (lf 6376087583) (lf 6376087583)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 918828888695078956) (lf 99517413499043) (lf 99517413499043)) (node (lf 43985633050636) (lf 1117015860944076896) (lf 43985633050636) (lf 43985633050636)) (node (lf 9076843046387410583718) (lf 8781695102167609573408) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385031) (lf 16644137080) (lf 385031) (lf 385031)) (node (lf 15772000427) (lf 963869283015376948) (lf 15772000427) (lf 15772000427)) (node (lf 6107603027) (lf 1103509466014089296) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317913796814) (lf 8191291225207982391364) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12147925125) (lf 7527082315773431414812) (lf 12147925125) (lf 12147925125)) (node (lf 1482931) (lf 1035933474257403968) (lf 1482931) (lf 1482931)) (node (lf 16711885015) (lf 6051198665889813790732) (lf 16711885015) (lf 16711885015)) (lf 901182)) (node (node (lf 4228112411) (lf 105564391079976) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 8486511192379956658252) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 8191291194421656813580) (lf 53332690018385) (lf 53332690018385)) (lf 3326257))) (node (node (node (lf 1237127) (lf 98965107015732) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 8634058105779951190060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8117504253868195217548) (lf 1103486371437723656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803303) (lf 8191291207615796346916) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125901) (lf 1035926877187637300) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 8191029983444245594120) (lf 48933972254741) (lf 48933972254741)) (lf 132507192074417)) (node (node (lf 14563860617) (lf 117658213859356) (lf 14563860617) (lf 14563860617)) (node (lf 516119) (lf 136353133035596) (lf 516119) (lf 516119)) (node (lf 122610379350171) (lf 6125012663782550487052) (lf 122610379350171) (lf 122610379350171)) (lf 3293449)) (node (node (lf 1318945) (lf 131952670539816) (lf 1318945) (lf 1318945)) (node (lf 116561454579844) (lf 981901273710936148) (lf 116561454579844) (lf 116561454579844)) (node (lf 1013431976714764448) (lf 8560262109091584475156) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 123708011454609) (lf 9150638995239772962856) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979639883) (lf 8486484176279750525014) (lf 58829979639883) (lf 58829979639883)) (node (lf 55531914428452) (lf 6272631660065350516762) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1155085) (lf 1080969471201902603) (lf 1155085) (lf 1155085)) (node (lf 3288670217) (lf 9150449850652492824628) (lf 3288670217) (lf 3288670217)) (node (lf 13893198023) (lf 1103473178103300116) (lf 13893198023) (lf 13893198023)) (node (lf 129207851638955) (lf 7453376409769309945894) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 1117015860944044043) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 8043699256020504772672) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 7674611221371986198536) (lf 135804653084887) (lf 135804653084887)) (lf 2023635)) (node (node (lf 14698111123) (lf 1008892085149630492) (lf 14698111123) (lf 14698111123)) (node (lf 12752076954) (lf 136354072559706) (lf 12752076954) (lf 12752076954)) (node (lf 14832804045) (lf 8781388846397831544844) (lf 14832804045) (lf 14832804045)) (lf 3277083))) (node (node (node (lf 1335443) (lf 810740300963545128) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 8855301941074556616748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634004080183119200394) (lf 9150593986731289870426) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805324288167) (lf 7453250305681208459296) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6346382602072256233604) (lf 1138788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8560081976655523119240) (lf 8633995059783214399540) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132506252353743) (lf 1103496268653133856) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856929839) (lf 8191264189316566958122) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46731190509587) (lf 7822176177757792567324) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607913) (lf 963875880085143616) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798001593970114710) (lf 8560199052099731406856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775456473)) (node (node (lf 88521223348365) (lf 7084360464600666636328) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 954875277900152908) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195679) (lf 7010555458514021908492) (lf 123710025195679) (lf 123710025195679)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 94564711235595) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 9150503889449974857772) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082829) (lf 9150639026026098540640) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243941) (lf 7453232293481722200100) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370723245044590002182) (lf 1053954470104891403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 9150548929844295155764) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 5460866824533992112136) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 7674755370644922777670) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 8486313007608072929308) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466515) (lf 9150620994035402981440) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 7010429357724455305228) (lf 16711950553) (lf 16711950553)) (lf 3187075)) (node (node (lf 6375858207) (lf 8265006128515753967656) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1053954470105088076) (lf 14161633475) (lf 14161633475)) (node (lf 53332622901328) (lf 7231862348601457147924) (lf 53332622901328) (lf 53332622901328)) (lf 3277113))) (node (node (node (lf 9740061023700435124228) (lf 1116991672695062580) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 8634085127377715462188) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898083468) (lf 1103509461182251016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355549880550) (lf 7231916401692590342182) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3288473609) (lf 1008923970718318603) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 9150620987438333214772) (lf 130303739076749) (lf 130303739076749)) (node (lf 48384216432660) (lf 6125057697579801018376) (lf 48384216432660) (lf 48384216432660)) (lf 132507057660081)) (node (node (lf 14563942537) (lf 128653330300956) (lf 14563942537) (lf 14563942537)) (node (lf 434217) (lf 126458065109076) (lf 434217) (lf 434217)) (node (lf 122610245066955) (lf 7305604284502109274124) (lf 122610245066955) (lf 122610245066955)) (lf 3244301)) (node (node (lf 10625756950164884652048) (lf 8043735271623384268840) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027664488512300269574) (lf 1008922871475208276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859683) (lf 7010501420816051503126) (lf 1859683) (lf 1859683)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965106622475) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 7896017206044386557996) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233316286277107722) (lf 8634085150467459645526) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 61029942616135) (lf 8191102050933888303130) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 13690830859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 1103490770289606676) (lf 16040714439) (lf 16040714439)) (node (lf 1062978719843958954) (lf 8191264187117543702566) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3025491222364862709779) (lf 136348502524004) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 91880723694654925561987088) (lf 8633995066380284166208) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976631495) (lf 7453277314084833198088) (lf 122609976631495) (lf 122609976631495)) (lf 1728691)) (node (node (lf 15944730714125) (lf 1035913683048103964) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 131956428636256) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 7453232280287582666764) (lf 1826911) (lf 1826911)) (lf 3244321))) (node (node (node (lf 1089541) (lf 11275427880) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 119858310889516) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 1117012562409193562) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 7674728328156437577760) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980775231620) (lf 15704580202) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 8265096207105371308084) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 1103489671851704356) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449960551) (lf 8560262124484747264048) (lf 7449960551) (lf 7449960551))) (node (node (lf 10182981046450943836164) (lf 7084324429206577840156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080969475564863656) (lf 8265123235300205346880) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526963769431) (lf 8191327221019652587528) (lf 66526963769431) (lf 66526963769431)) (lf 1121531563521933528)) (node (node (lf 990878240020267148) (lf 7896017203845363302440) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953452704) (lf 8043744298613848326220) (lf 12953452704) (lf 12953452704)) (node (lf 122610245099679) (lf 7453340366678639755276) (lf 122610245099679) (lf 122610245099679)) (lf 3260715))) (node (node (node (lf 13221666949) (lf 864790088797028363) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 8634031084182186917932) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121509793849485) (lf 1117024657037197412) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500754985) (lf 7453250307880231714852) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695889) (lf 963886874261880843) (lf 1695889) (lf 1695889)) (node (lf 26391299309580) (lf 8634058110177997701172) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698602707) (lf 6493884492663606050824) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 8191327255104513048646) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777031044682629126) (lf 7527136358968959959068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557072917) (lf 116561923440716) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 7674512144379207122956) (lf 52232909840411) (lf 52232909840411)) (lf 3260675)) (node (node (lf 14966595743) (lf 112161460944936) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128323) (lf 9150639015030982262860) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025212113) (lf 7453232284685629177876) (lf 123710025212113) (lf 123710025212113)) (lf 3227973))) (node (node (node (lf 1188972292932182022) (lf 12886007872) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 3288670247) (lf 1116987273641754668) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 1103469879031496716) (lf 6376005711) (lf 6376005711)) (node (lf 136355549880488) (lf 7969786164642314584102) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 5436219409) (lf 119855827943514) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 112163071557696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 6272640657369000624136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1085498367919390896)) (node (node (lf 118757323341960) (lf 8633995046589074866204) (lf 118757323341960) (lf 118757323341960)) (node (lf 991273) (lf 119861129461846) (lf 991273) (lf 991273)) (node (lf 999920078253867210) (lf 8191048000041778364428) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244303)) (node (node (lf 12953329823) (lf 8043744278822639026216) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 9150593983432754987092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778806307) (lf 7969741119849947774998) (lf 6778806307) (lf 6778806307)) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 128651921014795) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 8486313016404165951532) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 1053959967663226966) (lf 120410282221763) (lf 120410282221763)) (node (lf 495453140528414758) (lf 7674611231267590848538) (lf 495453140528414758) (lf 495453140528414758))) (node (node (lf 112709673787525) (lf 14362435670) (lf 112709673787525) (lf 112709673787525)) (node (lf 128104984289447) (lf 128654940913716) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192781) (lf 1103512760522489876) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726061) (lf 8560226090190170095654) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 1080992560946429963) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645356941328) (lf 8265096213702441074752) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609976533143) (lf 8781442887394336833544) (lf 122609976533143) (lf 122609976533143)) (lf 2007221)) (node (node (lf 15944663597068) (lf 8634112140179386712092) (lf 15944663597068) (lf 15944663597068)) (node (lf 12886466718) (lf 16107044964) (lf 12886466718) (lf 12886466718)) (node (lf 53332690001951) (lf 7231889365801174908940) (lf 53332690001951) (lf 53332690001951)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 1080956277062172679) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 128654404042796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 9150666044325327929434) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 8560226086891635212320) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 16107044875) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8855392017465150701620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670224) (lf 1103492972131467326) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192090831) (lf 8781650082664010203198) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108525670547) (lf 774704904525938716) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 9150566950839874437184) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 8781695088973470040072) (lf 136903762043093) (lf 136903762043093)) (lf 1941725)) (node (node (lf 2214846487) (lf 8486313014205142695976) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 9150548943038434689100) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708908190) (lf 7969903243938975268876) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211569))) (node (node (node (lf 188423) (lf 954862086109429812) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 8634040091381441675308) (lf 6912598055) (lf 6912598055)) (node (lf 121510062301325) (lf 1103458883646619656) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642281) (lf 7305793448880598712356) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695879) (lf 116554944118795) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 8486511179185817124916) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 8559919828922833928200) (lf 14698569875) (lf 14698569875)) (node (lf 62129386946608) (lf 8560262142076933308496) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10134659209) (lf 8633941003393546321948) (lf 10134659209) (lf 10134659209)) (node (lf 134152566751380) (lf 13691027532) (lf 134152566751380) (lf 134152566751380)) (node (lf 51683154018330) (lf 8781316788803793485836) (lf 51683154018330) (lf 51683154018330)) (lf 3178761)) (node (node (lf 12819095703) (lf 123156577386536) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 8634040113371674230868) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961617) (lf 8191237155624174780436) (lf 123709890961617) (lf 123709890961617)) (lf 3260743))) (node (node (node (lf 106507) (lf 954868683447631936) (lf 106507) (lf 106507)) (node (lf 7046766631) (lf 7527136372163099492404) (lf 7046766631) (lf 7046766631)) (node (lf 7449731147) (lf 1103486371706159116) (lf 7449731147) (lf 7449731147)) (node (lf 60480320979018) (lf 7453340380972290916390) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14026940557) (lf 1080983764853276683) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 7453232278088559411208) (lf 1761367) (lf 1761367)) (lf 811059)) (node (node (lf 10404098780955983101962) (lf 8634031075386093895708) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8120705065) (lf 128657222615126) (lf 8120705065) (lf 8120705065)) (node (lf 999919527894007962) (lf 7453205258689818394636) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195157)) (node (node (lf 12953329821) (lf 9150566937645734903848) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 1117009263874310228) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007331) (lf 7969849206241004863510) (lf 15504007331) (lf 15504007331)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p35568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac201415b80ce056a058c087016102be04380ae816b021c05a44fd8e3a13f227cc71d09f113d638e84f489f71c7427d435f8e3e0d7a1b1c71f06c51cce38d87328e6f1c6c39b4ebd81123af20c8c089032110160358404880f01ac203440180d61002398c7210e613cc638f8f309e4f0f24793503b820a3c32775c0691dd51ec63d882be9f9b3f340374fb78b9a3eda81cc601006940de34e87408f1f0bfc07983a7062d05fe04181c70f1e05fa81ac03304ad102603584088f1f1e3c16150338b7e17043dbc4d70af91e3e3db878ea06309dc13e8d16a05f167452d47ed8faa1fb23c4c8110f1140b617b833a80f7019403d4f0f80963c3a815c1d301c540a610e8252a04f123436445598ab21c0a812c5c503e11de6334807a819f1de4067502382163eb2810c4cd1de5407e085901d8916038a3d6c7ad0135406e154807aa0330aa480bc6f10ce11dce02e8773019d3e2636a84a48ee701743b988110ebe3e2403750158fb21d7a3aec05d010a1d747cf4ffd8f161f6a3bac0cf0fce1dd23eec3bf1fd51dde0678777101e1f743b988110ebe3ff203bc05d0ebe01da809c5cb03e14046085900ca01f1f6c3f3c8130fcd403604580e288630234218407380ba033c3b988110ebe01cc0028258a0170cac071407180ba01c27cac0cf1f2a055a804c0cf0ee61ddc408880f0ebe1f74038c071000e0fba21ac08d0869401e78584a8a00b01a40714fb780ee3edc0f850038b8a128a7f7c05d1fdd40062e284a89fff122c2e14ffd9fde0fc27fdc67b0e053fe601c809a9fcf03bc23d8fe69f3f11cc02e8f9e9fef01741f84ff5807e3e3a7f9c0cf0ee620443f784a49fe303ec0714fef800e01c23bec77d019d3fb602e81569fd719f420c4fe98b963c227f3c2930eab01743aa4fe5859e0c5a7f1c773019d3f8602e80769fbf1ef41d4831c84b309641304fdd8de20cf27edc05d04e600f40374f7b9ef601da7ecc05d00e13f5e1d3831c9fab172c2544fd38de20ce27c1c017019e3e0c3a847b98ffa1ee23ebc80f0fad1f8e3ea87e29fa31b9c19e47ad8f5a033a7e7c775019d3c2606784a91e121dca7e6cfb703d93f2e06a83349f931d8c3b74fb1899a16642ae42bd81060af23dbc8090f6d1dc63dc87fd0ee10ba604380fd05d23ec27e3c1ff03653f1610685ec8eb71d6c3fb4fc383ce0eca3acc7b9002e1ff43ac4f378a5e0594292477b8ef6033a3d8c7b11e6e0c5a7e0c59d0e913efe0ff81b8835f03ec0d74fbd891a038a7ddc4990b7d1e9607c87a49ef3035406c8f789f7320443d847a9901e1ea27dbc7970ec7203c3b14fb58f7a0c727cdc3c308dd1ece3d98f9b06351db6409876c9f673df418d4fb180a202ba7d0c08300c2086c7d082bf0f4e3ebe40987b29f5b12240714f9380c23e823d6c77310221daa3d2c087008e02ba3aec7e30eb7033c3ae877c8e9f1e943d6874f0eb61d7c3f08f929f571ddc0674755819e1dcc3bb874f0eaa1d7c3ee8f939f2601ca7d4c3bb1f4f033c1f887771f4b203c3ee4fa38f5a1ff43f04fa1843609827cfc3bf07e13e761df850707ed3c360258f0c9f37204c3df4f99811a3e5e24380e28f07203c3c14f958f06203c3bb47c58eb61f127c9c00707e106be04381af1ef11e0640887809f23017c01e80ed1f1f01bc7bdc0cf1ef61d7a7c6c8090f1d3e2e0ff83b69f1309b41324f8787520c5a7c2c8110f491e2e409878a8fb320443ec4f8390261dd23d5c1ed0f2b033c7bd87928f0b1e1440487aa8eff1e54409877e9e4b02347924f819e86038a7bfc75b0f5909663d680cf0eb61dea128c251003e09627bec0cf0f7a3dee40887729ef3013c0574f7780d208741324f75809a3bfa7b9c20d076d3dc624686cc8e6b1c7429f87349edf089c11487189e87164c7a14f6d8a9a3d4a7b5c71d0e813da610480e29ecf04241084f658cda0cd2398c71b0e613d8e02882529ec3050c7afc71b068e0d7a7aec14503653d6e38e84cf0a8216440a284f69eb312743794f578e3a0d1c0a4835e9eab1c8c2a38f538e361cd27a8c4b50ded3d3e38d86670e421cca398c6670e613d3608383349e970e341c7834d05953d261da8f478666038a302c02f006218127a2c593014608140da4f438406028c0da4f418e0e3bd2260c69d0b0a108c23244b98972035c26042218442087c1c84f3f87223cf6045821f05953cee28f8517025514b61e4852c9e73023424783c908690d7638f835c9e6f20443de4f3590121e12799c4030c4618b438c4f31868e0d72797c08b07213cb60eb85be9e57036c06f80349e53088411187189e4f01ac24784009e4b124421a4f238e4616e2790c6f31e3f12640714f1d8b1611aa78dc70d0e2614a278cc7210e6d3c5e2cd85d29e2b162c2374f138d4a1d0239cc71b0e713c4624584be9e1f019408182a300f53c3603282a700f53c2e3ec8f0990221fba783c13b048e00d2296c08d091e10b2293c52d0e1e149a782c5e10e81175e2eb87409e0712242dec06b0782100a2dcc5bd01c216e2780c489097d3bfe032810500f53bf60eb85dd1df7122c2df4ef98912100277bc6a50e123bd62c987409de710342ad4ef18e121a94777c58b0e813bb620685609d7f18f47754ebd8252064226ac4d309aa00d2741cebf1d7a18747414eeb844a09aa774c599099a156a773cafb0a6e2bfa772c31505a9) (ReplayFast.packedGroup 6 0x125c20351798d361a428bbc6f1091212f268ed1771a3a09f473d5177852209dc1478d06a2eb19645d251738caa19445cf51718d622eb28b3c06722cd45be26b90faa2db17cc307516ba01a038c0448390a2d310ec21c8d50a16f42dc1f7516780d6149a8b2c10901f6355a862c475218a0fd28b1c67d0f651eee3ea87ba826f18f41354043808604da8b0c69d0d25044608881151a853e5602f8f94a2bf085c16982bca2bb035c364515b864e1a948acc0a505e9455e17d8217059e0afa8aac4830c2e0fc28a9c0d704ce454600f807aa29f1b5418e514d83b204840ad514b8a1a452624a8406a24b123c8924447812a111a8a3c681072a0adc1c542ed85da03f405949c39386451c4e2865b15d9451e32f86591379270e57a89c30cba2baa8a1d143076d45162a787389f870e547e15123841a16248915143a0f217b26fbc3671bed450635886daa27f131429984eaa27b17c4306513b8a9e16342f3513982860d7a89ac711226944de32e872ca26b05241af51338e220d7a898c58909e944be26b8578a25b1ab43a3512b89a213d2894c5ef0d21449e34d8740a24b0f2420151238bda179c1db907907650fae02b83e487c70f8c01083eaa243113c25c511f81fe02ca88ec7231ea5446e2c184d109ed44661a383908ac716942b1511789a213ea88ac34706bd444e0c481b6a2230cbc37a510f899e13e2886c4cf09ed442e38f8740a2130b1c1c851078a621792882c6ad0d05440e3858740a203081c1d950ff8b0a108c2bb50fd8b0e43ee0c48578a1f3166c2af50f7865e0eda87ac14d09f543ce2688576a1e31c243a04205840a07d407150ef828a13da876c133033d43ae19483b6a1d30b1c34950e7858e0e2a872c2c721c70d1c1c550e186521bda86fc08500fe436286ec0850106435286dc3210761436624f8442a1af07ac0ce50d58be61a12869c69f0e8143462638560a19f01843f08fa51efe3eac00682609fe3021c7f850cd8b0a15f278ac431086a0f0c78a508182124202865c76d0fb536ce07880e701de36ca864c3bf218f0fc4862d01500dd36be180830d1b5d430e0eb81092039430638f8254a17f00fc077829300dd42f62fd8690a17716340dc50b9807e0fc485bd0151fb136ee6e2861d1b7542d62da84d70aed42ce352846c8ae315c475e50b18da2185c35d4fd3854a3f4a857c33506761b9c15850998206013484c4fcd874e07047e650ad89ae16042d58576a157056c288817aa15303ac020843f0135429e39586628f670b3c10b87b2a14b1d7c03750398dda0ac2768c60320713b3e768847709023b3a768cedb08ea3b42319c6330c721c62851c58f1ed542862c88740a13f0f341e58718a13b1d7c03a509b8912100a84cc2a900f5425e24b84029c4b042c7ee4e239c4a1874711509580ce077c071509384fa3f82848c7690fee12a2847c69d0d2d423600d807aa1171b9c19c502b80ce40aa844c6ef0e81421e1758740a10b039c01c8fd8a107041c25d84bd0dde3c12840c5dd042141fe2c78740a0fb1a8c17b507b873a038a83cc1e3203d41de0f18f1ea0eb1b2c36490738bf61a5a838c5cd094541be1dd83eea0db1afc071506b8d421d02834c7d50f5d046608c815aa0cf00ec037506583be019c7de50638c26100a830c04b00f5417e1e283e6a0bb098400a83f0a0b7126436550598782100282bc69b0d2d41563678670a0a7147c20050518b9a07ba827c489097541363758740a09703947f0504980660f92823c71b0e8104de2738136a08b10dc25247718d2e180c12b40978ee2025a821c21b1f720b0a820cf2904ad40fe1dd83f0a07b125c07147b385f61ecc15f503581f201ea811c7631fc1406e1e083e68f631a7c17a43c781060b3c10b87b0878b0f1c1e2871885df0bbc3a04ff98ec601ba3d0c23f0f421ed27fbc10909753fb67bf87671fc105fe089817e9f473e8c1f8477380d21dca7dbc05d1f6d1ec617d87b09fd7008481a47ad80fe1eb212cc06104b13cce0358f329fcf02147f3475d88f61d723a7c0630e9d3e460df8f909e0f051c783417f860a05fa7f1c0f109453f5623b8fd49faf0bfc7eb4fa1810a3faa3eec0850fb93e7623e8f9c9e5f0224797477980ca1de2409c06b203520460359022901f06fc7f6480d88ea3fda405c07f1ff120261818fa080df0174037407580ba01d204dc07f01350afe04182be830702040c143f380c60fca1f8c06307e1025e03f80968827021420943ef80c60fba1fbc06307ed0fd603183f484c30184130415780be055a208c085082110560428414882f021420b409980fe0262161c0830585106604284188583020c1604181810206023a9c80f0ea5200640788008f9b203c3e647a1901e1e82402c8111fc51d36408874c9007204440247e590221f923eac7d510191ffe3ea87fe8fef1f543fb47fd8ffa202a3fdc7fd10051f463fe87d08f471ff43d147f990121fea3e7c8090ff11e7e40487ce8f3320243cc475190261d423abc8130f3d005e3ab80168ea71d4c00b47518ea2005a3a6c74d002d3f36076805d1f991cd639187349e331c6c78c4ef980d63be2780c1051e0110b6046842c816f021c05b40b3810e02ca1b0c71f06c13afe0348ebe84cb01a4132442f811a10ba219c08d086509ae034826a84cf01a4133426980d209a2165c08b059513de38e84f68807)) (q (ReplayFast.packedGroup 6 0x4bae1ec88aca5d30dec47452e78a961792972d0df1199221e11d88869097216c466884b21be229a971c7110715212e42d873f10964b8610685e690974b742a5884b115a2334042807f25bf0f64222484b80fe020c472869f10964b6446f52db840e481a953c189254d24462a4889b915a0f6444d48cda5b62334350869d122a244496ec0850106441296dd2db10921a9444b52db80fe020c96cc23b05b14b5e33591dca5ab193439951b78ca646da969c02f003a0952804d0090002003c85b52d1843a099a967c0ef24793f3601d8fcca59b0d1c1c652cb852e3dda964c11902f54b1e249868d0d8d48f685c923ca58b12640f185bea5870f648b652c18b1213da95fc6b10d5a2e8a95ec10306794aee1c882dd1e7d4ae654d8b6d026625aa95bcba10cbe278295ac3d913ad4ace60183d917a94ac63278659174d45ce5d0917317354abe49d893f07b224f2956c2a525570b74954c21f04a54a9e2688578a54b1c641e292a38bfe00d2950c5390e594a7e1de843908214a763149096a537068c75e43dd81da01ba022c0450c120f7294cc4910ae616fa498c69d0c0210843484927924e24c449a8239127d24c611a82371299249e4938931047624a294bc3350d460cf294ac58d24d14a4e077806ea523077c1cf528f843a09aa946c2c705e53c2638687070e260a7c7b7826691db0bfc07b86d71e11014e02980ae91ab23b446d853711a923b629c853511d94a2e1a08702a473187491c52898b2606e2943c4c709d1499e10a9266a50b009c00c845307c94a0e2b98190a50301ac03387090e3a1c142978550a4ff177c3a0527d857a1ee48cb4d9780fe02146cb527b80ce01ac29380df01ba446c2df5279839a49de2838156a4eb16142355273804600642a58150894f1d6c25352718d6249be1cb8746813303b404c526d8e2214ba935c21b04b13e4e1818f92a4d31a8c3a0526784de48fa932c1bf03e1337601380190e3a0f9a0cacd2b087a337204cc1950131498e3ef8fa51e6a3eac0058156a4c31c4c386852aa4bf1c7c77a46498c921c34322525d8b1e44323b5cd4504b706fc6a0409980fe00e404c876f0ed61d8c402825b00dd496e35280ad08dd496606f802724a5495e1df8410822b071408a525584761842929c6a10d3610ba863c373106942e600a8005218d349e693854d217149462f8860aa173349c85c88a5025a22642a3924fa27e227285ccd270a62019c03288a5217205c2926c585221542e60f385d09c131c8c3994d279a4e01a4033924d1c0b38141b48ea09a4f349c41a924d1ea6019c035852701be1c8439c866d0d96227470488bd0d6222c2693c06b00d2019c92685271a4e3a4c9288df89a4f019c035852704fa349c44e4ee3877642e276cc0df01ba01ac03385c1249e16fa69bc06b00ce133c2954d2780d6019c0328d3719ce140c6934e0980d6019c7718ed90a063822928c5031139493e26b852aa49b037c06e911d0b81492e16e8334a493161c3a052478ada10b2860d0c105ed491600f826480e31d943ef8070a4871a343478640a4830e8c13b831ca47f0bf412c523d8e9e0982117c7130e2e08ba91dc21524730c2c1305237894648d67fc87f2a4673cac20152318c624652917c22505c20b2c34d8338a45b035c366522b878610b23d5c1c1074a1eaa914cf6f04c9489e1d18291063948960578ef50165488e2ab8182a443017c0e6877aa43f03ec0d280aea43b13641e88718a437034c06883c300ae00d290cc2250595485e092851b02b548562c2841d2169484e38f8f12a423083c25985e8a41f15142f24ff19fe23c52344c4930d1248361e8842e840b12cc1029206a41701a4133802b01c548262f9860aa40f16342f4520583aa4032901d1f70dfa19fa900c6fd09ca183a8ffc73f036a06cc02780b2a3fb108c23651fb8d5a47e62f9867ea3ef166c2ad51f58d5617e433f51f38d4a02b417a5073811a022c83951f180721eb28f7c71706b947b61b191eb82d20eda8f4c67d1cf9392e1b38e4aa39f036c046808b0e1a1c848e74df1846e37c41b48e4ca3cf08dc30851e584ba187a8f1c3d90c2147862f88702a3bf023404485870af547763908732a3b7153c7a945438a8644728e2c58b238947661978f72a3af08341d951cb811a021c016801b0d3a472a8eac3d90c15474e1188610a3a30f6427451cf8d2e1a6434d86caa39b1aa43a351c58d4247128e5c3e708d94726043808b065246e28e0c087011247028e3c12d036d14f62c4853d221947160468087096211aa8e1c5f30c1947062c68207036946fe04680890b0646f6268857ca37700e403746218c421c628dcc6a305e946de11b913ca19311ec86451b58b2e1d228d9c4c72363166c77951af9e1e0eda8d6c59b0ab91ede04680890f6d3f2601c8fd91f92202a8d5c1ff076546a62c691a7840206d28d2c4c709d5468e1128266a3430a3430489e0a33f087414b8266a33b1adc3a3519b845608b438c51998e3208b41c8519781060bec3bd5195843a0a6c133519388f60efc1fb900f083146462ed85c08e9b018410a874ca31f11fc1df861d07ed463630e83f4822b04547ca518b810a11f4402423f84e6085411f5189828e0d8a71cce390b8e173471d4e399d92172c71c518781fa0b7c0595185820e460e0ea80e2a303114c3a0517f820e45f60eb80e2a2f7) (q (ReplayFast.packedGroup 6 0x372e6e58ec70b9238da664c5390a662b3a658ccb10b96332272cc37f138137965478de50cba26ba72bc539154537963968a8e9b97139c6f285c91b95393e1ba8aa29c5f03c491b4e2b83c242aa711c0f11f6d1cee39d90c080e303c40384e1b85fe490270cc2ff244d385607b914e9c2703c48624e0f81e63e1a6edc48321611d76078875c9baf1a7c9464dc38d5a480a6ddc1c9244536b62c291fc9b57080489d423f807a08fa6d4c4832319369e32891749b4b042c8bb4da183ae46426c8c10b1fa5158e26685629b1f03d47ea4d8981e63f5a6c3c47f1f411f7623d87dc9b0b018c7ce49158b0e24526bec583254d359e02c92ac9acb11cc94f4d6383ba4a62679c1dd2505335629e927a919b164c92d48bf8b16472a45cc64f227922b61cb8748910f078c1cf484d8b0e45ba425c1d72101204e08188129017039c40546258c4a3c2241ec047206915c60ee85708c8b01641f242ed8d461a6c35082af05da035c05a80b3109e008421942ed8d461a6c35082af086210bc4278021016d0abe1768e0e801b003434d884b117d02760288256801b212c45f809d001a01fc04180851b461a8c42d82af1e7a3622157c6a3110d003642d884b119a10dc94d800d0d4d09d6218842f09a20f0c27d400d90b6212c94d809d119a10dc03f8083001a035c17688ac801b216c42582752536027446684370e7e02e4007800d0002031403f8083055e20f432288b9090e124c2478dad1b4221346c28cf319aa01bc3af87d91f0a0fc48aa92390c2636ac8ca8d90909b01fc0418da5010235a46d483571a96068c6be85e90b96213411d890491730274041807f0e7e216c466843704ea212c94d82af107a22b62178033004222b241ec08100fe48643bc8493091e0b2c019822d086606242bc8d671af635bc38792ea8ef310c421783cf21f50abe42d88cd010a01fc157877910b6027442582752536191403f80831b52233421b8da511720084217848f1b4220f466a804b009236141ab8d4a9173027403f80831b4a216c4258275253619140408d691b52233421b873f11720384249848f1b4220f466a8cf31b0a0d5c6a5811b02da06440a88575084a0f9427a4cf384a20a9c15186f8907b02e4000883d00dd22e603f808310b610bc01988ad84ae3614443c8ad04762122322c07f010609b432282511b0920f605c800f018a01fc041875f0ed21f643fb83ef1faa141c2808d7d1ac605946d342af90b6212c94d88cd010a01fc67582af0ef3127422142af90b6212c94d88b9055e48644668437059600cc2178493091e1de404280830dda19246eb4779810a020c37c87791bad0abe157884b25360b2a157c85b109609d494d9219013a233421b808100fe00cc10f842f09260abc6c78d8d1aca0e1c3a18d86855f216c322883d20720aaa0f7c61d2479027642d884b04ea233421b888725361a9c0f780ff0e7e03ec2f480f901fa22e494d88cd086e02140418cf3013a0abc7578ead1c5e172c86e8904855f22e490c82cb0066087c1574d978dfa1582679c0b90002021404180b7003e01441658eaf1cae34347568e2f0c8a48d47ea41efa536233421b80b300a2011c05a8193017200040608081010a01fc0418e191d5e387472b8d0d034a1914717806f0eca1e640f785cb088524560c4857a910f216c42582751172233421b888701ae10c42178021122a0bb442d88cd086e213c05b4887919a10dc94d80b50166007c01084330596213e39f8845831220b62bc87170721191611c8235109d0bb606b82cb006610ba13ac8b910b6212c03f808305da09d4322823105b24b92322c083010a395c03f8da3119a245421b882d016e013c322482d810a020c0408e1d00fe368c0d4864586ae376a13ac2ed10b6212c9748915010a01fc90c86450596007c019821f055e0cc437680fd1b86365c6c4827510790abe06b8081010a01fc4168d971ae236246d8838704de211441e8101055e19a437088b3080636ea416c0d7119a10dc040808501f202dc4168e151c2633cc41e82af0cd21b8445984031c4520b60d483871059191642d884b122a486417692e91c36191479e88868c8b020403f80851ae2077490c8d970dda1b8c6e18dc505961864012822d1166403424a8644910f01fc0428d89010235c40ee8d9700fa36c4137883d1c560abc0328f1f0df2122c8064845810a01fc6db8db11afe0ed41d38887108938ae03f80850cd21b8445986b71b89386e4668e19886e383e0598ceb803e0b2a416c193010a01fc04181a519d633cc707882d107a0b62707c08501060abc3348dd7a5da22ca41ec83d047620b2679cdd719e609e472c4dd784de09cc68b4ceb9c9e39fc6eb8e731c5633fc1428fcc85db216c42588cd122a10dc05c800f00020314040808500fe020c248842f086200cc01083c90ae6095c1658d691c1e386c05982ed01f23864675828500de1d7c3ec83f125db17e434252eb8c3a192c45952e9919a245421b86a6922b1a8c86e8914a5cb212494dc6a3117d212e42592e891370e543a4484b90b62334425807f010a111444d808500fe2334221849d088a0f5486f88a70d3e1cfc04080830a9617b427e913103ae06bc268929b1ae21a1c6b4484b90b6212c97252e9a5ba22e2972c8cd010a01fc9728443114e1cfc24e85e50a962334042807f088a244497592e910f1) (ReplayFast.packedGroup 6 0x43548688b38a4e719b4823844b0df531f692d82f9086a00c40c881d103b20ed416291f1086a00c4010815104aa486c24e844b208e2dc4582899319ba31f46e5521ba4361bea92dd1f1086a00c40c881d1070e05f41da82b72407102c90191cb128a490686a8ad315ba38d62cd81eb072e38d291bc7050a5e489e86a8ad315ba3ba4563522386fe26ea90dc2a702e1472e8e58a80a407102c55e90d115ad47c62588f149943026c21a8031032207440ec8387079e0ed479c840b089e115c8c685e9194247c28fed0d5196247f45f790d712f547f68768e3699632d0487c8b38994317a415b86f70df61d04366871b0e0a18ac2978ca10aa232c441151fb968643e459d51f18dee1bec3a086cd0e361c14315852f194215446588b94a397434454151ada35a333486a8ad323222b728d6cabd15ae2b848c8c4c72359463615b86f70df617a43a0871b0e0a14bc36685510c5632846588862a2eb435456e43b5811a0ca48a78435004e00c41e783d107860ed48ba91770e7a112c37b86fb19060e0c38c86270d9945de3a0846f0e1612d483d838ca2eb0ca48a7808d014a115c0718741073a45be385838c876b0e1c0c881d10769453e256913b89261bda04dcef701350816102900c94130de450450fb8a7213ba862ca8b1cb3396457950c1a59205e277bc58503123bdc2bc50bf992e2ffa5eed0d517b942c63568744923b435448e86828137026c7ea50aba57e2ea2840c4010c9540e624e86f6a06b04cc89f4fd795e23edc5744fd58b0a3f4e87885789227244c1bd8fcda1aa441462b4fb78cb21cb27c3d0d5220a2ff2610d0d5220a3082756c05908dd327e2998b7e992f0dec5904c8f826613aa645c36d169931ee1bd895e98c30db45a9465f8cbe31847e0837b165d31867e08c229243264c4908fc106f62cc2490cfc1184d24763568aea92370dd4576409b8032026a413cead164920961bd892080b70db459840199f0e161420e841f056e0234205874100b61b2400c82c5031e161463d401980322374639882680b716143a082c5031e3e1c20e841f011a12c42f2805b01a6029465c803480b70e1c15b808d081632cc02d806500ce01a4035927311ba20940998c9d1926322c6478c9718c2326c0e783090902141c0789008904f01a4383870500d6192c4138825123a246c09986b1193d3e8610685e89f3b1ac43a34f878b0a107420f82b7011a102c0c782c510d631ee6598035096602942f4846f020e31ea784c37b189d32e625a832b194f11bc63dc05905f131be86a91051889280e1bd8c469327313c46dc37b1685218e56e90d515c1208e86a865f988e0dec5a0418b86e2313a04dc09b0b0a0adc205874103162fbc86a8bf283171c6c1628387031e026c0c5841d083e023421b82cd132611244118cb3006a03940858109020a12d401b82f90d920154125867718de329c32f89c2904705f400c805b00ca01a403588631046236c639813318f5264e1628387031e026c0c58585083a107c046840b086e0b342378f09196600d490d8059009a0be41958323064e3e1c5018265197204cc4c791fb132532e66388c8f00c232e2501ca0306f22d0a7c3cadd15c247ec5714f0982fa006402d806500d2218c41188db18e604cc65c4eaf86f62ffa756c37b180d27ce86a89f306fa2ffa73fc539174138e663e8e369b5f2d4c1be89d299bb14e45d54913a1aa44145a54827a1aa44144894825904a43544134ccd9572435455e4ccb8266331e0f5819a911708e43084885910a43544454cc396e243545b64cbd80f605ca65ac1eb1c8932ae1b88b4c995314cc57d4c9586ea254a641c329076131f60f585d498e7046c0a849818a7214cc5c1476f83a2084204dc18b0b0a107420f82b7011a102c21b82cd031e0e1c16287410e3631cc659803501ca00dc641810b0212112408284b505f21b2402a824b0cee31bc4e18ca70cbe31f404d876f0ec632540cc8980992b32ac65490bf18c531f663f8c5f190a322463e8daf039e01741498c948cbf1c6c099892d12e2197c4b94ca7993a324c6308c9f1922073c02e8293061a325624286d31f6531be65a8cc31996321c65e8c6f199a070c17f805d090a1eb2641c03701ca1c6c15b8437059a11bc02b8059009a0be4083832b064619dc64a89c318ee026c3b787631906331c6538981925e260c32f8980994f06646318ca7051a01d2663c71b0cee3254099896f21aa1c6c95b899a9907327464d85cb191931de6418c850b9631da64accb51996172c6634c738e36102c21b801902a23374224886b1c7201ac034806500b61c6c6398c7b02660dc44144c7b993a324c64a8c8f192e31840e780410612120407387ac98e701a40338c7f18e60dac63d486b90ce43544354cdd99ba11ba71cc37111cd32e664e8c9b1926323c630847701d6073c18491f08317161420e841f011e115422780ab014a062c046817d11b632ce0c680e291b7218c41190ed11b5062e0c58cb892b30dec4ac4cb19962171c2e68cb299730adc046840b031e0b1401a88dd91c6435446e418b85be32e4011818b201932e60a88cb89c6f0dec4ce4dcb86f62692662c37b122d32e63a08dcb197133061b88b52997302346624ca1994232e41b58cc09b970e1c1d84cc58e360b140c6803504224a042738cb11989139e2988dcb0b8e173471c84e71b99)))) (q (q (ReplayFast.packedGroup 6 0x30f41bd8b3b25e30ca41d883b70412453c9024d979b2e1a12977c4510e814b961bd8b3aa50314e45cb527b8c9a1cb2778c1d902420642722c109097d280626c843486574b94195809b1e72102c7224913a20a244c5004e45856e31bc2c58ef10e821c2c3828e4511e2266e882899a9f0f4bc434249a38a8a14924cdc2b71f9a3e1c15b899b026643544d191a51869308624986c8934714c429a8525184123c62c582b711e230146038bfb0cb21cb4298837b0bce083471c48f19de2268c93d896f1de2162c0999281098e13ac86885310a6a05f42f285e70a4a23c41c684b309564812940d2ef0a6214d42928c10a4f730f44d284c7026613ac2ad85310b4a149461349a39876268c62e84c709d614c429a8525184939166378ef1123a39127ebc5310a4939165798abd1fae14c429a8525159531be93d8e451f0e31bc94092f31b8643544c452f382663f34342853925e31bf42755281a1aa4a9c61a4e459c8a0dc46034e4583164a0497889a51c8a2662978c13325d614e48d292ef9f6e30ca975d2a718794a069538c3aa4f749ec94092eb220a2b8a975d2eb21aa370c56952eba54e2b6293dcaf315d22bc45708abd1c8b14e47db4e3ba1aa38dc4ae499ba1aa266a575cdcb12bd280686a8aea91c305f41c647ad8be2193c30544a1867a2802020c2b724f6084416692e9180a2fcc5f4897f164a23842cd81eb1c7a391471d8d8309421ad436a80410f5a0e641d552e9a4362e52972c09b06564902964c33f07194ab65708abd254e2b5a94fc6b10e89490615b840b24f64902940cab5157e370c55b527ba20a43545cf524188161c6c3a0858b172a2dc490dd2a71715472e11c89e498a309943258c509b9b3a0c6288a9f172a2c1439987390e4609ac8e5816f16e22dfc2ce896f026607ac6e651cb85660b741584e838e4219026f4c40b056e1b2421a8031004205443358e8318a3247463790d51f0e441461a8c511336166c35b81331bd13a0e7418a9e9347268c0998c04a18b0e5c53e4de58d5a1adc5d24c4b8d5a1adc625496b8b3616745ec432b81360adc20583b5065612b42498a030b161bdc379832512d6283c6f24cab8a6e2da2507ccab141d39661bc8a0a941f283c5a18b25254e2cea6f2c325218a33348ba90d5254e2b4a65ad2a7150925ae19280e101ae084424982b70816199c7aa8daf1d064a7c15b90d512d52f9e2d28be692d72e445bd8b9b12d6167435b8cb49b5f4b2454f4cc1806a0d3c64ec4db0e31280e249841b095a038406b83b5056e102c82386f7061e0b7c192846f140617942f487410de614c40f3870b0c9a05ac2a283e7003a06441c6839519820eac6d78e39193a1cb44b04c9d8266435464e8b390b4a2cba660cde525923962501c6f7208e0ed415b840b255a472c660921b21aa3abc501834f253605f4940521b9c720d3c1cf838d02fa49ea660c325208e33028e5c211064a411c15b839f199a4a641a7838d02fa472c920921aa55b0ed40c892aca593435454d52ad8e821c2c94dc39f07194a0e7e08c1499971cb455149f386f630f248dc05907cd0cae04d83b5056e102c4f9891b05be0cac19291f12506112c94d8ccb198232ae1b68caa9983283c6604ccb886a00c4010815107860f3c0138f39056e02342058ccb194249ca94dc32525363a0c15b840b06da4a7e86a836f13a14a6e21a83d1064a0cac018802102a2009c79c808d08164a6c94f909500f648140b8529f858a0adc1c6871104ca4a7c37986470d994a7e326866721aa47964de8ae70bf21adc8f2529b88160adc666929995ae4a369538ae0a50710d41e182df004e0234192832b006200840a8846f21121c2c03d838d240a42540b8491b8136246a650c0e3240a074c936838c923710d401082c519420ed4205891b1d064a0c20582b721aa0dec5d05283856e32aa741c36d16092f9e1cb8e82923710d4162802119422a7c20582b7076a4a6c20582b712352f7686a929917ce3ba45ee4f099982209c7849227a51a4a0a901c3751349325615b929f2536480c38c9175192a0adc91381eb21aa1c9456986cd15ce166c35b8e44a53f2af456b895115162b842738e358b3607ac2e841e5856e079471a929f195643541cb81590cbd4a9e26391f699574354655529f99820e5c0ac89209c6b38d494d891ba1aa246a94dd0d5150d38d656b8951151638d4570516f8bd21d04902916ea533435494689891dd22612946c13303414a0e4c58ee9130d49ce91392729bcb3794543527395ae2b847748acaa46f03dc7f94a0f86f20dec5075203856e48da665d0c5199a332c86a8aed06fe26f2665ca87150a139c6f24ca1a08e49cc22b8a0184aa0be24f9c09b086a00c41da82b7081605f41c48387032203540ec81d119420b7c16e832523e232f44e9d203056e274c4f989d3056e49ec86a8ccb14020df46234ccb999638da940cccb21a226224e9c031004205444e98826a4b70dec59249d393a6372c665899293a7257c5a18b491676274c2cd81330472375290dc95306ee24a265ec435006200840a883d1079e1c6c823871908961c8436686f30e5e32f271cd2811649328604d8435006206440e881d902fa0ed41628ca118fb0be492d8c7d23e210d4018802102a20adc205825524e64a0c86a921b093a3abc5c88e7f1c714a0e15b840b24f64a0686a8b20a4f7) (ReplayFast.packedGroup 6 0x9404dc66904a90106805915901c5006604d804111b6006204dc0410032026c15b840b123a02e447b930b26064c5446f40b991fa241c47240419dee006604d82b7011a102c020858b208e006401380b9090e113c25884b301c630840b98913018905ce03f8eef073a321440d8c7e818b020447e90d111c902e602080191e72026c20580b9018a3bbc384870b02e503160208019004e162c501916f014a3c5205cc04100323ce4162809b08160e2497280b9018a05ce2c59047056e3bbc382817313364354434417391e221b2062c0410032009c2c585e9140607447f8401980323f5205cc3cf02523cac21a40418136020403f80410896113c05c8c750e8102e640a804108960b7c2438435006206440e8881d0042113c2258449013601fc1da882305ba0c9484486f100f6320463c8c872342317a020c8151e720b1404d82b70816205c02080c50c0a308405c80d501ae10d4018802107a2054494d88630e223144956836d111902e606288150c0a308438d8041102e3ce404d808100fe1d0422b80b91ae635ec36886d51af235ac19e866b257d031602088151e72026c36780b9140605cc21a80a51f3502e605c800f018a020403f843708ae35bc6b98d77094a1fcc7d2876307de14042838d751ac202e4000808100fe059c7ec8cd082e7010440b8815004e3ce404d808100fe0adc046840b1406411c21a80e3006200841e783d1078605440b9838303aa077c40f8c9482e7009c04680e3208e102c0f28435079e009c79c807f056e023420581e7194249cc78490d517ba2412020c817102a0b1404d80c5081610dc9728c73103a05cc3028c2105be115c22884a110c60384020486398423ce416282b7081610d46f483d11b99181640a82b7081631ba16fc2b708161d0438d8c6e82e720549728c73102e4c1c1c4809b01020adc20582df0e7a218c0188129024210d424986f70de60c940b98a0f235905ce333860500f61c64397817290c70b7c22b8817102a4c1c97283870712009c162809b010202340c8803501c2076441182dd064a32f415b840b13a5208e0ec80e1058a026c0408c7c85bf205440b9307070e009c79c809b010201fc15b808d0816280c823843501c60f3c1e181d908de0b7c8c6881fa3fa242447e92a711c9207606a92fa902f205420582b7076a490463748159faa0e1c0c78585083a107c162809b00fe0adc046840b102a113c3a08c8518fe205c01a8cb319721b2440dc743191120567ea818f0b0a107420f82c501360adc046840b102a205c01a8cb3015611bc02c82f9020e1d0403f871b18ee24244118862902f207486a881e902b3f540c78585083a107c162809b056e02342059047264e205401a8cb301560c9c6534815903e205c40d88dd25e62052993cfd5070e320a269c58f0892121c27a84d309a210d2992c7210c954c8e392864aa643121c2f2531f8b4a156a98ec65915414c5e2d28748a62303841cf530783a2084497dc19101ae00c421a4c0d8b3a3032972c01d004206440708434a1eb19645d54fcd87862212662c58f07c243d2442c54d09e921ae1ba8b00904b21ac442882521aa3312665c1590a4d2ff61bd837d139923ee1bd92a716850cae010825481370cac04d88e311b72ff447d88db123a0adc205910508160dec6654c4586f62ce25fec8db056e102c62282b7220a0adc86a8bfc988b02b4013931108164bec86a9105254e3112665d0d516952806262870291f7236c15b8593208e102c7e648db923a280447d925b123a280447d80ad0b26009c046840b25ca4a9c46d8201036a332c90352e59402247497288fb96e24c5c47d4027804e4c1a98bc0ad0b26102c0ff9313036923ee05688fb186630ec9888659234f4a846154a018b264c5c5009047180d2806056859308164a9c8d384c7015a164c79c840b189e43442ad817d0b4a06dc60b812d0e4613b427583d50a622334292848714014c6e0ae8526a633136401a53178b26411c61e4c9789de13a41ab920091c7026c195891d056e102c471917711ee4c2c9818c97262b0adc86a5303a2ee102c95390d506f6164c9818b40a617164c823840b261643545ff530b881643542c9904708164a9c9818c4691ef0adc47b9314a5e312c42f286f30a6249ea47bc2b70816435447b92f0a2ef4c2c1949177229e009c21a53158b26411c20592f5a1aa30da471c09b06564c2c2c99047123a0adc20592f5120e301c471917706f638e2483d30b0b26131c48384b1119a17941ea853109d1241e2c9904708164a9c483917713254c062638593208e102c8fb8c4ea5eb164c823891d11f64bd2665c48709664c02544c3751511247615b840b19962474056859308162b5c55e92ad234f469c989c17d21a14c462c9808d040e48440da9207030a3e5a986c37515014c161ba8a86a2eb07cc0714ccb856e102c982930b1996435455c4ccb8b26411c8ba84b10de617943268531199545d6205930d254e45d2987d2a715c94c3620590d515a54c2e0568593011a124c21a80270786233425a80e30e82061438581b503aa0e32982d30515794c260fe81b4a60f037c21a53058b26102c94c9303896208042f45177815a164c046832921c2453c22484b522ee4c060c280e2a5ff162c82352fd8e4a149297dd0d5220a30d297cc7230a494bc61bd92f116714bde138861ea5eb)) (q (ReplayFast.packedGroup 6 0x24a44de8c5515e62f5c4d28b5302660f6422084ef0b8e22b24dec9bd18f625424dec95715162d2458b813307b243ea4abc37b153d24a640d80ab102e102c4948957133a24ac4bc495792ae2d344958b1892af07ac4ab8133198e06840be808f071e0bd41ca8c2092af2bb4558892b87b21114597916c9253206c0558817137a24a41bd895d12ae17cc1ec860b0c9a1974628892a925325344a385f307b2182c326865d1252314619282f305ea1bec12580ff016126f64de8bdd86e229f24dec37b03d614e42058bdd03d61754396837f093a19344c289bc98430c3c1d54bdda3f2175439686a9166f127432686f2965f08c404782f6965b19443964a0f8d6e47e2501c36d163126be1bb89ae93db0dd453f49c18b021d024cdc4872275248626f818f0af1206e15b840b165a206c490491d8816435240dcb2d1036247419482b70156102c5018f4f21aa270433689ed07b2266a4f6c36f13d9280e596891d056e205c20590d514060dc44d249878a6214d4507898694072cb4055881b0652247420582b721aa2cbc1ec81330682280c1ac4b2f86e22f5a596cb9d1036247415b80ab102e102c5978f4f166e2cb45e64b2f9036247415b80ab102e2cbc59bc32908161a1434186ff0d52438424e8443011e0be411892b906b12cbe1b88bd0965b0adc9764a85890e10ba507c4d725f9280e2228231011e0be24e9c3950761270637d86f5090e1b324cdc441088a127404786fb05f219348e948db95d24bb4573481b856e02ac413840b123a206c71c88db124343545b8481b9036135c48e82b70156209c40b840b1242266c48990d513820f64277813315d527065eb837b162d248640d84d7123a0adc0558827102e102c490899b8a62149429387110e0a4a441c6856d0e81248648989210d0a1bf427581331c75206e15b840b1036330a46dcbfb25da2fe434286830bde1aa4757881f8cce3a0a40dc91d056e02ac40b840b1036411c2c0881f0a621cc446d90d513360f644af89910a66261a4afc13312be327c60b499b977a14cc5e448db904a4bb460f85331885209662085331839207e15b882521aa236c099881f166244fc5a148db930e23944bb481fa1aa04cc40f88da930b0c9437d48db977a236c5e44825904a2d2460f8c4311b62662412c825165e257481a8b40904b0adc412898f130a256e2ce88ac904b04cc7c3481b923a0adc05588170816206c86a882512b626945eb8c2702660f644afc4c509d9256e29a8b7e904b43544128b311336257a412d0d51b9604cc1bd8bd7103f0f64277481b923a0adc40b808d0816207c2c0881b12b614c42f385e50212121c4128cb292b7256c597895d13371314647495b92b604cc71b495b86f6308c4a5c4c509d5207e40f892196920dec62a481f856e38ec099881f165e44fc5a0481f856e248471d481b9036207a490c37b188e40d4611491d856e102c6d749138e46241e2a3852491fb43544a648f7928e2534478c3d92411239626291d091bb2ba432e89c091b707ac436c59d0ba1209e1e4848f085d207e2bc881d8e2e0e3240dc3871fa5205e2c3873b83123f4a273c4930d9912861bc8a0483cb0dcc4e24041803202ac0b9804108ae0bd417b832503ca0e7c07081db086a088419541e587160e3c1a692e504a9010600c80ab02e6009c046840b208e079425885e90bca1d040f3873b0a621c2c1c8838b02fa0e5402084930dee1bcc187864d09420eac3968b2889430eac8688afc83cb411c00c80ab02e63ce4205881f01c210d41e781e50942209c32f84e717ca2fbc5ed88158be60d04302c4cd0e05139e30284e68cbf197c0ed81df24da0e4232fc38b071e1c440ec852e8c0b0e5c40e44e7963a206c2cd8395071e05f42af44a1956a2a0455b84518b3622b20f2c019103e02ac070843507860794237808f00420f3c019904702e63ce420584510942139c302839503b6077c1c8833f0e2214bc40b8815098e197c431c5f30e0520561bd8c2e8e7707440ea838e83cb0084019844f03ca0bd4192873a89cf411c237808f09ce18141ca81db03be0e44388852f254e0dd49414605871e05f430244e789ce05f41c78391072a077c388852f254e3f04595460589ce43b486883751319139e40a8cb10d5247e2250c0190156038421a83cf208e05cc79c84a1072a076c0ef83910e2214bc49044a1a08e05cc070843507860f3c79c840b07160e3c385871102fa07640f2852f08de264c04791fb244e07ac90144518156207c0708435006200840a883c3079e411c00c81731e72218c1ca81d503b6077c1c8870b0e220794297860509ce11441ba84a090c7038421a83c3079e05cc79c840b07160e3c385871102fa07640f2852f08de023c4318a8515a22b141cb931690c743444a590d71505207e00c881f1047440c1c8481f803202ac0b98191069e02e240ec81b06f60e245f6481b87122c7240bcb37262e2cb240ac815064a095417b808f21da43444ad481585e61be4118864d238632c2302cad1262e2b12250c9531c6a2b6a228ca830713166c3a4417386520bcc17a914f08ae0bbc21a870b00620e441c581db032102ae00c8585105a0634055817285bf0bd417b832504a90796227908905e905ce3a0870b01730e7c1c540ab8b0a107404687410652456c38482f305ea15e422780ab031a438437d80e30d9a) (q (ReplayFast.packedGroup 6 0x1bda098c09b025e04c40998585194e322c64a8cb3a08e290a645c585083a02341b790471916245c505832f19630ec41db839d1ed1281e3338a06994f04bc1b8813099433d1c1db4c9f8962441a642c37b144d04c654f840b02622a6c2c28c85208e2a8a643d047166d32162c2841d011a102c86a91f9056e1aa453e8859105a06346428f470a721bdc2588a98990b1cb41bb864d222226c24acc4b10bc904c609891f906ea2562640c717072525664ac8f4f15452cde35b8aee82630e5c8ce8ae706ea2bb43908130943b12c437949878662038a4acc6b71539252635b8ade927714e40f5872d166e1752497c49d0d521bca2b4c375142104be2b48845013604bc49d8949127a25ec205897f057225f441385f3047647e430686a90c9a24bc50e8982925f193432e892f2222256249dc12f16e204bc04d893a92bf4b54306493b8816209c4a389870572257c49d8c81047647e48e186a90c9a1bcc37a9111090e0c3c21782db006602541328649176132065ff8c7d9e9e2fe249dc40b0572257c49d823b23f2470c354864d18fa025415dc44305b6127415d4c7d904e2ec45da881f11fa483249dc82717fe2fe459088fd085e0f4449d881e92bf209c2058a5314b229548fc87210cce1aa4379895f0c81261e50a8aa515722b0404a91f90d521adc55d84430cce3d624a3c37115250aee18786f8825f15a44228827013604bc4a382bb12ee25044cc897584760f644ba89a50c1e1bf42f884e9133e14c439849758c221944307899f0dfa261c27442bb813615a4422812f128e0dc44a3840b057625d45ea8baf933a0ae47a7899692eb25d45d785f3047624fe900928a92771aa493742bb881624ec49f92af057531e61bd895c929b19343549110928f25444a3840b0ef2253263bc947129a2f561ec90d5088a0b4c96148458b0e2112097c09b025e2a7c1b88133104e102c5258bd5012a4b7c5ce4a4b949629d453d83d909de13b429884c3098a4be452f4bd5993e2f3a53cc2b914f115b615c8bd4825f04bc2b4809b0ad923f606b8c768adb04cc2058371148e23f42c0856d175e0e3c1c880950ef20e54388844303420ae463c8c470b961d2263cc7330cce2e6a639c66d0e6523f6523813311fa2ebe20582b9192a2c665e88f4f1799291e2058a470ef229dc15c8f4f14e5291e413840b148e293c8fc82b90d5229243338a1d903e1bcc4afc3d1150923f641680951631219611d91c306b21c043d0c72b09d50ae62fc86b70cfd04be2b48827081604bc15c856d071e0e441ca871507af0f5c548877987b20aea1ebcaed233a2b9c8e6881e857717cc8fc86a908822cdc305413195da46740988ae6857304bc04d840b208e2bb455882df144904c63338732825f15a4413840b025e16042b6838f07220e54388871502622a443d090d482632b7429c919d0e5a2b9c32687470d521902097c5690136102c3bc8741105a1c2c0be838b072a23f40418aad143a219415c82bb012a1d240ce819f088a110c3a381c301ea04c409783d708f23e0a47eca910f430f642f991f9060e1114961860b012a024c10b915f0cba1e823bcd0d50d062ab450e86a9012a0b5c221830f20710abe157808d0ef206240da80e11e9607fc1cf456981360abc2b488fd1526257c4bf8587031206d48238c0703fe496a4afc2b70816205c86a897a91fb15a404d82b7175e257c90c82b7104e102c47e4baf88160adc2b48ccc92bf295c5d98c7317f523f686a8baf14a60254976868317f21aa432482d90cd208d44ec456981360adc413840b0ad2205c47e895f134a25444a08977133208ec1ec86110c9a325c298873892bf205c4af90d50d0a1a0c97685ef0d52207c4cb495fa1aa267247ec8170ad2026c90c82b7104e102c47e8951128225dc4cc823b07b2184432682d508820c3c24e86fa91fb102c1b882b712be161c47e495f8e821c2438287070af206244a688f70c9a1944323894e8ad3026c6288ceb055e0adc413819302a231f46428c870266209c2058c791902411c2c08569193e0f64277853125f2257a64fca4b192b08ec644c34106b1321e15b840b0266435434286830bde1bf42fc86a909d614c464385811742207c88e8824990f411c3a08a7717a202546384c858816206c413840b11b71a0c34290d50d5217bc46d881f15d931f690c82b7104e102c1b88c7c990329d45e780951ab631c43a081a1088616042e58c4298ff08ec9614c7d90361a0c34290d50d5217bc46d93230c922b1c32685350e5931ee26184ea98f329ec5eb8c7318a931de243849313363d943794c73847631be04a82d898bf49ec3794c51805e0b2a40dca2115d22abc16fc3d90173025422240ab80a202c204dc0ab102e206c05c90470ada0e3c1c8834d05be026c1cf42df81aa0384217802101620b7a597cb2f15812d061b8930c817302ac40b80b91036026c5498371165f0db459449bd937a0d62494c37d139d02e605588171036026c4948581138220b4385818d01712c46396837f0c9a1bd43208325137d24a605588171036026c494492b873e4b8a04dc32913360bcc17a842f00a200cc05880ff21c21bec04d86cc9253206c055840b125224ac6278b4306f62b824dec70109d924ae4de8c4712562f2a4dec9bd168224ac58849bd86f626f258cc17d21d926f656e892b155524a605588170816) (ReplayFast.packedGroup 6 0x8ec15b86a923860d64326833f0de61bd41c58487073a3d1a169c40b12760ae40998921208e112c1a0835906de24f435486830e8e0adc169839521da25660be838e927b1bdc379832f140d24ee2058a3b23f21adc3548cb30896214637b86f3065e19348e18239135a199c4d543d7811a162c25883d70e8217a4070914f0e160eb47a5838b18a20642412c8510326132402081310266002420588250b1612c42f2853125fe24ec6bd8a429277469461b48258266102c41291f90d521adc49d823b23860d64326870109d614c439c8b99254e2e3a49dcf39148623f421a83d1103e28f2412cf390816248447e843507a20ae449d86a90cfe1bf42758531223a1cc4412493b903e2e6a49cca6b254e29c2490cc47254e30da46dc23b2385219607d80ae90a30dc4098484f8a621cb2264c1310266064c004808d086210cc0708487092600cc018819109920b2c42786f70de63d2c1c8832f0c9a0eb419f870b06b21d042ca85eb0a6213ac263872d148e08ec11a89fa909f03840c982ec8993002421983d1006210c4249848701c204c40c98f390816438417682b721aa13244cd83250996207c9768b9a8997435472c8b4c8993102c0c98431090e124c87084330062038417682b721aa266c192837d06f627421ebc4350042162c8f89211015d04c60048f3909920f5c098840b23f21aa426586f308961d0464387050e0e1902265c6b7099504c600484c902620f5a3acc4930de5132e54e866715450f5e0c98f39011a102c218843301c2121c249803107a2064426590e11e960e541eb44cb832610cc018843101c23ce420582ed056e236a264c0090816132c26446b98b162562265c5f321aa0adc2658a9726260e42264c00909921ae4098c40b02611ae60c98f39086210cc07084870926266c019803107a21bcc870832f05960644326839104ca1c4432591e50be6475454844c98012102c54d84c923f21aa453e893b1532162c97844cb867e1c0c2638a968993064c221c40b086210cc070803121aa0adc176c191012d0aee15c8ad5254e2b7a098cad3098e4a9c2ad8add0b4a162c258920f158d026e5698a87098e3bcc15c85a515ce2b1c3928fd71621025e1cf838e8013002404d86a10d461cfc205884f012e04c45d9897f14ae02545fd823b05b20b6c22182b7061e1274416817d033a079c2f48bf321ae0edc5924131812e026c35186a1109e0024098897b0d4624f411d840b06e2260c2f991f912be1adc390897c847b0b6c221867f061e127435486f88337141c6ad4131847a025c04d800908160aec098823b033608ec3508bb50be647e44af86b70e422ec2098c6a3081629647a7813085772ffc15c8c7c847b0dc404b419b812a47e48e186a90c9a0aea04bca930013026c35088270d46102c4278009012e26644a8894112ea25da04bc6a10d461cfc04b881b0266066c11d82df06b21bfc380860d09d61934298872b0e722f5a0cdc13306e2292a04bcbcf15d229d404a813321da05f489784430342307c24e81e7227e17a462140098816002404b8bd501361a8c350884f0336258420582b9132e0dc47a7899c8337025c4b0800901361a8c350884f05da003439f819a84671fec3f0419b812a04cc490840b21da05f422181a10af220b40de80f5079e0adc90c8ceb085e4bb416b82d902a211c49338d48812f026c35186a1109e025c3508962812f2584004809b0d421cfc2058097047604cc86a91c3056e1934416886506b205f4380833f033613ac1c581e70a620e5439c85e70e9217245e5409788160ae41b88b188013258426587590012102c049c3d923f2435435c92c3088a110411e915f01d6025a004c4cb0eb20f6404d86a30d42213c4b084c90c260034367840b0266111404983d90be647e486a82330d72002415e92c30c1613bc3da82391002429a119c3d923f2435418382328eb3026c35186a1109e258426483711e9e293a265c09b0d461a84427896109920dc47a78a7689930034351840b14e6329c49c83d90d46102c099844501260f648fc90d50d721adc4288233a58613b4119915f0992132c3ac4ca78d421a8c5078a4894e71a8c15c8a7292c3026c205896115362f543508a9092c3258404d4a538b3a1d12427c73f055e213a4b0c6a31425217e15b8684825f4774366409b825e1614823809a8263294c5078a548137026c097813112c2217c5198b710b0a1074046840b06e22ffc4738b29047635e25d7c32f0761217e205812f026216144b0841d011a217c55e8ab915021d0438491f90af21aa40c68f471ea2038a4b0ca9306f62dd2414c3670a1115d62ba8718826304c409785850136329c414873b175e35ac6ba823b12c212c4661c40b198535ee11d8cc2929f1aa433386f29053329c098812f0b0a026c4a788290e76258682389a49053161439d8585175e10746b58d750476411c046840b105225846bcc7410e1247e48e185790d5219340c68f470de935d682389429ad7411c4a94baf8e76411c4ce494f994e04c40978585129e25bc0c4884d208e15e46138ccd189d253e6538131025e16142058baf129e4c54422494f88160db44a74cd18be61934306494f92a647e435b8f4f129d2ebe5d78189109a411c2bc8c23188e333638b859d198f226c1c64cc38be6183432686f30d5219fa65ed16b1973028c9844c8b865e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c2f480e1041a00c410082ec8137024c35180090d4210c421980330596008412b83c30772124c2438f390816026c54f82d302620f6451f83ab8476399472f8e611caa184418391551bb61ff43f0413197924a9c5e1409b8012024c350843307a210c42498f390136207c351840b07b604c45ea8a3705724a9c536413196b60ae49538bc6825f0ae454e409b8012024c351840b025e102c00480930d461a84098809b06e20eac49c92a717aa2f2a1d5cbc517aa29aa1a2c711018b1904325866904c9026e1b88920812700241d582df0136024c0628f39068a1a0c04b92db086210cc4a88941133225dc249899b006600841e883c304760f64197826504ae207c72f8e651c9a18744cf434580120eac16f809b0e36024c06287410082163421889510926266c37983250c9a0d121d5c0090126026c38d80c50816132c3038ef50755181e4c892a713150eae218843311fa266c019802107860cbc12b8b8b153e2e741aa83ab0b4a166c7aa8c1689970024049809b0e363ce43a08041086210cc4cd803300420f3c1e1832504aa2e2c54f8b9d06aa0eac2d2859b1226305a1d5d1cb1cc50d561ec8b6281370314049809b00120b7c265896e868b26644bb893307b2222a04dc0930012026c205812f825e4a9c5ca42bb8e8a24bc2e7412f94ce2b5c6198c3d185608ec29c8345025e0d5464b92010c0e1c0a097d1a71879026e00480930576026c194812e857710c4243849321c20eaa097c0090816024c062812f255a0aec47d93008757102c94c82bb254e264a15dc9f3167504be57589508127024c06280091e72102c1d5812f05be1a0c04b92db086210cc249899b07a21bcc40f832f0c9a249c8e182b9132d04be38d82bb1dea04bc3bcc44b208d04be205877911c61bcc249812e91c719b44938cd08ef3263c953898885773ce420584310866121c24983d1103e1bcc32682bb07b617cc46d91d5057229221edc2b917350f5e2cd8e668757024c38d80c500123ce42058741008210c421980e1090e124c01883d121c2207c1d5858d05da0adc86a92ed132d01062c9804087573ce420584310866124c1e8881f07561de41eb92a7141e2f1a1ebca0f17810eae5c392a705723102102c59b0991025e16f92db07ad024e004809305be031404b820507b50b7e24382de840b0eac2c585e9040a124c379864d11c608044a188db1339238e326837b04020f5c49b88db12b90eae205843108660384249899b006600c4165830f0de6193447183ab25b623da1d5c8f70b1a481c3a081e70e160e2c1ca83ab169a236c51848f792f2250c5ea899c91c7193447192db03220e3c1d6884f0bd5238e39685310bca163417643db812e024c062800908160f6c2c584b10bd21794298820501ae124c4cd86f318be254c5768207066a19a459b91f8840b009c04684351e2a008407d9225243e02bc385839103ea08121edc09701260314004840b0862121c1ed48cd97aa2ac21edc3db0997080490343db98ee24d204bc093018a002447188cd081610c421980e1090e124c4cd8031064a1bcc32690e1059a23dc1ed809709950f6e1ed8c3691ef1cb429885e50b1a0bb415b90d518f1238e04980c5001223342058431090e124c379864d11ee16342f285310e5a2bb43bc8ab0919b12c400cc0190082233405683c312360bda04bc2b721a205f404b48258572313240dc2b918711c16381835509d5132635b8744812703140048f390816024c2648371124217cc38287a1898e4a2a382ca6b131a08ec5ea91f923862f1435486b70c9a3d042c98c390e821c1432044c988162a5c9538a9889434804381434381ea1eaa098c131098e0d0c9538a1b17aa2aaa1a1caad23622b72098cad315522f5450c40938012024c194899b0862026e020801923e5024e06280090136024c0988343132a2d1448788e323e60c9425043438012102c020801923e60c949538b3f06f227fa098c131008200648f9832506f624a2098c0090816010400c91f3254e0c945fe4093859a102c2188487092604c41a18c4701262f2a1a1c2cd06864a9c1edc09317890d0e61b91b317a104c6098819786f62bfa098d2a7188a17cc1bd8b0f07b2182c326865d0df20c944e6409b8012102c04d81310012102c020801923e60c940cb92a7244632d20cbca8306fe26e204dcf39081610c4219848709260f3c1e8809b02634c3c56d409b9532026c29c872d0c9a197495386f9064a26e204dc09b155903160cb8131001203141a18133173a325451f4345899208ec1ac86ff0e021e8430643438326102c56b881b07ae4a3216fc4b1086103160c98131081600240628197153e0b7c47e8435086200cc018802104ae05441a184b125d10d0e47e843507860ee40998f39104a28fc11d8dd31ba2373c6ea847700c60f6c1ac8701068a0d0c27587510a021f6c837482586da2d22341c8fd25fe10c216fc13308160dc453d8c55187a0b7c26392eb17ae313c275858b193d132653392a714dd065e0048193008210cc018843101c2121c24990e105da04c4010815103220f0c20581970266266c192929b0706132434183d91bc2377c3a18ddc8d070db458b44c994122d22169cc33254e310a0cbcad7155e2ba426383d909da43440cb8444826304c40c980090992010441283d706e204cc013808d081624ec16990d523f2) (ReplayFast.packedGroup 6 0x213420e85790e2e0e344958395004a32e48b5839d1f82016a47ec2ed172a114c422c40b2435207e326873688a708146028a5717f608ec2298587108a207c157445388163ce45f4859b08a6156c77484c30dfa2f7c30687450e4a149436885310b9d207e2c98189109a15e46668bde8e031c842c98189109a211420f841d0af2486436487132101181e2198587055e2112229cbe9103e30021ebc035069a4a92176c2ed0b061c7410283d708a6134e353874088a7160c38e918087af0bb42c184d109f604b41b8888514f6325462a43ab82d60eca176c20508163ce41b88453086210cc06b8487092600cc01083b9079e0f0c12b82cb0166134c1d582ed07ae30ec5338c331786304411d849f0b3a399a1ebc60723ee133460f8a5f07ae2ef2269cc2b09a6313a229c70108a60f542c7820506e2411c62e8a7b18aa08ec87a86108e03163c1b888fd120e13ec27a87010a9a30f2380c12d0816153453d8c5504761c041ac490788161c3c4838f6d1879241e26191f691fb0dc479c840b1856313c47e84d385da134c60b48fd86e2313c471c70f1ed9222e1e1843290a31ac4529481f8b364a7a303cc5d05da47dc2668c2489a7133498f4443975219645ce43d78476127c1eb43eb86da2cea1e8c1a3032108160048097040a031454f8097111610cc1e883cf006610c424984871e720314004840b0886132c1b884d307d610c4249848709963182269c0e118562d0c62782ed103e305c624839f04d62f9a221c097111610cc1e183cf0772008401984310926121c06b8f39018a002420580b304ae0b2c1b88b9507560fae1768b8b1dd22dfa1d5cc3d14f631545eb823b0756166c3038e6685bf051427e409780120fac04b412f8d42411a04bc0090b0613442bc817d1afa031438e840b11161d04351812f12a22abc04b8a20825f160c26885790e3a1d04351817d1afa102c1b88bd7134a025c53d40c58012031409785890a92179424384d305be10bc26883c3226104be062800908863ce43bc84310866035c2438493006600841e783d1103e0bb4471873f0b221bcc058866d04aa102c483812f0816248424384930de6193446d8729081623f415c885092434c5417b49079722209415c8c31179a408460e48e388860024062877908660f3c7e6485f8476024a412c59b1819110e00480c507d70fac2a6817287d700242c1890685db14fc97c40c580120fac06282058b120b7c97340c587d6222c21983d1006610c424984431e72102c1028adb15ca0ae457780c50e4a3ba4567420580120814176881b8d4615b638e90a085db0fac44584310926121c10284cb086600c4070844308160bb415b90d525ea2f44623885f0b36238a11ec6ff06b108161f5888b0012081421983cf07862482102c3eb1116110c2198031086203840c8803307a2124c79c840b068a24dc40d856d104a29e411e8205134124e61cb8b3e926f0ae46294935873e3d2a499c04f01fa02ba494c36d167d110e1f5888b08660f0c1e78431090e0dc400484431252248421884330066124c24384cb07a200c40708f39011a102c0c88f4b068a0e5415c8adf07122b52221c3eb111610cc1e183cf001224bc4908442925f0dc49824345868a24ae1658390925316247d049218b22051427d47018e0247da489c7010125217e42f82ec920f1a847b548fb82fa23de1ca838e91c71bf4779488b80121de638e86a120fd1a0e38a838a87d7002438e840b09a2160c6be857902fa1d0435186a107d61a0c4a98ab1012e2892341c3eb00121a0c38e85830e821a8c521468380120fac5d0823b0be6160c268865f8682024e1ac80930c1d0fae0048d7d06e225141b880090b061c743a086a31426102c00484d10b0615e40be871d0e821a8404b8a90847b17cc46d80950476193411e41738b0613440b943db8a96448a1dac7250e3105ce27a911b07860faa04bc095088a067c049c3d5025a13ea020c5831ed5009e2c184d100b2006602a84fa8013024c5b8804107b61a8400c80930012009c79c808d012e197c823844b02e6199c3798493086a00cc1e883b482e71a84823844b0816139c0b9465f812e01041ed801901263d3c205865f0d5247e41b68b208cbf1a843bc840b02e705cc379404187b61a8400c871b00821d0204bc3db0d420064049840b1572411c2258097129e47e21edc0190126002479c84310866124c1e8881f08160ae45b741738c9a0ae45fc88db14a9025e15c8aba803300640498009004e3ce4046840b0d061a841ed8173012e0dc45f68bff14b22fdc2f9868511b647e415b864d0d5247dc77486f30dea130c5f184870cbe3d1a1dac6fb065e0ccc13283b50e22191a1dac0e305960e741c541738d42222c1da817291171a848bb46838032024c0048f39081610c42198487092600cc549894717fe132c52c91f911b61adc3268c030df2192419782648c0f10fc6c644cb8d46438200cc09315f2181c004868305be024c1ed888b09961a84049840b003235ec52c44cb9e72102c218843301c2124c1e890d523f20adc35b8c03099624ac320488b86f60f6a00cc6a100311a0e04983db00121a0c1b88b288d070dec5f6845117ed181e04990bf07b5132e3268669238608e44ec43db81262a4a169c58d026306441c8409b879e241a049c00901261a8c3508431086600cc16584870e7e)) (q (ReplayFast.packedGroup 6 0x4fc3a58f6105be03a42b0814d12ee28ec51f872308822dc42c8853f120e1cdc1ea864d24a905360a6836d155d05362cd84c9029a293452485470e610536391814d1521158609f8f6105be03a42b0897715d63d6c5924561962e197c5758b0a81d3114407445599f823ec449d855881d31584513859b032625dc545888d1662222411d8fc10e8a3ba443f830d08fe0adc16a82d901d210ec3d58f168ac3166c58b8b0d0be613343a485610e0624ee1ca817d25910b7e7aa82de8cbf1c8c2c8853f17ce241a16fcf61027e002432f8bf9127622b42ce8979182208ec961916d17b20f5416f493b86da2aa232fca83161e2cec515823b0be64b0c32f4937881a2f5240fc12d04620d823a5c13f00123d843a58451103d23ee44d838a90ff3ec447d8fc0903f002409f8b8b0d9e25023a5c87f15fa1d2c2cd87230d9e05fc58b8a8b15aa08ec2e785311eb6207c8f18b2490ff24dc601817f16091d2e514894f145904fe0048593025e04fc3a58b4b08a230d23a5c13f16661c8c00485470e9611445328c330d5a0c5440f86da8e972d240bf8b3887af166c3a2413f8b2604bc5998723001204fc1eb8f610a8e11440978a8d16a22f1c51743d78e4629a461d8f6115b205362a38bc6827f05342cd88ad027d05fe2cd90b0829b002451b8f61027e164c004814d06da2b5a0a6c6ad23f2292c11d8a96827f2ccc39180091ec2151c1eb859b1a4e289c2cd8f5b0a8e3d843918593032604fc0a68a8b047646440be881f0c1a1bfc2fb874906b205fc5e6414d8be61ab40a6413f90fe04fa1ebca2b16762f1c541414d8b361d2c8c88681072a24ea09fcb050e46164c38d8af9099e14fc483910d027e05341ef83d714fa2c0c32788da9497102c18a82db011e3b948b6867d07aa2cfc5254bc7903e236a599cb330012164c0978bce96672f1c0be8593025e00245998c0d180a30747d891910aba2f842618bca983b3d841b68ad8981b30345fccbf9115930362c98c0d0b363ec48c8855d09862f2c3a286ad17bd30367b08593115a0c542ce8979182208ec35682db22da47e4525808f07aa102c59f4b33981a2ccc7d88b3c981b24dc6018fb10aba46442618bcb163530162cd859d1825300e8588b3a978f00242c9812f178e2f3e41288ad179d2ff641288ac979f20945a490b116952f1e0048bcf0b2604bc5e38395071a0e3c19f82b7072e2ff2600c6ad17612ff649b8bcd145e42c45164bc780122f1a5fcc59b205d2f1e5e7836d178d2f9e1ea87370c9a48225e7cbcf072a0e341c7834d05952f3e7b089790e912f3611d8606979705142a684f6978f1d2449bc59b126d2ec62f98680801306242c3800917621edc4268bc18b6e24d2295c15d0a552ec60c489950e2e016e1c8805b055d00262c381890e36002439187b7109a135c2cb90cd1a4e107c3808b45968a2562380d199125500260c48bb10e2e002402dc99f253500260c48bb10e2e24ac26885871ec232e41c68391056e0094261857b08160024380841d240a06cc096805b17922f1c5e0853316f52f262c38189123b24742bd4bc789d62f0615c8bf880b7016c54f4bb39f822dea157c58703120abc2bd49958b0e062487e857d133e26525a2c141015206da0f9c5870312263c94d81f311ee2d125d8c189219a43f420e899f0b812d162bd8b4388b206d259fc49d08cd2cde12e8e9e9657062452a4b1980d640f2588c591031246f232fcafd15f229f4513858709a208ec32f444195d611041b68a9e8883131c58883d9081a3bcc94385c708812c461b68a9095d72c1457b840d17aa289a270c92b072200bc01984e123352b961ec928695bf035c2e04ad596a2127c58b4aad8312295a543cfc114c129e607084ba94eb0e5415b90e294e70d1c89c4a71892210c2537c3130db529b6243843094cf131c1a38539148d293e1d28748948f291c275494196b628dc57e8b8d1282293a52bc34714ab3cfc7984a4f8d5a292e18a86dc948f04b41af4a3b92ee2a7a15dc59d057527de1b789f693df0dbc4f749eb86de27aa510c5331eaa2e0250dc49f16e5283e94d80d503aa47fa504c3952355281e248842e93f70dd454649f38e920e942e849d183fe43da4e6cc0712ee2ed24d7c1b3036e03ec05949ab86ea26ba4d2ca991cae2a4a4d0c36d06de27524cfc0d911ed025e04b8995892217024c0c995130232ac5ba499d9dbe390c2e58ee0933325641c54997804a038a4cacb6b173214d45bc4993880219224b0c08901b20e7c4b0499180ce01940bb498f811200ac49548e38b2205142a688e309ed263624f8a909317166c56b49899546260e29b8a9492ff2b6c29b8ac292fb1b24320497b868e053e0a7835e92f316742cd8ac283cb07945474977881a1a124bacfc11599258e8a6817092c30e341c7808b12b125765358fb114c125661a6834f0069254e0448087036d15867d88561161a10345984951878610ba4a7c40d1b85251e2a6873885bf164416f49439eb630524a0c49f171924f62fc86b7228e1d1a49dc2b712b124de2ce8b2a9243123425f4907899e14fc27a46558d62195436c48fd892e100247bc1e31e951a162cd90f923ee05f437e86850e920adc47b4845872e44b216fc54d05bd181e1ac82d9011e471a229c54705db19ac78c405b85da2e54229805b0c0e0f3c87e884480b7164c5ca88fd0312) (q (ReplayFast.packedGroup 6 0x19ea22cc4590cf524ee89c813f15311a160198252855f1c94952413f855e0dc409f440f86f6166c85881930d0a25dc3a485d1081e07042e780f503da12943cec7f70f390abe09f9139142e14dc29c82af15963d6c55e42af827e44e450b85370a7224ec1578009131207fc7ad89f7157e43dc516c377136927de35689f691bb07fc396865911ba43dc5784825904a28ae2cd8acd136f13342ae48258ef243dc4d98825136d285e157813f2272265e0ff897506ee43dc4d84975a63a1cb24aecab3104a2a924a1c17d1f6124ee50b8f5b14290abe1579139001224ec7ad898892770abc89c800913490abe1579139122f166c489c9f314f923de1ba8a7c8ab31cac46d42af827e44e4157855906e2128454b48cd8e5a197432c88559372274456c4559827e44e42ac867b10a91566157813f2272156442ac371152d156609f913903120e341b880090ab216de29b8cc9156515661ca91370e5a19640ff8fc112ea43dc4db44d78312135c4268587125615f42db85b5004a00cc65e842e855f04fc89c82af13de11660c4885510990abe09f913913de06242c38995071a0e4494d8709133e07542bd82af036a11643a0413f81d23d6c09f855301d2164400491390ab2166c663817d12ba157411d84c30dfa244a2accaf3159e17cc2ac8ee8827f03a400488cd027e128427f89428943263c0c484a1125504fe0748009227219ec5358c3d15b608ec2f98591027d233689c8009119a03a4004929b133e35f449d48cd831224ea42ac5b7253519ee26889948a7f3d6c613417f848a093401a40e9801203a46238bff18aa05fc38b833f0e161c541a6853f186e181e26383d78d0a3fec1eb453f98aa06242c390fd0afa165c26490b10e8a314c62b86a9068b1d2c413834482ff00240748bff18aa311c0bf8c37098e44e4576868507ae19ec945417f81d200240bf8c468883114461b417f922e06242c3838d072224ac1ca80331f82308c42684d7133e16d42be900d197210ba074c009173229cc004817f01d211045128a7b0be614fc38b86070f4229aa303c00910aa062487e859711363d2a29fc0090a7e181c535453f801221540c4838d12560e5454384a1831200cc1c6839d0b0e213426b85b50afa265c7a1842e888303a40bf8a7309420cfc38b80090a7e233447b8441187923de11d83592402218a466c23b06b204b40c485871f8d14fe0048af30be614fc56d8873898e1c0a29fc00915e606242c3899521fa15f44cf85b50816233443788731f0112860bf8a73001214fc2508c3d0c0f166c8c8817d198d12862f9860704760d0425083588c0f0024551453f83120e341ca853f15e608ec30340e9801229cc4a0800902fe23dc074817d23222e3a074c00902fe29cc47b80e894134b0c11d8ada81d317cc49d84c70b3603a247bc8f7139b161c0c48717132a43f43db8bc08a5705ac29548f783120e444c788f7055e267c49a48f7931e161c0c4929b03e623dc39d482d8d4211ba0bfc00917ee29645048a731582301c4168bed0b3627340bf88db1812193435087450d520dbc88889f4905b0d0411d81890b0e20b41c782b7179920b61ca86078b0e06241a086070e920adc2cb882c94530db45604a0980122fdc5978b29155a11445f64a0186e22b1a2b4cc850ad127de32c891c93df0dd44f5c3711505253e518836d144925066308af2927724a456d481f87b24b0c40f84ee923b470c36d82cf1761241e1b88a14911b0bec93e48899986119243fc2b705a920962068ee88e971a8477a465f87b22d92049c3d916b900260048b9100122e547aa8092812f292c8fc4093812e17cc004865f1ec21d2c4128a5d158a2ee411d8341081a1c0c5ea84c317b6164404948258be613342d28ef325162aaa3a5c5f315a2298c605823b068220942c8874b0e05197e00480970b2604bc7b0887f0be6197c5628c190682155635690b10e0615548fc465f899a169438183410cbd21fe2f98ad114c6302c11d882586821c0c09f874b898a2f9239bc5a521611cc60549288812f3d5404b465fa1622b8a2b0c5870312107c5a240978b0e0624004871b0ac2295c3a08097132a1a9c38987171e86263c1c6839112560e7415b9219004a038c20e891509321254992865e8ac306244ca8717131e158449a465f98962ec22b0c189132a1c5c1c882b7131e161c47b891c80133d5400440e98e921c0c1ca92c8801300240748561104a197a074c0090e621d2c074413f86824a2c261809281d3238c074813f0883166c32f413f98222fa42ce8fc10a66131441440e98be603a409f84410b3625dc34284c90ab22eec52287210476257a220c44114b62f6463f8bb68883167422089eb029a27ba074c5f301d205fc34285590f422f82074c5f301d2296c4fb8c1304764b5c45c8c0e81d31674858873717d5025e0c489950e2e0e341ce871b0b0e1d0404b813f122a03a42e0474b8312265438b8391056e0e341ca85870e623f0429f8a5f04760d04303453f83120e341ca8391056e4354205853e8e6f0d04500473180123d842b089790cbf28243a4456180121c6c0c48587132a1d0438b838d072224ac1ca801f03fe0edc0da918708b214fe8da891488830cbc44d83b085bf2b0c55a8aa9029b14cc472413f8b2604ba074c1ff01ae47fa004cf55001204fc0748bfd16922c4c4bb8b3881d3) (ReplayFast.packedGroup 6 0x23845f644559652062452a8a2885b300242c690470d4e0b641038455030a06242c68dab0a9e170c25785ec88ab0024103858d208e263c1c6892b23fe0e7401280d719410b6616c817d031216dc30384550aba2b945de455d898e16942ae4607978630444728be88b6f0b640c48f610b6e181c33d8ae516b119ee58d836d1565181e16c817d0b4a26da2dbc5b717b2296c5db8c7f158516de2db84c504ea13a22dbcb1d06da2ad216cc0090b1a411c507838c827f04fc16c4441830a267a16cc2d9088223845c1444187d62e3a16cc2d916a60db489c8af285b3263c00484410d42497c22c80c50d42497c25880a305b2053c2c685b7159e2f8c5308561847615822dbc8e105b3023c2c68a6b12022b6c11d82d9030a06942f48cd11e410b6611d8391056e0b622b0c6a109d20f5444444598d4200240c4853f004a24aa220c0090b1a158422c85b7029e11044708c2888831ab42208a61012e2cd22dbcc3f0d5a1d1c1ca838b056e2ec204bc09709d2182448e456197c6302422c873717d9031635084b11e3a03142488f148a7f16340c4873b07223d142d685af20191166004818907220adc1eb85af17910b7e3f387f0827f002416f8553027e081c22c81850a1316346d5854f09c3170c25585ec88b30024103858d208e06d4230854f0bd904fe16f813f11c22dfa22ac8e117bd04fe004858d025e0b7c09f88e1170104fe22a87210d5a110451a813f16f9115622a85530e3600242c684e102fa1ab4868844115f628d4525891d0c124a1a22ac0090b1a04bc22a88e117c111563568b69088316943a242df8012163409782df07d611043908b8b171a28dc09f8b888883476c004440f81ae170a1f5c189071a0e741eb42df8012163482381f305be0fac89c8ad685bf00242c6904703e62bf416f836d001216340978afd081e13144228c12881f00242c6812f09d604b41af884515b10b7e004858d208e04bc16f43d7931e00240c4892b1e8a0094071841d0b5a245216fc1f317d62fa44228b1c84eb0f645ad4197982a23945e2418b86da22420a7c4c7099a2f8a09fc64f0d562472074c4b30956038a004c13f01d20024623818b068e053a0c5c13f01d200246239139029f0dc456e40e9801204fc0748c55029e25ec004813f01d231545fd818b001204fc0748c55155a053a0c5cc3314ce053e1b88ae881d30f5c7ad8275068e0cfc074813f029e062c3038196829f09d41a380e9027e0b7c09f80e904ea053c1eb884d0e2e161c0c4857d08160ae42da899f0f6e1cb4326834703fe1c5c2c381890afa1c54388837110ce2b9c2b08ca1104e25f21ebc14f04ea0d1c38b80e9027e26541eb85910316209450043d7827e09d438b899501d20d1c0c5833f032e280426283d6868b087c7b1427581d204fc89c827485bf14e40cb427586e22a6a0cbc3711571062e1b88ad2829f03a409f818b01d204fc497814f027e03a4497813f01d22cac1ba8b2114ce2ce20c5c347125d03a609f800901d2062c38b8197081e03a20c5c18b027e0024074867b032f30dc2cd897717a21de48588c56831704fc0048b4d03160e5c4e68389186d062e09f8009169a03a422c8440827f002409f8347032e09d40c58ae084eb115413a8197027e0d1c50b813f0b6e09d652285f3032e04fc1a3833f156e09d44398ad084eb065c09f83470be60d3438a870b0e2e06242c390fd0afa165c20590b10cfe2b8c35483451291065e09f871705be16440cb853121dd065e40a8371102a0b7c2c88275027e0cfc38b800914f6065c61e859b0e92217c1b386fd0a1214fa0cbc275001229ec11d82df0b2204fc38b8189132a43f42be85b5032e04b4644481585be09d409f8347102a262c4f98a8b1eb60d1c56b8591159620960a281ff128606ca40ac13f05be16de38b840f9eb6265216fc275027e0d1c07482df0a720dc455e42df948a04fc1a3827501d20dd446e8a8a84eb115416f8f5b081e09d409f83470b6e14e450a89f706ee07fc22845b7881e09d409f8347132d11464da90f7157d103e16f8f5b04ea11446428451027e273413a8347081e27ba228c13f139a0d1c13a89ef122e14e42288a8085bf0b7c22ac37104e90b7e09f83470e2e11544ca897905be09d400485b7131244dc8588591028a07fc0d9817d104916de4bc897f226e42c442a42df827e1c5c22a899504ea0d1c38580090b6e25e416f8a19216220543a58a2285bf25e416f89f7102a164c3a58828902b257426392a7081a2054553482994562afc566817d03fe06cc096913e85bf27dc56c874b05bd2056414874888ab11542c882750be604fc19f8717102a217c642481584ea04fc1a388f688ab205422a8275027e0d1c4f78c85081f236c395840e902b115413a813f068e00242db8979122511564e6813e84eb03a47ad85f3027e0cfc38b8009132a09d4530860514d509d6004813f067e0d1c2f980e90e2e265413a859110bd09d6567860515b5065e2c884fb036e115413a413f94763d6c09f88151476065c60b867b185623862d288e0902b28c451d8f5b127604fc0048a3b032e19ec61788151835065e0cb8a4894af1c9438c8a4d8bfa4a8a524c009027e2e62470c4cd262e0e54470855c948b0dc40744a3b81d228c61b8893a832f24ec09f8196942f3d6c5688ac5099a16948588ae30ef23bcc555467b8942)))) (q (q (ReplayFast.packedGroup 6 0x24062ce85ce91ef2be429a8afa91cb16ac89742af899e0aba470c6bd0d2523763928c9c90df023443748db83c60e32417c649105e3c9a466c82f13252246819857a9113035453c487381ae0cd2437c3c30069219e0ab800b1009218e19482f890ab11f47674847895a1bda40fc67d057d205638b835e89af1c5c38a84d6881f035420747b79db2459a3d0c49508051cee28381148a7f03f429f47379f82277a259c6fb09661bd233fc3c10ab1181e71581708ad3049438c455986920d2c01a453fa45a1bda284c1e102f112ce24684ba8957122c25d42d992d60b62250c14306c511664d2836d089b2c24220caf90a722bfa19fc3a3074a38c216ccbdb0b4a2f920fec063201107d6393871883e7155c8c941e59a3a0a54148827f19f106962c69046823b047408f8718832f07f48ba418b814206d209fc0971342079204bc3711355023e02d813f011e29cc06280090b1a14c410385e7088217b48e084b101d222f44fb8846811f016c09f808f012e0b645d5409780b614c409f808f012e29cc16c80090942181a047c0090b1a14c410385e7088217b425584b30b86062404781b50e1602a42309224827f016c29880090b1a04fc35084b10e9617b42f2870b03ea116494d81a508d63c5420d8f24827f04fc539856914e604fc02d873b13ee1564550413f80b629cc09f894f128217cc29880090b1a062c40a8197154624a41a081f3099e217a0f9c36d166a1cdc5aa418b928217cc004818b09422cbc0f987a1125107ce3db8a8e83170cfc004858d10aa062c0f987170e162094226874083e700240f9853e867f25042f9833f0682207a19fcacf15b619fc19f88e0827f00242a1805b0a621574004858d208e1c6c09f81f3030a08042844855801214c42c685b6905f1c9432148299e7a438a04bc0090b1a1c743a082070bda179c22e8461088213d40da84d1099e025a412c1890af913f600484e18b1a1d0204bc58d09c2025a0cbc009031235f449583911e8a11042d680252019016e02d84fd1eb600242c681971eba45340a28174902b1c5c27a8cc507be062c4b089588e0b03541cf413f8012163494d899f03ea04fa33dc23b047226b22dbc2010bd9025e2c680970346179a2aec7111ea513f6004854b00b5135e1e9895889a70f042024451895e12dc8b543eb8cba19644f3409789fa11742f2405b80b6025c53980c586e22a7a02dc00900b6025c2c680c50e2e0cfc38583470e820fac26b84510be621cc1b888cc88a30d1c22843eb8012163402d80c50e161d041a3833f0e2e081c04b86a7104a0fac2f9887309a5031602d80972272157404785f3001211442db84c7226e1c14572808f0012081c06290f71365031600491c1040e1a8425880c525b6028c220872d0c9a43dc4178f208b6f44dc1b889d11371114689b86cf040e0dc4228455da272025c2ae856186e2284a2aec37113ee2a82269c3711f6e2b621f5c90706e227dc55f408f83120fac2ae405b812e016c1a3873b011e016c1a3870b012e134c3a5867b0ac20dec4f683d90b6e4a1c50c45b7926e27ba2b0c37115062b9453f44d380b60d1c04b84d306f615847db8a228ac30dec4fb89fa89a7016c1a3809706e23edc546408f812e016c1a38b4080b7025c02d83751609016e04b8375012e023c26991390b6e44e402d800913d61584572837113d91586263858d0962158453e44d389a6025a02dc18908b2016a39dc95706e22a2a2dbc3711421134e89c8b40811f025c89c808f0b6e134c1bd897489a72a3459384d316a2131c2f987048b6f3edc04b408fa272025c0c483910b6e0adc0478fb70e760dec4fd473b951a4b64517455582fe0d72269cfb71679053e26c921d07a504fe40a81b4812f00242c680970e2e1c2c1a3813f029e1d2c3a084d316ea135c2aa82070e7620a2422c3d916cd20a61b790f713fd15565588ae515b5135e2c681890afa49648e0820721fa16bc2d68ca089a71c2c3a583470cf62cbc26b8c6109a629ac63f8bc489a74a1c1ec8a02829f025c09f870b001216340a784d289af2ac45798a25126e2b6a0a7c347067e00240a784a10aaa2eac00484a109ad15566038c0917da17cc2aa48158b1a1d042309206829f1c2c19f87170012163440a82070e8220945d585f3029e2e3a412c189168615f240ac347067e205433d881f0be6318240fc929029f053c3814815951e2bcc3dbc84515e919fe56d8af3029e218a33dc717001216340c490fd0afa16bc0468934827f002438891da812f002409f809705b2128433d867f17ae2b9461e467f827e025c16c867b0012128433f873b95ca2d9a33fca6b178a4b0c11d881f15b519ee09f82d916e912862d5884c812f04fc16c8bab14e6025c250860796ea135e5c784c70be64a2c55140979756290c26b8b75012e002425886a124be2e3c2c684c70ac22a8a04bca4316ea00242c68b090c0e131c5d686ad012d181e26b8b8e8b6f46a4004445588f63b8a16cc5430011062e0c5886e832f0804004413f827e0b642db819708aa309c4728bd688ab17cc89c845515ca28245354455978a2ac40a7928a832f002409f82d9032e081c2c6818908a916de09f82d9032e301c5da855d02fa06245f6814f1dd9157600482070b1a11564958391036a007c8c383b6832f11542ae819715ca23845df455d8312016a22acbe308aa) (ReplayFast.packedGroup 6 0x11d43e087bd0f8e3e9440187f722aa0fd46ed89eb09520ee41df859d0cf210dc6aa8a071ab52ffe6a683010daa11d413680f717fa35745ff8c070f8a0c6c1668c02980f1f843b39155000e01ba601c1ef1a92087430b8ee31aa2445450b4bff9a9a2ff403682b497fb0c0407b826d03de352436a84750536351c01e806f0ece1da43e287f706360c7425482cf0746352c6a783871a8602044e68bfb8b461d225fcc31d075235125f5cf0f17d309c46a34be78e86356a5f2c7431a9d2f8e4c986d10da6355c4088d4c97c318741dd848307ed189e23c80f1051e1b548488fe08c43189c3104bdf86621bec08282b495eb1a8c1928af497b7144c28587188a2f145c28e8f6e97b309a494782b497af148c38c4bd197a2378c21e8d5697a310fc21c8d54979f03c491a8a18979b0a2c4f04bcb88ea17342544bc99f0a1d7c7ed4bc79fde20325e2c0e71f912f0e02781508fe310e450c867d0fe21f9c2094bc1886e0f8a50cc43914310dfe5808ba106fe2782493c329064a249a5dfc04d00f52ef68d1919f05ed2eee2428f9097730f0c1f34bb79f2a11a400983ee976b2ed4729829519dd2ed6144828b1a0d2da61c881db07152d6e0fc85ea96ab07e42f34b538e2a1a2c1c84b518bf64c925a7c5bf01b2038a5a0c54f0a8e16e2598c03307cd0ed626783b49327264c1b88b3093272c6c42e4891932622445a04b4d811a022c82b4b4b8b0a471406c4993810e022c83e4891803600ac4c9825481b3036c06c808d011222425a4c69f20e52d163528ef496871c4438a86409683021c04591b896632cc44634b3f8e7205b48998732967b351c3048d50967717042c0857c96632cc496a4b3582da0d7a599c0d121192cc63888f2e965f33dc33e8d089657184c1f840eb80c603ac7d34b279f4a0fc258dc08b0112446258bcd8516273ff46dd4b0f8d46411a586c41d0b5a15da57ac24905e52bce798911500aa2b52578c64b1e4e1a42577c5ad0bd12bb62e581c303e12bae1ca874695d308342a84ae59536194454e4ae386ee26c2493c71b0e3e04fa0ccc199124d113e22780ff090e12f2570c2070bcd2b7680a807495b72e4473f8b6c95b32db432c8b728edf1dbc1c64a6181ee298256bc69f0bf61a4a56ac2c70592094a4c7c30f131d2b4e914864a959f3ddc132822706b92b361e7856f08692b2e00f904895870d241ae49158846245246dc1dd11b52b062c28576957b017455e4abf860e0c0c17d8e7c957b017c0318ce4957316042c6819081671cfc17a4047808e02ca55ac051223d15d62ba83909567126436448e18bf62382558c6e7258d13ee2c884fa955f1af485e4aad8c3628ea0f7c48303dd2aae244840695532aa4148828b04fe3922554caa904e20a0c73d4aa99cb609dc7294aa78cda1ce2552caa51d323b4c30e8edc954b2a9474786171d352a9630d86191da92a3e0828ef9005a038a4e2c48313892a366a88d491aa6120c10a89c58776203a4d6ca0b138a08ec4d64235846a08dc57648bb8cfa22ea545c0e30056099253cc03d14f12a1e1498fe0950700f47ec4a818f321f0a53fc491245529ee315826694f30a140374a6b8f3207c2534c0d501c212f2532c12502b52546243895094c7020c0408d6894c30c047be897e878f35346a383c71a95297e08183b694bb0bec18e4a5b86ca37b252cc69f034929560f08efa949703d48284a49844a0992522c48f0792102251dd0cf07e228c6007801504b128be35182f29457108c86645a18d6616843a24a298b5a4c842bb4a23a0f640348714a1988e6129250bc05904ad28562ac803502760d7a508c5fd07fa191a507c4c50a6a13aa504c587208d14a638b87110a51280e34e9046931326248964a0193361afc3484989872a26224ffc42b0aed27ee77582ac931f17cc4c7860c93e7016443749ef85fa4b3a4f6cb4f06da2bba292d0c3091214924f5c0f71f11273602e8f8e93730a647bb49b7820a01940f1901c936b11ec1df83ee93670484679499f820a176425549978d1a1b224c9c32504ad23ae4c988ea91e717ec47348eb914a265c47988eb1a4d265e4cb899e91ab2354452481d83122072442c483042a203a42cc85906e222124d0c68d085d265e2ce88a4932b19e436348d58b3a349a442c8a5110a265c4ca89a101be03742e088f311aa01a40338e05110a265c4ca8550932f265469388a511d7167444e4885932a1c3c45280df01ba17044cb873f133e26842ce859b11d615dc942888493431674479499f9a4e230a4cbc8c3114a349c2ce859b11d6160c82349958e46230c4c9c37110b11d3601e874d2149263e5d88231056e0bca4c5c6a306521bd24c4c30f0761243647382c70d05239e34f90e891ab13fc46a88e70a6624324bfc3011c2921562cb885491c31a6c47048258b0e20924bec69d1b5923962c088e492f7160c895409980be02624bbc303208511a602f926288cf11a439f846692eb0bfc3bd87c51c31203e30e8fa3247101c60388f35101e004c00190b6822b020408a496b84920d724b1c15b06960d7a4b0c1091f7925762a592c092af0924798494f8a964b824a4c6cd0de5250e07086c892830224046857c81f31c3c388812a816703e4059433f867e3ac41d48e3292770dd45ee493592c606c2494c63b0e31247626384ec922f121c25d491383aa06c2483c4d907a5)) (q (ReplayFast.packedGroup 6 0x2a0c27f8d5b0ebe1da440287f7060e357c82d86cf20021702664c03301ae100a522cc7108e611d423b8d551aa6356c28b8a44857b0bec16782bc998f13fc2838c3a998b07340e18d411a8a058c6208cce99871f6475f8eeb1aa632f630983f49973147c6ad4cb588ee3fa2659c1e30d1a2cee59d85c28f0b004c00a81570f0a0982008c7df0fc23cd47bf8157002209825f4c26d020a41845f44cab80962fa2433c7f30fde1e0c4334ca784da3c3403d8d470042327c1388d48993f18c48a98402993b019408180e2992b172c5bc4c8783820bfc4024c85852a0fc463fd0151fc10f1e33c83c698fb0bf41818d4d2022352a63cc48d0bb2170263bc10502f531866798d4298bf06fc628c1671a811abe07a81e7077e018c239808500ca1abc6a68a7b18be1fa43f98fab0382070c0df81bd1a9e356c6a08d4318a22f2c6264c51811211cc36786d51abe41dc8ae86790832154c77890bb25891abe07a8473213245a435781bf037a35046a181671ab241c43f98fa5136a13fc8a646af98a2356c84c91691aa2040c15480f503ce0efc0318473010a31841f887db1f4a1f9c3f98fab1aca104c2518a190aa6171436786af067a357c96283b298c31274205909908ce45a408182a90c263c3403d89d71a8e007c13882671a91314684c916901ea11cc2e584a30fe63e946284c5f9f4a26d462f8c4f989e356a62fcfa5136a13fc62f81bf189306f46244c5f94f611cc1df8fa507e2184c4da84ff01ea018c04288051f9e1e4c3de87e718be351c7868c5301aa035c2e283a9186e16ec6a4855304ee104424f831c98bf29ec031808508e603d440287bd077e3e941f8861307520a0c530831d1abe1b3c82d4a7b85f60bf41808d4b1a92357c11282a114f5315e3c98c53875207c2628c9b5189f141c2808d41189b059c6ac4c4b87e2186c6ae4c4180c6353407b8285007a01bc3af87d91882352417e8c0d1abe12642498d5b1aaa462c4da81cd039213fc624cd41229a350a620cd4d01ee0a1401e806f0ed21fdc3b387c50ebe1f6462086131886357c24c84931ab635544da8507188f14046a08c4582ca3562621cd4d050a03dc1808bff0daa468c18d82cf1a95310623880f71f3e35542498d5f0daa071e0e384a8987f141c8c94c3d807a432261dc15b1a8130e610e8d4722a226a6638801f006608a41138c39044a08c406b8101020a040c6a682f1044a352c1678d591aae35142e6803318e2100420185170c6217ac6ae8287135130e65ed840101ae01ea0cdd077033530de10e829904cd30d629d8d5698671f8c8374c3182c635041b48d490542058c6a083691a92040460e4c2f86d23522613c67922ae352a476d0051a922fac546459f81e201ba29dc39913260404032847500c614ec00783bf1aaa167c24980e30376075c0ea8d5b1a9e171c4768c271a99167e23a8d5f0c2e30bc2cf83f4985f07a46a686d10c2e30ba29dc53b1abe07a430b91550da23534617c7e10ff6429c13f828b18573524614d2cb1a8d14ee23a853b07de167e2818c068a77264c080806508ea3e943f9853b184e35342cf8c24984f040403291852056353c3e7c3671a8114ee3ef87cf0932356c28085c70e5614ea612c0f70dae12a22cfc5c722fa356a1ccc16f1ab1071e241880d1f3e0fd41cc8d550b3e071c6ad4c238c2e2cf48aa82330cc1307e14e8c1da48a01ea566c29500e91eee18382bf0f761aea1b0c33d066a1c5c16e8361058e08142488acc97cf2f9c6a74c1b877a2efc6a84c17870e352a60ac08324d5304e28885c084b30d946a78bfd100a09643af800507b9304604180851a963554243900c84df09ec13782791aba351c66785372076355a29bc2770daa03dc185861d090628ec60787c10fe614dc4bf4c0f8c3a120c7d287a907e2005491c4c0d81ee0c2c13c81ee92a311244a84c0381e6070c6014c0b83c6122c0328105201a41dc04689931aba1b9483a84bd0d3a1b22604c4491aa1301e0b18d4098071b4c30c827b14fe2ff604180811a962fee1c38d4294ff0bf403082590ef63ecc109821b0ffa0b346a586bb070e19e41c1892a8b47168c25449b3810a11cc039480786d23502401c36b1a811f560f381bf037a35046a1928913651ece6388740838f11d40e3880710063e943f783f113d60ee400a83bb086e1ecc6a841c78922023403481bb06021b5407b84750d7619e43ea83f11f4a1fcc25485c51ac6350c0e381bd038a353c6a28d4101c6082494847d598e20ee41dd8a071e4a35442c291808f67124404683010daa11d453f8a070ae619e46a18645037a07146a38d451a821ecc6a4861d04de1aec83482608f67019c0dd81e91aba1b5407b80e30202333c1478bfd0f6611165248d4a8733003c18086d501ee11d40318ff3077e0eec22241e9980607a4148897e83d30a4430b83010daa03dc23a806303d20fc43f08fa50ff61ff43f986611bb612a486e83991f5507a636a830101ee185c23a8063001e07a41fa8fa50fe63eac29bc4a907330e645fd41e9801e1b5418080f708ea018c0f487f31f5612a42cf83990e9107a61dd8d51002a001c00786d5060203dc601831b059a185c23a80630ec61ea4400806f04c2198c6678d49009a301c6a382cf1a96486433c8ddb0faa200c3be87ef095207a42cf85370ba1301e14c90289807185c18086d501ee) (q (ReplayFast.packedGroup 6 0x18ac29d8d5a8f1f07cc3c083931ba603dc15082991a8a35746a38c791abe0f0c6a582251d7e354c0318ddf1a9e1e3c16682cb0d1a3554042847b190d377e0dd81df03b6078c6a0811124ee356a0f9c3931ba606ec3af87930f7a307466780f7053a0a646a28d4d1a8e0ea407981f10b8a07cc7758d4b07870bec1678e0e83e7374c1c982a11aba0a746a680f71a8a0ea40798c791abe184c131863d0c76354c1e18d89063e29746a782cd1a96077c0ed81e30596490c6a08d431ab619e46aa850703e50f0e07080d50d9e1b5c1e14c79860231e260ec393183a357414f829b1a9a351c0778a78983b0e4c6e98c1d1a9a0a5c6d7cd47007a01d260ec0ef150d0e4e6d78c1d07253776318826687270e4c5eb8d40872709946a281d503a2089c11283929bab00f46a34c1d81aa30726d7c1df1b5e353a6e9c26d04ca007c06a807b1ba52f9e6a081df03c22f9a6e9cccf04ca08746ba41d783c2075c6e8cd411b9f2f5c6a24daf872a07641328a49044e0e4a182c50707e90456136823303aa35140ed81e31a86356c0408dcd199e037408a83051b5d373624282a1053a35746a683010da603cc1d492210f8a0c7208ac1e31ab612140ed8d43010206ec0708ccf01da037439d81151aa5372e16e83389b5f08746a34c798da60c725ebc1e71777054c0b840dd81c2035406e8307061a352c6a7920503be05c208ac081022a1dcc27f803f20b2354256ec06b0cc5168e185828108e21254244848f1ab6355c6aa80f10b4626ca3aec02f1326077c6388229044e087484a8d471b1a11c401e828d09fe1d446a9921717ad1d4630b8add07e90c160ea81e31a8a2eec6ad4155844a352c041821d1a8e098c6a08daf0a0e356c0f184ff0426184c036819b1abe120c18287511aaa05546ab9165021635146a682851f211d461128227081e15cc1c843059a8e35042838d5b042600ac012801f01c6122c2488d571aaa055403d8cce82ab0efc031803d1f3e1d743ed81550ea1066e1128d4b043a351c015802518f218f4182819b1aa531e61128d4b043a351c27f8033005600946e58d530a0e140c6ad8d59093241dc0f18a451b4231e40864daf844a352c10e8d4709fe00cc0158025060e357c6d790771ab6141c6a9863d1b97125c2044daf860e357c17d8d4d060a29126d6d0771ab536360ef815a979b264c06680bd0c9a042c8028811091a121c6a98d5f1aaa185c1df8bcd190a333a5e6c103053a01ec6ae804d00962cf46a3829d179935f68cf8d758512351a30ac1072055086623a803d0b3e1da43fb875f0fb203c410c8d5f0da2185c2548e131f3e3554248859d1ab5086601e859f0ed21fdc3af87d9092612646aa8d5b1f3e26d428085070a0a18546ac8d410432363c0b28d448433035c01e859f0eca1e643b087570d9e193c0b28d4515da0e8419d8703059a08641204aed81e22bb2620c26d093a0a8414f829b0c56333c6a68db31a8e00f46ba8d530b3e1d943cc86cb188212646a28d5b038635ee1d490129aeb00f4315849d092e16f46ba8d510cf2167c3af8fb90fca455c6a592c71aaa2f4423983bd082535e636886d51aba0a7c6a64d75892e1b1a611cd510776308a6b5c29d054235340f48d5c9ad335742e58c249a4f09c41418d491a3b3534675c103183d33961df83f0986b1e7c3e14c31a0c2351a07bc16301ed301e6ae86639326038a07bc0f71a8114ee3a18d5e81ef301c07b823386ce353a07bc101186201ec0ea810100ca09b414e82a11a9a35744c980f701c6354c119848d186908ce4c980651abe14ec30b86d31aae430c0b784871ab635646aa872b0a0226d4119866298630754032801b009601346a88c3104da0a741508d4d1aba03dc6a983bb0a76355c4b08d5f0da6308a618cce518623572672c04d00960e666a38b3d179903de032810103aa264c07184891aae125c6af86d1092a356c238864d19ca353437c829101ee0e6439585c709521fcc4008665214e184c61b8b3d078201341f384050a7a2e5a672c065020207544c980e3092e122432683ad053a4a5c37992bc99a344946aa42f185e20b3c4d34cb99326186c30c8d53207a357a603cd4906d2301a604cc0909793126041821b24ce48fc6a3826d04f2418466746618daa48da1e1c4bf1aad0c16041863d1aa6018c3158d5d01ca035c06a80d1060a333c0828101193a355c6a28d4d08ea1b5c17d82cf050e3ecc18d87c70fee317c5e58d58860b085c118863d1aa618ac6ae861301ca035c01e828d00de43243af87610ece35547dc83050eae1f146a682fb059e455c120831b0cf22cf436b83c31aae112421743058216355c182847508f2354c31e8d5e860b041c6a2810b1aae039406b80d5007a184c0418c710cc2354c709859f09fe1d943cc8c4901920c141838d4f1abe18d431d85691a82141c6ad88870b820e84812456982b6048c2b44c4980ba3e4462488048cc3041c6a2810b1aae039406b803d00ba020c31e8d5f060e3e44402859f1a82070c65c861304621d7c3b38f850ff633346a4863d0c62357c6ae828d0da2198482c8b3c999b085c181827304c133260858d5708e611d423b84791aaa354c6ad8d5f0792147c47e4a458216355c1b48d49199229141354cc986d235246668d53199209aa666c1071a8a040c66781bf010601740858d5701ca035c06a80710a0e) (ReplayFast.packedGroup 6 0x946a0815b242e0ffc392919b1e523dbc4668d4b1a8e35244098ccf17923332012c47901ea184c019805f004a0da46a482250c62352c6ae8083060e1b443bd88050ffa1fbc35d86790cfa35542479045085d00960158025039a06fc0e58d5b1a8a353c24a9184982711e4241847f1aae354c6aa808d10210e9601e826d01ea01b406e829f1aba264c719806f200a1d94083832d0f3237446a280f501ba1c146a781c1074a2bb471181f11ab635642e28c129c67125c10c8d529c6311e41868faa9c3303d48494e1584f24a4a707c2dd1ae9313e07b8d451ab2173424e8c1f1a9a165c0e185eb08ee03d462791250c2618f46a488a724cd313e24e84971aaa313c6a4863d08060f04233916916b9313e042847701ea018417e92672316184c3f78403078245a42514c1f892e037464e801b1326204c6ae4be99326357229dcd49042a354c91c87af0fc636a46278d4905e2355c29d8a8d81ea35246a9821524721ebc3fb80f71a8a2a345e586d50da2353484c8d5c938b042c15480dd00ca2ccc7de8d5f2132354481d8d47183e352410a89c51022354a4e2cbe91389307e0858c1e9c0b03b47ec4de981ee333c6a4827d0d520fb43248d490c2603dc66784831afa48ec7c98de19a8e075c6a54d7d8f5e3e143f1875f07e2001c03a477785520a74324475d81ea120c031830701061ddc0e781cd0392070c6a78d411a8635143ca80890c2a1d743098d7d04da07bc6a4829f052e2f1e6ae82191a8d1d7608380f509062f1c6be826d03de352414f8d5d0eba09aa6bec10701ea0cf40b286cf1ab214042e3900707e92f1e30b861d1aba352414f82688eef03d42418063060e020c402875f178e1ddc30e8d49233e351c01e8d7d00dd1dde04183070906018c07a8776978f018c07a877d0fc620143af8613178d2a0e07a806301ee42646a28d5103863ea23cac3a101ea0eb46a281c30f2a2bb2160c29f06720b3424882bf1aaa3e7c3ed8faf1506352c183867d05812a0e2488d551f3e1f8c3b480f505ba2a0c6a34d919a96084c40fc307103d0afe07a80dd0c2636446678de11a920a7c8cf91a32416099c19c8d471a9612642488213059a00f46af8d55060e19f415f87b50ec60a240374de18c2618746efd05b1abd364606e80f70552351459986af1aaa124464e450d81ee35143578d550922023406e850d1a9a040c80286e71a9218746af450d8c261434603cc0718170a0c6a34c07a32a09dc6a4450d81ee351462f86130a1a351c0b39195133f30bc6a0450d94f61b3c30980f71a8a1abc6aa847501ea018c032899f0a1a352c5478d5f0c3a352415091a2951f1a34916499f892202344bac0dd01c5143604182cf1f650bc6082848b00ca037460381050916019406e82f11a9a0aa459980e285e340ec6a38105091601146a982f11eea09b41508d490a1a03dc6a2821500ca037491c87a90f820f0e1e18895a01a352a3ebc46907dd0bc6022830f2076351c082848b00ca037414187d7201a0a841788d4a8faf3524546850d9abe302c3e1404581ee019406e84951b220f041e480451aba0444286899f02e9044601088131a9a29ec07b8d4501e60f246aa80850782354401880dd1aae119c5e88473022235642e684a3112a1fbc40281bf1a82054e28f815a822329ec07b8d4501e6452c62f86290c62357c6a486d500c220141d482771f6901166c883c91aaa02141e08d51077200b424a80f71a8a03740a98d5708ce2f44239804518be327444a8d5701ea19340328d4d0dae0a444ba8b6513ae353c37c807920ed01166ab80f50c9a03dc6a28d590b9a2d7425187f30fae01146a38f0f1a9a1b5c5b281110bd9054e24a806501ba054c6a0899f8a3e2a3a0a9cd91078203741e481530a1b125428685d9133e16ec78086a10b0a11b26c8c49501ee35143d0840109fe143428f8d591a8236446a4863d0c62357c6ae89931bc6377c6f08d569bbf11e46ef4de381ba0c046e94de19aba264c06e81052009377e0df805f01ea173436888670951374e64e8d4c9b231254200851f100d321627f8400822b14546a040f581e203d408a4c51843e0b741654c1d84fa48f25f3c6130d952f5e7878d4682a703dc0a981748a7735640b38806872712041c98d5281bb037429d8d4081bb03746a481df0f870d946a7453b81ba30ba1c9c48508fa07ce6af8d5507924a720ebc2dd1b2106ee37484be82231cfc37d40dd872606ec0f98d4d053a333c08881d700ba30746a78d5b0eca1d8c3cc853b1a8a03b41d281f117ae2bb42e28d411aae07646a180810f1e1ba46af80dd090a3eaa3c7c0e101aa12fa29dc1d30f9d07ce29d819b81e603bc08acd4501ee333a088c1f30f020e4c0dd81df03b6377c6a081111aa604540ab8d5f033604da29dc53b07520e8c6a281d51a9d14ee0f98781037614ec3e087c30ec61e6460e8ccf01ee35140f88be70f1e354a5f3cddf1a9e31445f38d5a98a307843e74be781ee35142e48d5906ce31423c7c3930f1e18f46af811517cd1e3e070826b0066100a29dc30f0726374c3c7853b1aa632146a382b50c623bac6a582fb1fc9321610e829b026e357463c8d5e8a771e3c6678c1d0ec601740f987810726374c0dd8ddf1a9e0bfc18b853b05364a3c6ae861303ae356c2408fab001e321229dc30f0726351c15a82cf06ce352c6a08eeb03c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18860918125082a00a463880c71a922c4c6ae86210d961b9c13b8d4c882b031c6a480610242350c04080c3021e11c44fe84150fda354c5c58c3c8fdb105413680c71a9227f458b8d4b08e2035c03081211a8602040618495091e125c6ad8d551abe07242ab877d0fda361c60d8bc984fa333a20ac0c71a9227f458b8d4b08e201840908d430102030c5e48d53092a123c24b8d5b1aaa357c0e485570cfa1df43f684149793031c6a489fd162e352c23880610242350c04080c3021e2f2461ecd5f0932124c6ad8d5517d707240678f8d1b752f2610d84710242350c06192390c3a1ebc60a87e303922f246ad83bf179b12446aa49fd818e35240908d43024a03d44668d571abe122424584871aa6356c2bf8d550c3a155c5c589fd199e03bc0768d4d1a8a37a45c449fd9a8603d46ab84871aaa122c6ad85570912357c07b8d4501e635344fe89c50c9127f607b8d4501e635346a480f51aae12246a9861d13fa0a8c29d8d46971709bc6a6827d17d6333a58bc471018e35240908d4301862c5c0e481bd1ab6351424c849501ee357c6a98ccf0c3a307258bc47101ae1e446a780c71a9201840908d430102030c63880cf0ef63eac7c68f7f0ffa3e9458b8d5f1716123c24884871aa6356c6ab861d179200541dd92391aa209b41378d4d179a19e46ed86bb1aba1b3c84c833d0f2a333a5e6c10f006200bc16581830aa610cc35292ee979311c41f84b8b8242350c04080c308e2031c6a48061019e3e3458b8d5f1f563e940878d551b76356c24a8d530c3a339220ac4710062007420c8415077a10dc1f28d50962f043c24c84930d152c4e06e827b0502353464e8cce925310d421785850af12336011802901ba039407a87ff81c612346ab479182420e54091838c8eef048c0908031090a11e42418d5b1aae354c79d8ef88adf120c1368d6b199e2ffc14f87550c2e3572063c125024600bc638826b018e354c26ac6370c7e1c62063cc71024a048c017826b09b6357c30982650242350c06183ed018e0fa466787770ade07246ad8491091635546ab84d517fd1dde241810f01ea355c243848b1aaa356c1df8b1307e115be63884db07d2333c6af848304da184c040875487d3357c241806307da09b404080f70eee0a846a28d4d1aba06f41d480f30ef61f1463c40c798e20494091802f04d6136c6af8265004600a406e80e3018e333c6b581051aad031e014802301ba038c0728c71024a048c017826b09b6357c241826504da184c0908d430102030c0638754861b0a6c6a340c78052008c06e80e3039206f46ad8d4522ca45fc5ff40c3805e31c4061830d1abe09ac0638d410246049426d40c78052008c06e80c7061a357c01780c304d61b0c071826507d2354c064810f0ade01e43c6c0dd24f2055c6ad84ff0a0617046ac85db177515be06e80c7061a357c01780c304d61b0c30983e91aa60334018801d0f0e1f8c1f8830507ea0efc1dd8d5b09fe35546a885c30ade15cc51583e48f13355c08581051a9a2a1c667430d87d2030c05e802f0d520c046a6830d1aaa13566a9826b04ca4b2c309826d0eee351c61e8cce861b0c046a683071a960c346a786a907d2354c06380c3005200bc06e826b04ca4b2c1368777053e351c6678d5d24862f341cf838701f2355c196821921290fa606184d51abe0c341f48d4e89ab00bc09b43e98052008c06e83e91aaa123c06380c3006200740178c71060e0c046f18d4b1a9a1a3c8c2826b0c7e33042b4817087d3102c06380c3006200740118029005e0374638826b04ca04dc2fd90bd0c6218fc1368d5f0d3a35741808d4d12b22f8c40892cb053a1c646ab8d47199e135401e8bcf07d23542063c0c3021e008c014802f01ba031c6af830d060e0c046a78d4b1a9a48641c382dd1a86351c132826d053e0c8c14e8d5d01c6333c5e6803d1aae08642cf8d530ebe125424787890d17356c6dd8d54818f030c017826b018e125c6a984931aaa0efc24c8d5b018603340878031003a008c0148c710c260fc43ed878b12b236ec26d81291a85031e0148023018600c400e8c7112b2031c36684db8c6a24a2063c0310186043c06e812509be04a426d8d41086a350c6aa86cd0c2618f46a98b170b86356a061c023005200bc06e8d4906160bf41818d5f1a9a352c06180c70596402c36440c79a920c0c6a583091a9e0e1c0188029004600744ac80c30616357c01780dd18e21a2c0638d5b0ea6136c660852102551d4e65984df0b85031e6a483031a960c2c6af868d1aaa19e41848d4f070e350c17e8d4d0052030c01191851a8a1fbc6ab80cd0192043c01885cb0aae36ec3c887ed0ffe10642d483bf09fe23f46a940c39a920c2c6af84931aaa125c6a983bf0932356c01187ef1aae0c0c6a582fd1a9a0c246a780cd018e030c0878031003a00a44ac83871a86155c6dd878d0f223e943f684191aca19e46a892bb1a8e08543a9803d199e426462547ef8616357c06e848d18f91d6e38686908b4713fc2e38d590a2a26d46a94229a58e352a113c5a318e2145c6ad822704522f6c6ac82250066007c2018d5f1a960c1c04180f501ae123c6aa86990cfa169c66782a100f5169e2e3847900ba2e5485692bf171612a42d3875a8b4700cc20241cb8c320c2c14082610f5e1fdc2d140258bfe184c3548033005e007c06e8c7101ea) (ReplayFast.packedGroup 6 0x2fc05e80e501ba264c7de8811203e033c6af8d531ab61f8430b8f7f00220a543a88005007a098461540118a023112001c9930336353407a8d5701ba20446a98d410006141c6ad901f00d230ba001cd411326066c6a680f51aae03744088d53017e02ec05e80031ab6407c24580691a922c4c30d878500220fc2001cd411326066c6a680f51aae03744088d53017e000c067830500d2186c6a440038fbe1f8c79a876924f2000c56640cf81ba039407a8d571326066c6a68fbd1abe20440718d53090e45541df8d54818f0eb47a640c39f721aa406e80c71a9619f40618d530c6248c46a391571a9a0a7c133802b044e20446ab40c788fe3bac3ec86130c6233946a940c3872a0efc3f287d91f7211fc3ee867d0186455c6a391950c264c5c1fb40c388fe0efc3ec8d4d16560a7c33e8fb904ce084c161402982163ef2011c0010056006c016808d132635546ae847b1aa618a4919400181ba00a40118031019e354c07c8d43000211c4240847b08ea356c6aa8d570ae610b40748d628003031c6a08c2f01f2350c0948127005e31c41f480010306043c6ad8121019e354c0638d41005e030c66780711a8a136c30983f50fc61da42b2c26504da3f8226dc0c3199e033c6a98023005200bc133826d17fe467c14f8bc722fd00060c180f91a8604a4093802f18e2000466780c307d3357c26d826a8187033c6a9802f1ad60992000c0cf1aa6031c6a085031ab213fc0c1810f1ab6048407c8d43018600bc00083e9037e35142ed818f0b7110d624c8da08003043c6ad80f91a8600c406e8085000235547ec84910ae610b43b485bb086e1fdc80143e980be1df43b987e3000e09ac309880c8307043c6ad812101f2350c0678d53018e350402f80c30062008c014802f01ba355c861848b1a8a038c0df8105199e060c27f85031ab217642dd85530ae6355404283bf1f9e1dcc3f3803f007a10446a88d47086e19120c1c0cf1aa6030c0fe4121804600a406e80e501ea038c2458d56821f03e46a18129024e033c6a980c71a8200bc63885070aca3524135826509b609b46af810f03363534965829f053a351c6ae8ccf007a1d42087c0f91a8604841c38d4b0106031c6a081cd019e354c28380c3021e3e520bec61d04de04ae8678a3107ed03e60638d4101f230ba092cf9f1aa903e607c802f04d503e60178265025635340be8125018e35040e28081019e354c02f80c30306357c07c83e909060a6c66788051a8e1d7c53c41838306355c0be8125018e35040e280cf1aa6043c011802901ba18ac2468d5d01c61e24082875f0f021e320c1c26d025635340be8121024a184c0638d41038a02040678d5300be030c23a856f0ef61df46af87c50fc618ac6ae86d7060a0c746ad83a1110d04ae0be8125018e35040e28081019e354c061802f0256355c13292cb0ade0a746a38d5f074a333a095c17d0242049404080cf1aa6031c6a080c3004600a406e810b20f2038c6ad84710e75049606780c7005e066c4668d4d01f20a7c13241218242353a07cc0f916861904389812a819f031c6a0805f086a31c409285651a9218546a181c501860204319877b0ffa3f3c3c586311aba18f46af863f0c6e184c0878031003a008c014802f01ba2f8c4ac8cc109aa137c0c186bb019e19e479c85c30d1518ce011802901ba039407a80e30c4312246ab4615824e04a426a4565818e201a21ac435199e11c4011802901ba038c08280451aae11dc6ad4435886a0494017826d01ba09946a4828104f235746a686291826357a21ac435017e3f8221ac03108e2043c06580c71a821d7c3c08c8502ad105636786d51bbd04960638d41005e09ac6174121818e1f3a067c495091e356c2ab8d54818f04846a18031082a1fb46a980c70392414c6ad40c78052008c06e841501c6033c6a291650aca357c30a8d4d0daa11e431080e50f22353c0638d490242350c040812514fd033e2b28d5f0eee033a092c7ed1aa610540189062819f04846a181bd082a1fb46a9803120c6031c6a480610242350c04080c30052008c06e841501c603943bd87fd019e3e343f68d530c6635542b28d5f0c420494091810f006231c460a8d4b0306154c21a86790d1e1aec38c8be30a46357431684088fdb15946af86210052008c06e841501c603940638d490242350c061861d09061fb46a281bd14751fb607280f703de333a319c5651abe11fc014802301ba105407180e5018e352403081211a86020409180c3021e18cc6a987ed1e762fac6ad47ed8aca357c23f840b0052008c06e841501c603940638d490242350c09280c3021e1fb459d8d5a8c6715946af80c71a9218744fe4565824204940918c710aca18cc5a987188ea71e9c7d782c28c67105431986cb0d9e037409081230f22353c2b28b171aaa1884014802301c603946a180c3021e0e441cf83a11e8e353418e87bf0f1636ec6ad85210ea518ce6388121024604942b28b171aaa184c31989fd1aa52c5e34683908acb10540928123024200c463886cd0d92184c3198d5313fa3554494843524a615943a049fd8c4200a401180dd082a038c07280c71a9204846a180c308f628ec0de8d4501ee48f466747ed80c202045f54621805210540638d49024a048c0188c71162635743108f331aa5188601480dd082a031c6a486211abe09bc6a68c9d1791)) (q (ReplayFast.packedGroup 6 0x2c0078d4b02ae0fdc34687830c261b1c3cb850d1af6356a137c475037e140c2ec800f176d07b61e18d4d14f601346ab80f501ee35141148d41037e017c23c86d50b9a354c0f68d591796140c43341ed9aa601346ab81ed1a9209bc28b85368b9b01346ab84790786353453d80f501ee35141148d41037e017c1d480451ab6172c319879b0f261f14402897f010609dc6a58a491a910f0e07b8b330452350408183c31abe3c3c03d8d47004205d42e68d53193e30ba2e6c04d1aae0fb40f68d270a750f0e0268d5701ee351406e8c1f0bc6354c3578d54809b18fc1148d41009a0f0c150c2a1185d0f0e114810500f6008464f899e809b29ec0cd864d0176357c1148d4101ee35141788d5b090a06fc6a986150a0e007c02684691aa22f841dd8d4907ee0a843098266845331341148d57020a0bc46ad85cd2076351c07b8d4500ca03742e48645091227146a682830c661e6c3e283c28c8b03dc6a285db0452355c1788d5b0b92193405d8d5f090a173427f8d530c2a01346a8906f0fbe1e64319863f938a3532319c19b18a5185632680bb1abe40ec6a3810500f609b4150853a8b9b03dc6a281c3070b0bc46ad42298bb603dc6a28c710452070c0e081bd1ab6353c6a1851f0a42354c3578d5509221f542b9842d070a4872114c5db01ba08a46a682a92132040c59985cd0bc618546af8d5b0922147c4768bd68b9b03dc6a28d550d5e17346a946158b2e08a46a680f705522ccc2b7849d0bb603742f18d5f0c2a145440983c90bd6327c4ef8cab1a91185623b85970452353484c8d510ade03d424e85db09fe03dc6a983bb07de3e943f984a90d621ad454181670bd6229a2f1c4931939176e00080dd02b517366aa849d0452353415490990206119c8b48ca713ad08a62b780f701ea127400080dd0452354c0b380451ab617ac23b815b01ee351463883a903e21e4c53d830f0a46146c2e6880500c2352415092288b9b020c04088831a96350c1c383ae8adf03dc6a285cd189908a60b380f71a8a1abc6aa847500c629ec07a8d590b9a0ea42b781f11a921e5c3cd879304ee303c3e2880514760c746af80830c261b3c11445d9837e140c3eb456f81ee35141d4830f054215bc14189b91a8d15be1db89c683db35ac07b8d450d5e35541f681ed1f4a33ac6a685d91aa215bc3099153180e14da2ecc065000201345df886f01ae087460585368adf11d481f41ed81ee35143578d551a3a1e5c07b8d4502ce35040df847500c603d400083010752314c7d581ed0b9602040c98c611ab514de6a9856f0a6e35222b7c1e91aba03dc6a286af1aaa023436a830100ca11d403180f501ba35ac2b787c502ce35040df83a90ef6210465088328adf03dc2b745b981ee351423a8493093235546ad86af1ad1145e6a985171a9115be6a283a912fd145e17e806301ea11c400080dd0a6e357c24984991aaa356c04283bf0a2e3eac7d28cc707dd145e0e181cd1a8a350407b8011199e31fc4da4225861e357c24c8d5b0426018c07a8471043a08946a38d4b059e3314446450b9a9a1b5c0cd8497091e357c6aa826b043a08946a38d4b050e458a204c05d010a0c042388661139a45a401b83c11e5502f60948d5b08ee03d4638919f1a8e00f405e8497091e357c6aa84091aba0a34368806f179e1da46a887f7078212a42e38d59080a142c2898f6f04d5102614f82271bb902f603680dd017904a606e8495025201b405ec501017a2fa2094c49518e2353409484090a2e09aa094c033025209b413341298782354401f83c91aaa125407a812900dd140606e806d20090e9614a82891aba351c315919e80db467c6a3803d020e35140858d5700da039400082691dd609b41d28d4b00de357c52287691af235043fb8d8f09b738ac6ad442f870e353a20ac213057a352a1f4cd4701ae35341f486c7258e309a1f4cd4d1a8e039406b86cf094a10dc2178a8f184d0f1e01e80e51c0a01bc6a28285020e35321c9c00101ba13fc2818c3a860b09e40cd902284b30f040cd8c250952357436a929d1abd060e6a8803f04f210545e78cd082531da43fb875f0fca11cc2de8d5122d200fc5e783bd13d6104c36789951abd049e01e8301033607bc0378d490ebe01a47dc80dd22ae225205fc62b241502ee05d8d4d093a357405f91651a8a0414667848d0dca04a46a483691a82049c17e828f00ba066c00080dd1c56056c6ad85470726070c12c86130cdd049e05f849d22ca31da05fcd4d0dca123406e80bf1322038c0458d4b024e3524094c62b0d95049e13b819b0dca12340948f85024e1d7c1d48d4501ee043a094cbe71f25049e13b82fd03361ea47c287c10ebe0c5c1678d472076043e7f08cce81f30f0494e40bf8dca123425f84bd1a9a03742ec85e31ab635141c981c30752043c6a480f90c26048436380bf01c504860338806821f35340cd80dd00d218ac905900d05361b1c13683c681f3066c06e806105fa09dc62482591a96333c045806501c502ee6ae86e5091a042c05d8613138a18ac3148ccf1a92354c25e827d01f235442248d5508f60efc1f88d7d0fc63e4c3b48d4b00ea075c6ea40f9807e0eec06e827d06d201d46a0875f00ce1f64014802307e1033e25e858b097d02fe45f85490cdd02f614f920a8177357424686e50d95001603380ed1a8a066c6a680f51aae) (q (ReplayFast.packedGroup 6 0x3c02f8d4d037a1b04071405f80c2003c0a986130222354c0228d5f009a35744c9806501ba11d407184930b7235543f983bf164d003e0268d5d020635341488153008a357c0ab8d490c7618d40268d5d020635340828d570222354c23a861301ba31c40078d410ade30943f98fa507ea13fc2b4400f82a6055c6a481051aae040c6a680e50c2604446a9805f009a357407b8d45001e0bec222400f837e11d403181ed0fb2201400783f083db1b5c7ef41578222354c0268d5d020a355c23a81031a9a039406b81530c26264c07b8d4516260bf4109815682a704446a9804d1aba264c07b8d4502a6352430d81ed01ae03940818105162635346ab815705fa11d4109c56f04b628ea0f6c1111aa601346ae81531a92186c0228d5f132603dc6a2806501ba07b41098d4d0052178c6ab80e31aaa11d424c83bf1ab60fc47858d8e8427352408880451abe01346ae899300ca037413d80e3091a145c6ab41ed8222354c0268d5d02a6352430d80451abe264c03280dd0d9e06f46a686d70ffd06f60888d53008a357c02f804d1aba264c07b8d4500ca037401485e3067a355c0718d55074203d423a8499077e356c1f881c30b9629ac3ef415380be09a2088c05f0222054c0f68d47037a35244d48266837b01346ae80451abe307c6a68111020a355c36b81ed1a8e0a1c07b8d45037a1fd43e28d891a9e066c17e831d07421c120f6c153009a35740228d5f183e353408881051aae1b5c61b8d4905fa09ec0de87f50f8a07b20dec153009a35740228d5f183e353408881051aae1b5c0cd8497037a100a0a9c04d1aba01146af8c1f1a9a04440828d570dae066c4c980650002184c31e8d4905fa09ec0a987c10f8e1ea43fb8261042608546a3804b006a06f61e083c91aa228646aa4153808a357c60f8d4d009a357431e8d4904f60bf408881051aae1b5c0f64111808a357c24b804d1aba264c032897481930b3c18d4045808a01866ab805f1eea04140268d5d20c20e62022c0451aa601346ae81e91a9a040c368805f1e1e2efc6a3828b1845011602f804d1aba011406b8489091e355c6aa80611a9a3c3c5df846722d22cf45af4061808a123c6aa808501ee351424a8d5b038612246ab85cb009a357436880f508e2035c354805f061e0c0437c8061107e129c5df916880c3035c02f804d1aba0a1c618404580be01146a48c3900be0992022c0451ab62f94242804d1aba264c07b8d4501ba300c6e9405f809a35744c980dd00be353403080f51aae2044136805f1a9a0a8c6a3829d01ba01346ae899300ca018407a8d57005214ec6af406180be353414e8d49020601346ae899301ee3514032800101ba3274238806101921fbc18583090606355c6af8d4f1a96307c2f184991972354c6aa8d5b077e172c1f887df0ff2331c2d4855717f501860268d5d1326037402f8d4d193a11c414e8d4904da03dc6a280611abe307c24c8d531ab6186c0e18a3a80c301346ae899301ba017c6a68c9d08e20a746a480610546351c13680f71a8a186491d87a902223eac0e18d5b0916317c24a8d57151a3562088cd5d1a921864354808511663554247864880bf01346ae899300ca037402f8d57020a3eb402f8d57020a01346ae899300ca03740a9811100be355c136804d1aba03dc6a286d306020bc46ad81c303da2a0431941118b8a04420a9cfbd1abd04466a981111a82017c6ab810504da01346ae899300ca03740de8153010a3e5c6aa41bd89020e120a9c0f71a8a054c6a783a705fe018c082819b009a357464387bd03da31e436789211abd054e0318105033601346ae899301ee351403280dd182241946af86d30602120c0f687bf0f7a1f9c40281c3037a356c6a18a550916358c2a9900d1aaa1f746a541118466017c6ab8c2f01ba01940828c1104da01346ae899301ee35144db80e31ab612346e68d5e80bf066c136804d1aba264c07b8d4500ca017c6a483a902a635040df81111aa607a41b382291abe353c2e580791b5904460268d5d0dae066c07b8d45022207c43cd87c514ba31e46a58ebf1abd044607b8d450b960442114c47503e21e7461241538ade03dc6a2805f1a920ea414c8d47009a357436b819b04da059c6ac872b02a6354c5e587f30fea1f3440087c50702199411d831e82a7127407b8d45008a356c2f584770386313c45388a314c2357a02fc04d1aba1b5c13680f71a8a000406e82fd00be35042b781571aa607b43e387f71b1e054c6ad41ed833603dc5fc415785fa11d430d8c250fe63e943d4905c80bf0bf40cd826d009a357407b8d45037e017c6a984751559017e02f80f71a8a06fc17e8061009a357436b819b196a04460228d5a80bf02046a180831a960dac217404d84523504150804d1aae03d407b8d45045235040df805f0786353453d81ed1abe055c6a98629253a44940888d551ab6462c2e58c5682af07b46af804d1aae03dc6a286af1aaa124c1148d41000203740ab84ff0a0e356c13780811a8633cc2b990bb0b7509be1e18d4d14f608a46a0805f01ee35140df804d1aae03d423a88050f26055c2838d5b09fe07b46af86af1aaa124c06e8c530b8a17020abc0f71a8a08a46a0804d1aae03d41e18d4d14f611d40df8bb70786353453d82291a8201346ab847501ee35140df80f508d209bc6ac81ed1abe1abc6aa84930106) (ReplayFast.packedGroup 6 0x12a46aa84911ab6172c2838c471a89045e0078ccf022e35249658d74822f003c5e44061800600146a9804d1aba003c6678061022e0ce4376910b051209446a34117801e333c3d982eb1ae903de3dd8d5b0cfa2f32030c003000a354c0268d5d001e333c63880611aae03dc84584931aaa3e7c3f187690b3e00f48438d4681ef11c46a9800f199e00140308d5701ea1d3c85c8003009a31c46af92391a9203dc6aa84911ab61d746a5922f0e8104463cc8aec81ef11c46a98005001e333c0308d5701ea42e43a78d5f247235240018d5d18e2102c24d82c10dda1d02030c003000a013423880df01b635740078ccf01ba02ec378901f090e357c19c8d5b1aaa018401e8d4705d6411c33b4061859a1bc40088d4900c2351c0eb8d4b0cfa2022008c0110ebe3ee407b4011877e00441fb87db1f5e03de1328a491b2100460078ccf0a0e350400883dd1a890186166923b042a1e9c7d78677103e411c1708d4a809b037c06d8d5d001e333c06e826d054a0a7c6a38d49007a01346af923b0f5e3e143f1875f07ba35142cf8d57203e121c6ad8d551b0a311c8c7404d801e333c01e800101ba02ec24c8d571ab6331c7094005800635740078ccf000203740028d4901ee09b41528d47007a01340308d530c3a04446af80bb0dce42bc6ab82bf0b3e356c3af87d9022e124c6aa8cc71369045e30e8d5f0c2631c486986c680c3000c6ae861300c2355c3788489155612fc2a1866e80c301340078ccf0006357407b82a51a8e00f413680051a92184c0308471092a123c24b8d5b1aaa357c18581171aa20f04202808501ea003c667859f139a1d7c0e687d91a82146c2d1851509ee2f047174117893a2f445e783bd0b3e1aac3af87e50825018630980dd0051013600180051a92184c06e8061009a355c0888d530052003c667805d08e2125424784971ab635546af808506161e543e14111800600146a480f7009a355c19783a1001e333c6ae82a51a8e00f413682bf0b3e356c3b2879906ca2bb4022c0451a9d018639f800f199e000c6ae80f7054a351c01e826d000a35240888471009a355c07a815306760b3417b82b70242354c30e82bf1abe167c0308d5b09261d7c3b08d550fb21f943ab8085077e26d411f874d0a0a141c1a981171762155c20c41219aae03d4238800f199e00f424a848f092e356c6af830b02ae04846ac4157807a171c0308e2f17a24942090c48f1aaa021424a8d5b08e2003c667805d0241054e07a8471001e333c1528d47007a09b4309805d0d9e1b9c6af830b0c3a354c89284951aaa356c0428152822300146a486130006357406e81110dce357c014861d1aa5044639f80031aba03dc15280dd0222354c035900d205904460888d570e7e003c66780031aba03dc1528d47007a09b40028d490c26037430e82bf1abe167c6ad90af0ebe0bdc3ec900d1562019c6aa8d410a0e26d2088c0031aba1bc406740f7800a352430980031aba03dc7e88d5f0c3a354c89281111aae1bc46d28f0309120cdc06790b28223000c6ae80f71fa2357c0028d490c3a354c30991251aaa11fc042806b0616003c667805d01ba03d4088900d066a0cf424a82dd0d9e356c6a38273007a054e08a8d5902433e3c0e181cd1a8a05946a041158b8e42442cf411181ea000c6ae80f71fa2357c0028d490c3a354c30991251aaa11fc042830b001e333c6a5821b0cfa04446a883c10b7a10143d088731ab64a5c1668695103e169c3dc8d5924420452088c47f077a41543f840f7800a352430980031aba03dc37386f11abe355c185861d1aa60374609800f199e01740149125092a35546ad80850f2a2f9207bc0030c2619c46ae406184e6085401e859f04821e8c3b3402980d600a4071404d8c26037405d8d5f0c3a354c2448811005300b420140058c26000c6ae829f000a405c6ab40058c26000c6ae829f2346352c06e80051abe482c0268d53001e333c312875d1ab60afc24890571aaa19f40078ccf233e351c14f828913c9001614f86e721162ef434f86c48007003c66780dd1326000c3098061000a35240348501233e351c0268d530c2e357c0148110809b003c66780bd0c410016001899301ba186430d8d5f1632354a001c00300d204846a44003801e333c14a804d1abe264c06e8003000a3522012cfed1f25000e001804d1abe264c0078ccf01ba40140128d5301ee355c2438d55077e45543f18769259636ba07bc0f502a630a2012c4711326000406e8811092a123c1fd8d571ab6355407b8037004a3caa07bc085001e333c4c980dd1022355c36880f500ba31c42cf8bcf0ed21d8c6a887f71b1e12a42528d450b8e10dc1f18d5909e213540b28d41039a273471883071a9e0e0c6a540039326003c66780dd01ee3524280919f1a8e000c0a98d53102202f46ab4153801e333c01e90c91aaa121c088c2191aad03de0268d5f13260374002c0e30616264c0078ccf01ba11c4001923d1aa6204424a848f1aae356c6aa86d11366072c0e481cf0436350c60b8d4e8007003c6678005000501364c980dd009a038a030c00f199e0a041468d49233e351a026c0dd132600a46ab800f199e124c6aa84971aa63e7c3f1876901ea01346a4805f074a01ba02fc00f199e00f4614404d801e333c1408fe0808b0eb46a2400f81ba01940268d5d132601146af81530c26)))) (q (q (ReplayFast.packedGroup 6 0x9e43098f031fea3542039c023000600146a482fd001e333c13c819b00e5018602f8d530912037456e401180be354c244806b001e333c00180051a9209e406e900d1a96449430980111f2635447c2803f0ebe3852011c0610046355a030c0771ab600146a480bf1006353c02f8d5300d611e42398d5f1aaa023483b402381ba017c6a9806b0046357c23f8060804701dc6ad80051a9202fc4018d4f00be354c035802320ed01de02f8d5300d6037403b40bf80be354c035800101ba056c28f8d5b00ef11dc23e8d5700c33e646aa405f8002037402f80cb00c201dc27f815a80bf00146a4805f1aae02f400182fd001e333c13c819b247902f630e80bc80ef018403380bf08f601dc6aa40bf80be355c00180051a920bf40078ccf04f2066c095817d017b186c05d8d5e80ef017c6ab80dd1f310186002899e80bf0fb400180051a920bf40078ccf04f2066c06e8c0d0a2e11d46af923d0c26186c6ae80611a96022c07180671a82017c40c804480c300146a4800f199e000c13c82fd08ea066c91e8613181a357c1f6851704361b3418286790f6a0b0a02fc00101ba31c40e281cd037e350c6ad8d4520b61b843a081a7009b159c0c8404580ba3dea008c06111c22542002c0690006003c66780dd000a355c7cc8d55008a354c1478010808b00146ab806901ba1224071802d13263574318909a802300146ab806901ba00446ad848b201a038c6a589930176357c33e89930176357c6ae848b0006003c6678127061a20da008c47b010a00146ab80690006066c0078ccf0022357405d8d5f060201143aa89cd0c2600f48ca8d46808b003c66781cf1a9e030c03b4011877e000c0cd800f199e03744c980e3091a357c0089154800b01a4001830f01ba00146ae899301c601142858d5303d208941354045801e333c6ae80030dae0a4c24e819b061e000406e80451aa618f424a848f07fe357c37c8d5b1aaa279c131815b009a1022022c613001e333c001819b03d2357c2498d551f3e00463f18769150d0016001830f001e333c0028d530022184c3158d5f17fe0c0436a8045051e066c0078ccf0b3e00dc003803d101a351c3f0821d0f8a094c166831a808b1b5423a800f199e066c3af87690fb21fdc0e34011800a354c001830f001e333c06e91951a8e00f4142859f0ece1f14621801104ce08949054011800a354c001830f232a351c0078ccf050a00f42cf87670f8a310c6af819b18821b3c0088eeb1a95004617d80c8800b18c4002822704d5001631880dd092e00a2001c00f199e35340018d5d002201146ab80051a9218c405e404d839a3502002c00f199e09f40268d4700be352c6a680051f263e143af80451aae003c70c8cce80bf017c0228d571a9a004403580031aba003c66780dd201a372c6b3848f0d9e35446aa803f179d01360228d571a9a00440358005001e333c06e804c80bf01146ab8d4d002201ac00280031aba003c66780dd04da0a9414f8d471a920136026875f1f0a333491d8d4b1abe125c806404d801e333c07a8fda808b3534008806b000a000c6ae800f199e037405d84891abe40346a58307009a352410d804504da0a941308d471f0a00f484e404581ba000c6ae8011091201346a480451fb9013614f8631241501160018d5d0de200442448c71019e02ec6af80dd00d640346a58307000a0ce410d800f199e09b415282611a8e3e1401e875f07ba0d940224011800635746388d530022013405d86f11abe02fc6a480cf01be0ce4136805e81bf0efc1dd8c091aa9033e25e80cf1e2502fe00180111aba0374034829f1515018622484bc80bf120c407888504363782026c0111aa6001406e8d57009a355402f8d4b011640146a4800f199e3e7c3f187691c31017e15b804d1aaa354c6ab80110006357406e805f1a920a7c31280bf200a1a6445d8d5e80bf00140078ccf1f3e1f847bf827d1f2501366ab804d0022037404690051a92354c00281bd1abe017c4cb8d4a80bf11d40078ccf01ea0c0c60e404d8022037404690051a92355c6a980031aba003c66786e702ae357a008cd53000a000c6ae800f199e31c4238804d00c21cfc08b80111fa2389419e8d5f1aae1b3c02f8d490c4a2ef431780df1aaa12446ad875d1a960d8456940df801e333c07a80dd1f3e3e943f984a9143212942e28d51086e0f8c27985911ab208445e58d4480bf0b34238800f199e0c2c09282731a8e0b746a5875d043603da008c0050006003c66783a1002235240a98d4501be355c0de8d5f0932017c6ad81110fbd06f60078ccf02af0c2c13e812481bf003c66781531a8a03b423880df01b6017400080dd0176407c24387ef1abe356c6aa81c3010a3eac7d28cc7231d054e1d687c2824b003c66780f503dd017e0078ccf0176124c0928d568023045c194873f00060014026847101be036c6ae80dd177a18ac6af801100be355c80f8d5b02a635141d68be482a7003c66780ed1dc6354422d84b9024316241f1405f822e000c6ae800f199e0b046ad875d1c1e352a008c0031aba18ac6af811706520b34002804d001e333c0088d570582356c3ae8444802311c406f80db01ba407c2438d5b1aaa017c00841178006001402684711aba003c667908b0672357c36786f11aae03d408b874f217248e46a492cb1a8e00f4709859f0ebe1da43ec87f71f3e) (ReplayFast.packedGroup 6 0x7b62c784f483d309ac15541d783b60e7a0e7c55d06b9072e34e8ef4839300dc3898a2a82233b4482b40f7822203da0e3c65f16e501c623a8070837b1b8c3a041b7864a1bd20cdc06b0cfd060e691843b1a4105f684f840082af2a441ec8a9282a7054c4f0415580ae417a0a9d2b513b104ae243842c8087292c3bf8042809f06d402781b28253015402881b6823f047c98c41278d3e411a092c6a30081045e08d8190822b046c0e88190822309fc5da410f961204361b68aa281ef2ed413e827119e903d6301803681bf00bc00e825281bb1a7c16382f681a7127c36c40cf8d423bba066c6a306521bea065c5fd07fa1902064c055009605da061c5890bd902fe24e85ea817b301461640bb8d461a9425e4077881a157a039c541221901b68a6838c80c31a7c163869680bf25f41ef8045806a180c16480378846423a012c0ff015d008e0e8911502360f4200ac8eb10b21eda008c1db1225003e374833a800f119c3528f390b0a11ba002d1731b4e4ac45d640038d8a1b2c2498696800300146a0800f177600040668003020e353417e82ff1a92353c00a80010006041c6a682fb1a960c046af82fd1a9203340028d410022354c003875f198613fc1c985071ab210d46ad401180020bec6a583011abe0bf475f8d48800300146a080030002008c0089164804700146a0800f1b9d004661780111aa6003c667847708f2356c6af863d025100460028d410006003c23a91651b9d000600880231a92000400ac26d000a350400180e5001e333c13282691eee351c142828d1a9a357408581070c62355c6a28d5302aa01c2000c0051a82000405f800322ca079c00080070ed21fdc3b387fb0ebe3ee40028d41038a350c0e68011004635245fe80151a9a0e1c6a580251a8e3ddc947829b0c26357436b8c25214e1742012c2170579000600880231a922ff400a8d4d000603940078ccf00ba3e3c01b803f007a00046a84023800a201a00ac0051a82000c0838d45037e03940078045199d00066a3821d0006034c068800f199e000413582650c2600d443783c11aaa0a6c6a98fe71ab900466a787cf000b00142ed8003001e333c0088d4900da1c9401140118006001408385db001e005400887d9000600140838d450216355c2ed84ff01ca003c667800108ea36a44da83f51abe3554309861b1aba2ac46a5830303fa070c26d402380221f6400180050bb613fc0078ccf18e201b496586131a8e00f401192290a36354c66483f48047000c0078ccf000a01b4309810b1aae041c2ed84ff04da384c00ac17b0a2a354a008c003001e333c00280111a921d7c1e38c2880231d7c0078ccf04fa001e00180e5001e043a002c5db000e354c28f8d5b0a2a35640078ccf1a9a00146a4800301ca0c143cb87f30022355c23b85c7094612a412c8c2522d21b540f98d5c8023176c0038d530a3e356c28a8d591a9a000c0848d450386172431940079a9a00146a482fd001e333c13c85db09fe00443af87d91f0a001c05e8261002a0fca003c0231ab2176c27f80110ebe1f644da8d551a9a00146a482fd001e333c00180e504f207bc6af87690fee3ee406980011aae043423a906f13de0fbc6a886130772001c1f489f3043e08246a583651a9e221c4bb8d5b23ea0452011c0110ebe00146a4800f0bb613fc00185111ab6008c05e8165021900460078ccf1a9a00146a482792096000a002cd4d0bb6000c07280d301a2003c667800118e200446a985150a36148c28f8d591ede48a46ad826b026e09b41fe86311abe00d46ae8485006e1b4c08a80048023353400180e5001e333c008875f14f2351c10e856480231f642ed84ff0022356c0078d4d1f72008c3098bd9232a3bac13584151a8d008e24087d907e900462ed84ff0006003c0008c710a3214847158f6f22ca09ac23a8cbc800b45940bd4003801e333c001805f1aa600446ab8061000a125424b8d5b1abe070c0e68d451a8205946ac85c70c4d00160028d49100e176c02f8d5300d6003c6678003000a352413c819b01ba40346a580230c260092011c0610022355c02f8d53001e333c00180051a92008c6a081cd1ab616f40c140238022355c011805f1aa600146a480030336003c66785150a3e35646ad85c7224a0c146aa87f3094609648b4406180c2352c045805f1aa601ac06e80e3001e333c02e8003033600146a482fd00be354c2478d5504f212546ad918b0f7a00446ab84971abe1b5418e83a101ba01cc1cf8d4e80e7000c0028d4905fa066c0078ccf00ba017c6a9848f1aaa12546ad918b0f7a00446ab84971abe1b5470d40618022355c011805f1aa6000c0028d4905fa003c667827903360174041821b182a465c7d586130f721d8c0308d510782449484b8d551abe19f41614061807e167a008c05f1aa601ac06e84890022198c05d401180be354c0078ccf000600146a48279033601dc3098f031aa200fc0088ff90fd1004602f8d53091201dc309840307722aac0088d551abe03740358073201a352c33e80611aba008c6388413086e12f482786eb0186356c0e18f051a89030e28f85dd0ed502fe0df8d4480ef00446aa8d5f00be354c24480dd00d640346a5867d000a352410d800305fa003c66782790ea63e4a039c0111aaa02140398003000a352417e819b00223554042800f199e0174011805f1aa6)) (q (ReplayFast.packedGroup 6 0xafe1b882be86171ab427b4219861628ca103c2072382086410b43f387e62592322c37511ed190e1f183d28c7f1b0c071425580a2095231ec3331ea118ee1b88a9c888b206c38e8591088918d629a8f3e8a93195c5cd43238646038a0cac549021d01ae0358195087210fc66d46338c6626c20b9c173162118ce11d89a68a9315245ee462f947a08ec54e462993062a6213ac275170d189e32e865113c514d60c8811701be0d8a1f9c9730a6a259a05ac0fd01690c7e27783f30c1d005600a831e86a700541a94345802a0d12312c0151961090e00a824284b3005412c4109802a042210cc0150431188600a898682230054088411f802a047a30cc0151499185600a8a568bc700547a445dd802a41b22edc0151f31176600a89f28b9b00548c145c9802a2d3a2dec015133116ee00a89608a4b005429245b9802a288a2dbc0151429065e00a819689af005426b4263802a098a2d4c01520f5156600a855881d300540744451802a11422d3c015194105fe00a817e8b4700544ac4583802a48122b7c015201915a600a918487b700541ed4567802a402a2b2c0152185157e00a90768abb005483c4557802a3d1a2aac0151e0d038e00a80e2806b005401a454986f6393a2a0c2a50ded14ee2c69295224e016a28acbad16ce120428a8b988a6f131429a8a4683973c4c0e5808e8a3f289c1ba8a428a330a3c67d45178d4a411a28ac49f1d89144638d80ce8a1b44f44f1450b8a9e16da282c5310962162c7e245018e3e033a27bc98f0db513ce5838659161113c650d8b6a89bf0924190836323d60ad226dcb7506ea2be226ac73f093e1b6438186a9225101161ef83e1008912fe00a8a2b031e43fc211869b070e044434a9077096a027c93a44a9858e1a0c030405f802a017c1f0897c894b1a1c1c744a3903a2092241c483070e28aa241c69d084600dc34a85fb20b511ee87f87130905052e2c3814a87e708c40968362829700540c4847b21fa052c1f94485825a4452241c585084600dc1c3857a89032dd423fc845174111f600a834513fe00d223dc363068e062448a8129221226ba022c01507ca28ac0c7804488ef0054768446f8ec61fa2234c5412235112609d842e886b141c64a442f802a155220ac3d915f10c6e00a824502fe18041a9421184224302149c69d24e908562c290368307141c149406b8306336200ac0151eaa227400a843511aa0052034c31b14b637ba032c2a51e610056461806b002a3d5c20a88a500d2019200ac01500d714c4032c06508d201ac41a832f117a3edc4554015882a0052034c5391131019e34e858b22150196032842f00ce019410a8065029223aa032c067025a019423788a5249e2262032c449118611a40348065114a20d444c82b30a7249ea033c8c308d201a4033806502ee14c441a927b056511be7b9806a88d30ddc46144498a8a105210ac541042a3352222d1270011110e350910a886b153c20a442f8a961056035806700ca08340bc44098ca64942201c583222d08560a4821480d701ac43b8375118501ae43b840300d619b4863406b90ee22f4937806b00d21aa435886ad11622d4445b440390ee0e5c39c87330e4622742a78fc111490fde13b8cf087eb084c338430586ce0d946fd4203860a3a120c5c20303150fce38b834507e30b241c843ef8d3e440c88443ed86e225121eec32d07b90fae4f48ba70ca62e821f4ce6d04fa34421eec209076d0f4638a87110e2e48a432343c78cee191a1e1c40b1dd10f062a28b5a877f1cfc7df9296876b0dc455043a58886315487a8c5c863b25e418e8ad087332b3c09f439387260fac95b8b9e87272eb495b865b13d10c2e1858a42870b3c3c16783b686d701fc0428d7086c3020c03f80851b450d4e38c834589be137401a433d80c2124c473433b858e1ec219bc25f0bd10cd624989a085270a4c86590a8863f022c78f431d8b4a2b1218dc3691c950c367668eab0cfa3b0a185c53914710c260e181cd1bd50c0e1818e3f0b8e2672182c3691c010c0e2e4899c85f711e433041d383be074c1d98fca85ef00ec1ee410b821612fa178c73f0b6d0a6614c900f13690b862c584b10df611ac07e805285bf1c4438a864280a711ac029846482fb05f432542d3893e1b7a167c10120c10b0e32e8b008487090c12580348583039c8dd42bfa63a2a8a15ecb230d6e2c92157c4b10df5085642c8d368247048c6c6410982120852112c1cb044906de33681b685471c741da42a18b0228a214fc47913d50a7634d8a00853311ec92b421b8b12086a01cc10b00710a4e23a906e851b1a9492640cb8e4a032a143c2e30689003e085800e850b16045864281865228ba13dc725142109e635188628347160c879411583460452139c69b155d09be03f8a6284c71c74157409b8792026a130c721210102660df809884bf1604169425b96ee16745c24259a07a1a42120c47d0872172c6b282df1fc508fe2c585ec83bb015412b404d83ba046c0d5804c846715cc7924229829201ca113c651174508965a280088437152427b42198b1a450c88042178b1a2b8210ac48d2305084e3908f5283fb16244a741bb847644f2037c06f18b61adc62e406f8d5a1ac462c4039891a06ea009c0e7007201bc3af87810fb201fc02e81cd090249e42838f8f0026097c1fb41f3812a0b6a0f7c6cb0d21) (q (ReplayFast.packedGroup 6 0x14de46d929a828b0d1c0a2911487a31c2c1e844e7822e3cfa26ac3711511128679883470c69121619782b5251e0aca18fc1e303be149a170c6f9259619220ebc3471e62075c113c347044e3cc2161c3d9088d089e79e838a81970e74871405b857e0ec426a86fa808f1ca402d80050196089c023822700b6032c1618008844f016c06582c3044e0b8418f8485068e2e6c51e8b6109423d5c5b744a18a6e24dc5ea84e716f90c7e18f84858bf21adc8ce8a750d010c7e5cd8b9316c217cc7ab8b6f07b214e418f42e181960d1c02d822705861934170893d0d422e4c7ab8b6f14ce49345c442c38c9a152457a8249064a27ea113c05b044e2e720cac3751629054632a82f28197016c1b88ae480b7032c7ab805a81971ca40ca81510e5202fc02d8f571276016c7ab80cb23b20b0a065c05b01963d5c49d40cb80b6032c2428baf1eae0e541b88a991f822a52065c48501962eba242c05b1eae0b0a055c0ff01550fb687181d783ae3cfa08dc39d1051016e39480bf0e56016c08d83ed1275046e084805b80b6046c5bd8b6d098a0dc427584851535011e38f91390286011c250411b80b6197408d854b068e4454798812d1e7e178c1ba8af9141e2bea2a5c3470a95178e4c9834706ba445402a813b0c3219345d790f7065e10bc1be811509ba0fec21286c107a61bd437c845d07c5152e4ec85370a95046e49d82c3132619345d7832f07ba476487b85a903ce1b0437c849d06e2175454c405b8236016c1f6c729017e04244ab813c82a31ca408480be8237016c39480bf0212065202dc9930236034c395815102361ca402d892f017e032e4e880ca80b71ca405f805b032a032e39289930c9a0cbc1db83dd0b521b041f683ff0196444415f86f90e261c5438386a1150a15942978701216a3bc20a8c11b0e5202fc5d781948237046c3268729072605447bb85ff132604f41bec39d0b5208242d3415185860d741b1814702a10b0e161865d06fa2a6a161c3711361046e08d825121c64aa402a91148237046c2f183630585178e2f187290726264c326838b14921a0c2ffc6c107fe19222f1c9930e520e4c32687250e2a0fb4341411b8236051c1ae81518e3e264c32683d107fa156208dc72907261a1c04b8725132619341c5838d02360b2c00f85ff02a20fb40c281ff0bc51a1e3948393012e1934392871507da264c341c3b1076607dc2ab467f80a201540dc4665832e06e22aec3b30bce15742f6465f896e12bc84a465991123d9a32ac0ab05e9042687589930c9a03364c580cd0212320a31dc4b5095a038a313c40d0571139e20590ad17110b861da86a109ce0b822d1c3251bad15861a2857e8ab700cc01082528a93189c2a489e08a97276c89b8b7a89e305d40bc80491dfd135608483b68187152c10680c287db1b041ff864081ab035406b85be87c3035456f437b8b0a49d42bb809f06890956179825505e90b0e161837b13550f7e39f85df0de50ed63508a1c85870b0c4e342bf8e7e1bd20f6c4d103d9098e0f180e283db1c740139040828b15541ae413d86ea0ddc4e340bf817e197c1c98005057e19644c99115025a034c5c0872b1eae252c56c40d3a22a0d1c1ae8245049a1c7c062c11f0276185205fc4f1076a13c406985610cbe02fc4fb80c4817f13c406985610cbe13cc05f814507da1994396853109aa08ec42e8629099e156c0f6925d07aa0f841ef813d0f5a168c131863a8ab72a64548898d0cfe025486c8655088e1aa4205863b07aa42f427ac73f09e9135639685310c2218341ea86fd0dfe25ec1b88a990c522a5c267859b0ab613d40f6840b09aa2a42332c71d0b120f6c106854b0e82034406d85ed0d3a12f20a2c1ff028a16447ad81b3229a213c0ba40bf89e213cc3968531017e198e1b889a489e3197c798823109e23d5c5b9872d238618449408ba900ce071a278c65f09e61cb47ab8f31222a01541188b1b068e1c7c331898102760ddc45c866525422dbc27889d88ccb1c7c5c984f113bd198e29880bfa3ae08347b98395061e1d2436f8597017d13c60bf84d989b21852107c20f06970cb41db424389e22d5a069c0d306e20ddc550895713cd034e32f84f301a6199406286830d5a19fc352830a81a713cc331868301a61cb4298837106ee21744d286291362163c92e84cf064213d409e8dd707be090a069c4f30cc61a0c33c837115222a6424f80d30caa1aa41a5468386e20ddc27b89b08cff0dc454880d31531198e53986628ccb1c7c1a38b1b12ae3cc488a8231049e091c09d81490cca1cb44c08377023e185445c89e28ccb445409d8f31068e1c7c7b991d705d64aec1ce8ab90e81198e163834716363cc488a910916d2155408b86010cc310ac030465f915e197c1c9800506e21cac54d871f068e0d7488a8f57049a04b409d8b6d09d614dc261861516f516f62d485bc8cbf2e7c45784f306e20ddc54d89e10e3e0d1c88a8f31049a09147ab812d02762db43968a0f15b62dec8eb811f072a18547ce8b9a89e7065438f834716360dd458084f306ee3d5c88a8f31138e2be40968147027608c41228a0f15f6047c89e861516050d2e54e88f3153d011e1a580468c0f1af488842af846e07ca11fc6a1055d033e258823e808f163410090bb252a033c55a80470c0e17a212dc25b0b3616945bc4657949220ba27bc3211ee5) (ReplayFast.packedGroup 6 0x3dcc4c08551070a2c6c2178031084a0ebc0b49114884b3a8c6c683691c0d0d4e1538384800b02fc00243379ee60ebc2a88686862f1c7c58d834706a503be34383e9075d03261b4826b1d4500b61068551130234e40fb833701de037c0ad80c91c0e40a401640ef9d6e03bc14783a1059a091c1328ea305fa0c5c3e0876320ce379c1b4815d1c0d0cde106820905d20ce44c085511b9234e41668336880349fc07486a6866f0cdc1f1843717890cde4c08dc91a721b6476587610eda42a44058edf086e12e203ac7290cde191433b406f9c0e00b61b48ea2800b3cc4212824d048a09242d28f7323ae0834787829702e23cf41ad868b074208348eb81710b8a0d4413683810f9a1e5c22e807502c200b4002806f0d8a391c7058d3f01da4992016c20d23ae05c409d820f08ba1004016833707f616a219bc649204e250c559833688033cac20086c90c91169603a89810b4a46bc03a86268dc334e41608dc8884b117403a8393084a0824167820d1302154469c86e1075a372c8714425870a1bac8eb8171025a1a2c03a853108491bae03a83850c4d1b8675b828f13d11b664c085511b92421469c46b78912042a22ec45d1e61189e2a8860b8d0e0eca22ec07508ba0a947b98981076e16960f384df970621b45cc44d386c601240b4846394be01ea22ec0750ced10965c1894b16e90fa60bc81d32181036e1f4846280eb01d413080db0e661c441ae835f23ba4b4439c85ab07560e54212845c88c7182c13f841088bb1b146f2841b1a7e09fc6844425872a10921f4c29504fa0fa4754867d1d3110963628de508360a5413e8ea8864f0a3408b4261870a1ada0bec28f051209f472440db9e6210943908f5301b60eac7af40db88ba16ac212872100ea1c7c1ca83ad02e20d6c09d81470262186406d915d1286372c19c8391048e0d4c08b40db875a05c409d81470b560e54098861901b6035c193902904a600cc13040db875a05c409d81470b560e54098861906b61c8438f8dcb0672091c06d8f7702f904c64548fc1113d036e0b8814702761c8438f80db01c218641a9813082e30d7c091817088bb1094390863d1ea511068188d1f0cfa342a059c3e32426118c059442580ea19c220dc73713b50a7e73591e91ce501d603a87330e220d741af8229053d10465978cfe869709ac159429f80ea137c399871106ba09341af834b048a1c343878b1b0e724b5c13685ab07ba05ac217826b1e7a0a7c55584b90f1e110420d839107a6045c22e924c853f0e841a883810f3e1d9414f90851fc203c40768d80853f0e841a883810f923e143e587e706ba3cf41db835f0d8a4aec08d85b9022e11c42a984250c160a7c269846700d62d945b0864f16bd0a7e1dc83d307c610dc2088aa519fe3e4c68640758d7201d4032d2d7155616ac3408065097211047a980db090e1c3c386842f0b4a0f4a03ac29f007b09b41d083510d020f741c0879f0eca421403a8fe1007a189c4ab80ae8c4f03c46d982a51b150a7e03281cf054a073c12483a107623cf47a9871106be0edc0d781d5049a2c6c96b86c504da0d441ee842f07020ee43e587d30fce1fdc79f85b9022e11c42a984250c4e0a7c21b83e300d50a7e2088d31053e345a36bc2a50c7907c607681f08d771d943cf838080af015c02c83628d730a9c35bc1cf02da0d8a032c0650c7b0edc0b58f5e8c4f34d4695867d1a1d182e6978d110cfa34fa2d8cd331a3625fc69d434b835e0d2c05740bd980a02f22d5cf730a9e073c787868a8b4b117422d90468a7b04b47af4441821639141db40bd9832169405e440d8e3e192c56992cb23dd082e88a8f31068e045c10584a086ff2dfc5b8853317290af65bf8fc1172908a60b491ae84170b941c840b986ea02e458240cf8c161bf427640b986ea103405c8229017e151406791c50d7207e410585b101c508a620680b9127608a402384410e5908a62c7822881730dd405c840d127614f402383770a8a16ac394837f0c8a0af457b88f11672189c5a342bd964218f415e91f88b57160485685ab104e179c98d911486ff0dfc4e588f1139102e61ba86d30e52113435b86bb081a1b4c298837114fa0524234910f07aa02e44aa46bb86ea1b4c2068f5b08811ade49d86d306ea3d5c1bb86b70a72255c4e746b792ae272a206c3750d6d02e65138afd15ee103405c46b78d6e011c47b872c8d6f2f7435d80470d6d1b561c88b69022d1b4e023872c8da33cc4871823110fd18f6585840d163911261a384488a931a8431e414ba3be052a0e5c59303950fae2a483ea80e303b4038450b8b1a142a1e0c58722250dae2d983c0836f1a8c0db430181020daa075c07f01d50bee18082fa8a4b036c29245b9963616e2079c0f3190d017e8df805e89ab13544f6409b8e46026a322c957017e19a43228b1b0d020cbc87b8baf085e00cc1a3911506fa24ac3608115057e1be41a2c345084a15942bb46458d5e3d5c02386450e591ade35b872c817f1ca405f46c79d7a4a6a35dc149102a257235bc3751dcd1abe58d80d28d571ab44c486da885f1564217468f8d5a294a217c5b7005e10ba29ec1490a79112622491148d1708348eb8687a182077c0bc4681849a462232ac20d02f50b7e38b871124520b7a2b0c18d0ac118d60c685f90af61c5c46d45f9831a15f22f1c6a30caa0a022a5c2050af5))))) (q (q (q (ReplayFast.packedGroup 6 0x4c35f811d020e02341be411d81160df2083d0570c06094a06dcd3d04fa3a92065c69b0de60734348402d800a000c79880db0e3e449c0168209041a07dc574868500aa04ec08386730d361af40658272820f1a6c19486e70025036e798869b005a08240fb8f5f02d63d4c38691cf0bba2bcc34940cb839a1bda016c69b076e01bc87586e700aa04ec009d2a901d5000e7988013000644540b58739005900de49689a703e6275a001c0031636001488a8055027611dc1a382310e3e2bcc87180cb07221a1c08b83370aa200dc18785810e821a7c05bc0bf00d725cc5b381f31485000e58d8005222a015409d84770026477457980030d3e094c0198405002647741d983b7000a2c6c88a8055027611dc57980030d3e0ce42d583e10e3e0e741a38391022e085425c839504d21ce40b080db0835000e001869280270d1c00286790e3e19dc33886130bf61c8488a8af31ea61c6402a811d02aa438c065839114ca15c40c883951eee11ec2d5816b0026154c2ba84dd016e12e41db869911fa0ce4072841b020e01ac5ac8fc116b9041e13e81071d163a4c22a8e96820f21540838ee31c523a441208e8e820f3a1c6fa8c3f1d1103be0838338805b0e4c01640eb8d261a540468476802717ec34f8b490aaa0f3c34b4005800a004c0a8803f84524452009cf31000a004c066803f065e09141a5832f21ee07dc12283dd06b625ac02a813b163605fc0718f3f07f61b0408a82e1057e0d12066c35f0e221ccc03781f7041a1544342406f82e20eca01fc013000a00fc03a8227000a004c01f816b0e7208340ae8055025a01d41d68981205207940378047140a27d489f89f880eb4724066403f800a43ac0778005076e43ac1ad813b02c200fc2d580750e3e00141db803f002643ac1d980eb00aa0f7c37985e903c6094c01585570b5a082a03ac6e300ea3cfa075c6ef24fd00fe0b0800507660e541db82e9066643ac79e805500260e8438f855123ba467c20d8131057a076c01f917b0abe036e038829504fe33b467e8ce11a0210d46824071838609f474f8e951d4a38b46fd850700e100fe379862704a600cc202803f052a09fc6768cfd19f634246698ce119ee34041dd84790c2e0c1c0df80ea807f1a8406d8a07038609f474f8ea51c5a172c184803e83b7422437480db039b112c48b41c39a0e0da467440e786c236747528e2d1d3239b475480e7038619f420c83070ee9060e1868ec11d9a18745064013800a004c1a9815186c601240b490f708c503261ae834903d1004e00980050cda43dc0f391d91302193439684de80273cc400980c91ee615444c083b1072a3ddc16640c9a22a001496586ed0652004c09d8151019201d40b080ee819305740644151800a0ca41ad8f3e819308341d6816b130202ca01fc0ed03e21e5c3b190851fb200fc6ca4075876605e42a881db1572442a009cf311ebe16ac009812d16fe11745b84013800a199c2d5871f002614c47a98f770e220d7c02a8075076e0ec4104815d072a03241298627255206bc0158033080a106c0a886e50abe1734249818304ee09f41b48ce28307119c0c18e751cde39c46f98e730872140c5ac41518cce05440e6829f0dee1a8413b827d1a26346468a8d1f19ae10fc30e8b60839b09dc13e844082a32af43678151053e1bdc3509253140e11c40e68183851e33ec6698d051a0233f46708cf705a2060a0e6ce751cde33e46c98df31cd639e407885c7087e01fc55f81cd094d0a7e08d904c82a31044147829e8237112c54240c987620e542988f530e220d7c1db820903ee16ac8e486a30aaa03244cd811b02a20adc26586a917622ecc5c840758a623d4c388835f00aa0ca41f483ad2552438a009c0050b5601d47a98f770e220d7c02a801301de4aa413083b1072a0b3620d8287850e09dc13e8d1a850f340c1478e7684c30eb487140b381660da41b28dfe816737dc74040139ea61c441af870d0e1e3ddc33385ab0e521b3c1d08351059a0ca48e490eb0d46320c2aa81f704120574064899b02360a1c0a884cb22f600541e983e3086e004c6818bc51b31004e00982fd04ee02cc18c40139a3637f47598eb51b6a09f400941518e1a1c3c31d904f0c85046e0a88327072103268e485cc80eb01d47af40b3986a0e0203ac0050e5e199c03a871f00aa05ac1ad8253076e088c376874102363cfc250856b0e3101d60028329239243ac123824f0d46320c104816b0b6e0d7c38b871507062c3c2f180b305ea117c22b84cb007b45ec1e94005807a01d400280c9084a2eaa12fc38509a5032601e80c9054e0aa48f640c9807a134c1c2803c80eb098435c8b3e807b3cc401e83f523ae08340b8813b041e13dc79e8b1b0d160d6c38f811b1e7e097c2dc840115de045a01ecf31000a0dfc03a855107ea00f41d28249048a1a0413683a106a20d1c08d8f3f222a430408c921f1c0e1b843b2879f070219140644075807a00142d28738807b3cc403a8005175618f41fa826d07420d44002807507021f343e082a51ee60dfc03282130d8a00f42d8463d87ea0a947b9863d0aa11a164b1817688bb44fc5ca43f59e6211741fa8005074a19dc016860a87eb0fd439c46278d0a0f9a22ec5310da611722d2c7330e220d7c1d5839505791176298800517562dfc5b884c50a7a13aa212cf31008e1ca40258f0f1372) (ReplayFast.packedGroup 6 0x18c41554007a22a00147ab80370d6e01bc003912500260ba402a805680df006c043808d00af406c233401380de449419089330026093480d84670f1e2042003c0371eae0014001871f0e4a0ffc1fe810b02a60514174805506b6015c123813120be001a02bc35b00aa1c7c06f86190c2a2f6c28d80ef02f100de0028003016a1a849268057076e00dc1d840c58d424b1477e86f680af44547ab80b5000a2c6c02b80c506520ccc798805505d2156c95480e7095a16f2073c6a10ce6156c95486270de6119c24985bc818b1a84926800321ee0cbc5d78037a22a1a8401b92c5108e3cb205acb1b00ae01ae1a3835d046202fc5d68ba711722e8202bc0030e4a001403586a1249a1abc02b835f06ba01547bb80c5005e088c07386470dce1b04312405780061c9438b8715016a14ac0fb805706c63ddc7dd864a816b0f4438a83b70dce1032035c0030e4a054c05a806b06be01540628223043a0f1a035c15300d5031638f835b018902d6035835c800b00147aa8002802719bc0a34005816a041c19080131eae02fc05b8004828f0d74158834904d505161ae81470ab1041e0a2801304d2041a037c67502aa01ba0a2c003016a0c3c009867700de0554965827b02e22c6c0a2415586ba03dc1a48264816b004c05a815500e301c40644155816a054e3578002816b02d41af871f00261c4438b867700de48a40f240b5802602d408bc6751e624b4405740b58026000c09d81471e620d6c58d871f0c32047410e8677015f07940374071848a19bc1a5406b8cee0f42009c0031eaa000c05a8013076601ac24a83f9222a05740b58147027614a4795835d043e438a035c0b5037e004c1d98f570652000c38f80570b6a1654893822680af00dc1af87170e223cda01bc15d02d6149a009c0b501c206fc001832916360cbc798911500aa004c1ff848f092e0fe42db82210ce614d405790b4802706fc0018b1b016a038488a8f3100aa0d1c0a9813b002616d402b811708ee4aea009c1bf06660ca458d80b501c244547ab8f3102a608c41978acf075a004c187849b0dce1774360807102c200dc0aa8183008e01aa0c1c30301b505561bb8b9880e30fac03889e113ca276496189d682a706fc0018329163602d407091151e6201541188347065e2b3c1d68013061e102c24884930276039c0a98391022e10a433983eb02aa036c0388161060625a451c81f316b905564f282b913c5054e194832f2551039e39286190c9502d60df8333163616a4341405781c212642da811722f24aea01cc0570335004e0df83330006413c2558013075a44541d5931a802706fc19984bb0de200e4377871f00060ca419784ff159e3cc488a85ff00aa3d5c09d80131e7a05542ca8553066612ec23884870de200e4255904f093a0ca405a832f01ce0f540a9892d13ae111c4d3415383b625bc5b18447147d039e1f581c300ba054c0738e8d077a3a620a9c27d02a6060a0e1ccdf1a4a34bc694843d053106fe1db8209076207540018b1b068e0df488a8f31028e05ac0ae817f037e0ffc24b83f90df210bc33941bf8a4e498424c85b5053a132c273417fa09e12ac293417180de02fc5d0897316ce0abc5214155a11212e20a8c5ed0bd616cc55c414384462f6a098c5fb023b237426c8034820f0fac33984b9017e01bc05b8b37174d03c6350910b08b61bec07c86f680df02fc4f4400381e201bc00183631e1e3e2a078c143000503b62ce89de819b12e428a40b7975a2d9c24f8b9880df000c0ff814300dd02be39f82bf0de6222440840758d7a09cc32b88e080cf1de41f240039eae000a032c0bf14862d9c6378972807f01d4875402d9bca42aa001cf31007e000a015c08d084210ba002cba112e62dd452182c316cd000e7988003000a00ac34d90f7175e47641ee81f7072a00b488881310bb900b687b81f707ba4764197869b0d0219b42a8868502762c6c21785dd08ee322c498829d1fed00ae00182450d020014015802d0566019419b8b1b041207dc217860104d6038c31f83fb084e1904498870f0c85019696b834a805b000c14b802d00ca019c10681f7075a2604342809982ba02ca033c60b00cb000c016830f049208c4002855100ce02da016c003052e0ba4196802b0d0209b4002867907420d4439492d70b561ccc39c8b1b0e1e1c44386842f06be0ee40b583ab02c20194016809907c610dc34e8931249a07bc2af825b08e21aec0838fe1058203b46c1409987a6101c8a4917b08e21a4434c873f070e15e412d86bb0132339c1b48d04813302640788fe081333b1c76d8e3d1d3a389c7018dc7087a0262032c4b9007224c2015c003054a3dcc0158981076e079c05f84de8057000c1528f7305360924122868104da001433c83a106a21ca403292d7076e0f741d88b1b015e10bc1dc860100563d4c06683e3177210dc34e924d03de3c8c238825b0d760544083cd2d08260e043e887ea819b00c46c68601015e07dc39483a1019a3c9c8a4917b04b21a6439f838708fa096c083811d0d7605441b48ce682a336cc7f0411d860239e474b8d051b36385c6fc8ea7087601740e282fa820f3a741b48e02819b1c3c30083d3005b109c2d4402b8dae000e12f8f31000600b4066813b028e001434d8107041207dc03a80130bba00ac1294107800600b4066813b028e001434d90eb0766)) (q (ReplayFast.packedGroup 6 0x1c3448383d50e461c7c88a8033023e00c41a386150a62143c02b8ac1006d015e0018b1b089200cc0159115025a3d5c3408561007a13bc5b78b2d16d900f62778bf7019a166c5f6402b8046255c34080030056075a01ccb1b222a00cc08f83470e3e1c6430081d6804700e44ab86811e6208c458d8449006200cc7ab834700061c7c01e83cd0792427c02b80b50e72008c035872704e602e45d580cb16e901ae7ab8739222a04b47988231068e2c6c39285230a3a42b4135803703f22d540eb81790e7e04447878691056e1aa426d80df072a02cc062806d08fe01aa036c06d0ca202ba062cb61147a31bc4b640afa4de2c02036c86b0c22183437f80ae80d7037c064891d1271015e1a3871f1636112484f83cb079200c47988003054e18b402b806b0a862aac203806d054200da035c0570cde1c9c035836b215a00da02bc5450a9e1c9a01ecf5707c600e4798823116361124019911512ae0d1c0018023018a00f405a805704d6034c787816902be035c06f8395071602cc15b83f301c6290c6378b6681c70e5c47b40df8e8e1d243548597057e179a06bc03124c2149c48388db19e64a6a069cb1b089200cc4ab8023007200f402b826b016a1c7c06984af0566420c844862102f216040ac801280af3cc400180570c920a5c37a869b03ad034e58d84490062255c1a380030e3e01b494d8ab9224e075a05ac03d0072008c0629115025a3cc41188b1b089200c40198f5712ae0d1c34080030e3e14c42a280b50bbe449c16583ec816b136c05a80b91756032e5d092c316cd02d634d86f318f601ba01ec039004603147ab8f3104622c6c2248031222a0d1c001871f0c9a0a9c01e806b00da4a6c55c9127017202d45d0406d91b62d6a035d04d0b02178401b817903be0564036403d8c9a00f2011c0391e6208c44ab80030046451403540239eae3cc411880030c9a032c33580df00462e6c5cf92711601032e79889570462000c035c4f3148625cc5b38b09175a0c540f9403d825a14c406b40399636112401991151eae255c001871f007201ac6398aa70cda1c3c38687230e4205b41f1826b05660cc40eb91270b2a032c215803c80d7000c7ab80391e622c6c2248033068e1c7c035826b01a6038c84f87270a26148c1fc80e71e1e03bc37c86a901e31d1c1ca80b3072e1132073c2b302f20cc42b4876e81c7034c58d844900723d5c1f180031e62255c0718f0f01de1be435484db01ce49bc22640e7a22a04b407381d681df44540af807902da00e40358b1b089200c47988957068e1a04001871f111205fc01b87270636075a071c0d316361124019803900d609ac7ab83e3000644540968f310462255c340871f05660c3c0eb80e309b6039c4c082190da20c7c1cf40e78c0213ac27791a509860f4c215827481c7180434d830f07c604b401885310aa2241c2158595037a136c07582b709d60b542638a3681a700e40358f57000644540968f310462193426d80d3089a2b6c1ba913d174d035e26d80d38e5a2e8442284ee80d73cc458d84491eae255c00180d30cd2154402b806b079209cc0eb406b8c920b844dc86591112430202bc6bd03ad00e688a8f57000600e40358057025a035a011c0230c21035e06f87390a62151c27784eb098a2d641ec8b7a80af000c7988b1b08920d1c38f82a700ae427c391872f080e035c070821080af19347ab83e3222a04b47988231068e1c7c06f80570bde1bf427680e300462c045bd895b1721008e01188b907b22d82071c723029d015e02b860d173649c45cf40df96de2dcc9388af880d701ac01ccf57222a04b458d844900660d1c340871f01a617f401c872105da0c5c38c85310986096c27582430b9e2daa066c8ad165103261cb8b2880732c6c06980031eae15444c083e30071004e00981d50d0d03162a78aa6816b470c308835516e102be27183d923c2065495940938a821bca038c5790afe1cfc08d8759125101be23b86bd03e9019681b81d680af2c0457b84150c1d00e627980cc806f064494d40238c2244f41ec8bd280270d1c1c6914d004605e2003c3b303f6038a001d115000608a4798400394e6000a002c09316d5000e0028f73000a08347988003000a001c1948b1b07660cbc2a2817b02f20d6c02a865f0025001e0028f73000a3cc400382dd05d6442c2c08261222a0d6c00280030a8a05e47788390800f00147b980050006001c2a2865480274aa406f854502a20e42003cf311636001c1d6800506b608c400185430a8a04ec0bc855d02b2162c55c8391056e0192003d1d7000b000c7aa8007000a1a8422180131636016c01c8673222a001c01c80130192092401b9125000a0ec41db8b1b01e206bc23384b5095a16a201ccb1b222a000c002800700260edc0b5815d00720d6c02a86a1249a04541d8871f018a3c6c110811c80730ec41db86a1249a0d7406285288027001c01b8005065e0ca458d8013224a015c1b1835f05d200e4037846680af004c0038329065e001401b8f5712663cc402a805700df156c84d4057a24a189c2334013a22a001c1978329163600dc00183ff0aae074c38f8f3100aa0d6c12981f7028605e2003c007002601c408b4013963644540018037000e015c02a801307fa155433b9029015d015e00183fd0289004e38f801300aa0d6c122811d0c4618dc1594013856a) (q (ReplayFast.packedGroup 6 0x4c007821f0462066c0ee809d00420f040028591009609cc4e880198026116400c892f165a135200ccb750902008c5d04005843e00240378013013a07741e0819b0042003c054808b0cfe04a40e8800500321afc08b4019801201bc34d800f04620adc37c9111061e0b5428f400583ce004c50b869b093a04ac7fb85bb0aca1a4424487130e1a006405a85251302096c2ea80051d9102d62a881650a5d02a60458593015218ec0c28129033502a635080a9033501be0c8800880971a6c346806e801f1c6c10f800f0b1a449c165400f816a06bc128819b00a2015402580210e3600243a583c1025609cc947869b0cda27441598c73001e1d6a05ac1af04a219b40cd805100aa012c10f808b05961a6c04986bf0e72151c05a41af81ae3cf20cdc21f04ae004c95441238b520e32083ca6f020e0b52030d1090e2a0182023c5870d3a108c02389150c6a1c2438985d70245065638583908323035c128418793ce271c93889e2800b00145c841838b0a145a0bfc103177d006612b8a17003105f631d882c818b1804062417b84ee3ae2062c661018905de099814482e31c6c5a240cf87b2033a0b6c65b00f105ae2ce886d1f861d220b4c9df15fe0de454c41618c6608dc11c8a1282bb05740be83f719dd05761418271051233e20acc30b1755033e3088357019d05562998150804b014401241538c9e2dba0a8c59d149e21b20a7d13d02972d841ec8b6e80eb05a403a85ec828f153417641458476025a0a1cf9d15390506075869709261732043c08b010e0bd2071c0e302ed04e6361862480bf164c02f40a98b2602a47564131830a18fa091c69d1e3a1a4484780a3002903be34e859321e2011a02fc05f01de061c09c81b281df24c48b082c90069017e0a08730808f108c412403380660caa014c029026224ec014c003005219743288371017e011c09189b08053017c00980290279017e49d802981de017c01440ef828e1cb40a28003028614e4077414580261cb40a2814780521cb428280be828b1ca4331405f8ef202fa003c20f050a16a4003404589a246fc3bc871d0d3a43fc51589c1008a063c78880ff00bd050e1b88a2c82770b1c01e404589a2011426040d98b0a036408ac42300c212a43898114826f0b1c873833d22b616a2083c6a9056e4582014c029020e04c6009813c820f000c0144105861e07ca014c37506e229f4082865d0ca2011c0148729020e048c98e41078c9a270c0838250823b2b2c50b410597ba0dc40148231020a470c54f410586e2047408280e8823b00a4118860d0be22a72082c11f017d025e11e860c805300a40828f31012d04160148013127501e635885f125ee44f2014c0291e6203a2014c11d00f21cac05f8371026201e40098029020a04ec54f920907aa14c40098629026e133c27a413b8d3604de0098baf00820e541c48a96826300a40098a9880f31cb40148079017d047e34d811e82471a6c54e811f8cd2181a08ec37100262a6a082c0bf005201e41b8810480f30cbc326804700f21a6c25941058052004c39489a50e5900a601480be80f301e419682b480eb041425e402980521934023811d0bf6476403a411d80521ca41f580290c9a011c34d8993065e2f7c15691111dd609ac35f801f006616f2014c0290d522bac8eb4029805247647b9820d23ae0e541ce872d0a621d242cb85e70bd61cf437882df08a100a68ec91d71ee60ccc1ca820d0e5a14c48da85eb095e13c40ef845100521c5c38889a30245046e0098f76822f254c33240d181a20dea08ac4bf090611ea085c061067a10b2083c98b0d7a26fa080c40923ce287a078c42904090226044808d0af503be1bb8371137503a61b88ae281cf179c1d781e30b85038e5df810102e9037e2fd8af081af004c57940d38d26292457840cd846e1832065c01304ce4b4456140c981d23c72062c2c70da902d60cb8934815f0c548a0406f82561bca032c065169901b601a842b022101ae2f8861e80cb1c4c4a040578d3a428a026c1890a6e052a01ec38b16d20e7a01cc54d154d00de28490c0802729cc009402b8312161c26e842b0af9008e277920109d1004e001871f12ae008c009858b00c9004e58d84490046255c00180570006255c0118b1b0892004c38f8681068e00c484f8639092e00cc09b86a900560f2c7ab81d70d962a9c037852301e100ae1a3871f213e0f345ed81d7126218e48bd40138006004c011858b12ae1c7c03240138056008c58d8449006644547988f5712ae0d1c3408003007200dc07088db0ac201340eb893100263c3c15389b902d200f455382ed0d9500f63009115025a00c41a38b1b0e3e2604035870f07a601bc1ea84f3007901ae4c0864704b63b8476b8e411d6a3a8430d83a9160500de0188347006e161426e85770b82126402bc93103ad013688a8531007200ac011812d163611240198f5712ae0d1c340800311b615840eb89310c021aa4026870f07a60f5427782d90e89013658d844912ae008c0158f57068e44547bc871f078a119c2a88c730f1d00e658d9115089200c41a38023000600e40b6807902be01ac293929b006e013490a85c88073000c3408957163611240118039222a00cc08f802b00620d1c02b806b006e16142bb852102f22194425829303ad01ae46d8cca80af00ac58d844900061a044ab80230072) (ReplayFast.packedGroup 6 0x2c624480b7209e138405840b788c202ec88f40a99b1203cc3de40a388ea49e42838c330f0d027622d81210975025e38d8224812718ec93a409193e24b5c5f8408783120fba03ac0ef001101ce298853a80db063c036406b868e00f200dc73f0116006c04680870ee1017e07084bb252a29a2025c48b04c501161828202804726b401182350cf62892011ca0b046a29da010d27501920352003c0bf00ae00840038b6700960d044638093000600445d08045148608ec02f839500d62e641ed8f7316ea12041878749004607cc2cb8531042e25ca035c23b093e0e243a48b8f0b2e16741ac8019025a11a44268b75058625ca02fc0071742012c02b8093000600440108045148608ec5b391d709722e6405b88b9174e017c72e83891f8204745c780191d761c940f6848080bf08ec1cd88c51182127c2d083b1061e07cc36e82db0e8602443d585d2808b0c844e98f9d0e8e44b45d386a911e62eaa010c04b000e02fc1a080571742024c46380030022017c5ba858f07b62e640358359025a01cc00c868f14a62eac354869d008a2e3c01083c3217901ae118823b14860c8435282f31bae0adc6008baa80bf0d04001801100d64ac402f8359046208ec3048a43192e13dc19086a517320bcc6eb8cdd056e300202fc8c7025a0d5c099893f12e617bc2f9805e80d7000c00888c700ea01ac0968357026624fc8e18ba712e617bc02fcbab0b2607fc0dc81b300be028c0984075828a025c521823106421a946eb81588097001c0498003017e2a8a003c0930006015c054864d000e01d439092d71eaa476c54c809d00064b5c4d88f5500321c848ed8a990b3a217418783132162284c54f81390095027616986db15221aa43568a9f0bf61a7406940758126001c054805700062a74326806b1535001e0038f550031001e049800725ae084c298854f02d60dbc4ef400780ae024c1a0800700ea02742a7854d16d613148f08b90813b153c5c940758a621714428854d173602745b7402d8a9a2762003c00701263d4c38880a909fe000c3388075173616743a287490d5200b41ca836506ce24341c5838d0c5e0ec4775914d054a37b203ac00710a2015a003c4ff018a024c054864d00ae19c40038b930d62031a003cf530e1e08342c4821b018607f42458037055201d407391bf000d031602b80c5012602a41b7864d01be2e4c4f184f7040e28f44b681771735037e02b86b1012602a43268057018f1d1c1ca83b1061e1b6a054c0930e661c8c00c91dd0006015c8a280a9153a214454c40c596da2dbc0a9806a8153024c4a391450e661c8c00c87390a6202a40b58b6a81534514399872300321ce429891dd013a05ac5c8409d898a05ac5c9834123c1024e02b8093013a02d405480c51c12006405a914515fe0dbc4e3887510f216740638af90a6613143a287490ba2240464786b30d6a0d0a063d14515fe051c4288b02818b0db404e40b586da0dc458440a98c9a02741b6836f138e19ac5808b0300d71ac47ce836500d5027653e837306ea26c4551809d0cd649c454e409d86ea2a8c1cb9145153202a42a68547013a2a4a054cf190285024e009813d01260dcc4f480b513be153c8ed80a90e7102d604983730026061c009813d01260dcc4f487211ea6004c2a6854713b202760aa80188127004c09e8057138e2c24580816d0cb62c0c39091db15fe027451382370626024c3568b050bf61b7c24f810715ed0276009813d1612015c4e38b0102da2c0c43d8f31048e093c2db85fd049e091c390871f1ec23d7c1a3811b062e031438c909f264a250c3634093802629bc4e3405780ae024c550405780ae0dc45d64057813a2e5c02b8f551f82006204ecb9f013a2c1c0018aa10a9e084c39c8ba50c9a19c427b81bb148102a6390867080af2e7c02b8ba90be60e5c5838003154202a4520823b12be1c44390893d1749015e1cb8b0700062a8438d80b512e2031c02b8a030b1608545b98b97171a131c5108c8e818f25c45b28b9f072e2c1c0018aa10152290411d8395020a0ec205ac395016a411c0638b8d0946062425240c7818e131c2668b730e6a0062063c0c711c62dca063c71b173e0e5c58381cb16ca0e540639101172d031e51091d0816b1c6c5cf81cb0b0e16442c68b8d16e6071c5cb84c7144213a2054c397160e0e5486d89e700060dbc550409d81260db455040938026000c4f38373160d00868b88ba68033008400c8a9480432dec0108b7d06de276c1b8836d17062bec0378b81117208c411d8a350642024c6eb8b7e812700845be864f0d5501be553866d21ee05bc242405b8cda00fa02cc32f0cda016c3a040518d360b1c194828106760954969803300a2088c1a6822102220cf409b924680971a7c56b8a4901bd008600c8a950042276c1b892d71705008600c836f1529006600989db00060dcc57d401186e2003e4f4836f154500160078383070e012c00480050116066c02a8051002206c400c86f11f164a6a00cc69b0032024c06386f680331afc0cb400f8152012c004869b000a003c11880210d7a15b400c8672804300840cd805500a20f02010c19b00b2012c0048191000a0a9402580090d361bdc002819b0042087c00981dd0cd202a402580090d36003c118812b0d221c4c27d8019975e0062002c005009716340cd82010cfd001600480a900de)))) (q (q (ReplayFast.packedGroup 6 0x3648828922806f01fc04192d91231007688e80190e72001c33680250e72001c001866d00da01943268f530e1a084c00e8a99006e011c2f88075819a284a01bc59d0006224401b84c9153d01b600380470e721934032866d004a08e489e406580ca01b40124037806e049a036c36f00e100de028833d0d96239a00ec7390cda4474106806d006e00742c083b3081e030a038c21300062a72036c20d04261ce488e85eb076e4064305406787623dcc1ca8fc115310196553800680c7193c02b405f81ae314202ec05d1a2609f4737405d84ee146202cc6a30cda2612008c3510021014e24880f0809f150c00ec54f0bda179c01b8eff09e200740f0815a804b014c012802100b216340d2850b1b560804245804f030a06247ff405980a600644ef8fc1004a0e541cb91ab138d00b63678006804b0164012802d138e03b445640598032014e7aa8020804b00b44e3802506da26c2012c0210a9e00940e7402d804200b42a7802d0042014c2a3801880a7277c49680031362014c81a89d880a700b42a68020805b000c01082130e72278c3268007008e00b410690eb02c244f2016c0210426278c39c8007008e17c43268f550032000c07687490c1a0e546418632804b001c029802113b21cd4016825125a626c4118834106da0d644e3812d004a36346414053805a26c4496823102663222016c003000e24b44e38231008e0e5c01680530d421a6c4eb92c313c900b601089d9005a1cd40a4911b00324c5c4ee40538006271c3a386a900b2014c61086f480b3008432686670a19014e00189c7004207ac8a289de8043008400180111361011e02580471535012e009800313c20dcc5804047800e0db41b8836f16022e8406a89e0807702ac07f805f0bb500d61a3813a805f4b447758280804f1c6c02c40259eda1534071870f09f1008e5248f7705e5008609e89e8803f019c00a86a1003e161403a8189008e00ba00fc0150b0a1a848858067003e108c010819b1fd6009c011401f802a1614350910b00ce3fac00f8025046600be3a0870b1e7d009603380150b0a1a848858feb2146008e35080231236119200fc5850d42442c102801e80471a8448d802508d900562c286a1002a0084011910b040a107c1198822804700545a58585004600bc25a818d006a012c2bd402f8c76008e350858508d6019c00a80210046014c07e86f70df600bc315803b0aee08bc068403b8d42161400a859711361d04385838a80431a842c2842300ca072407a908f0d2a01b40c687130bba18ec2bb809f004100d60c68c810bf100be350846b0a7e014a011c189032a13f200fd0f10aed00563bc85850d42442c01a842300ce008c3a0870b1fa6236c1eb841d025e005420f870b11b615bc00f85492535007e385892b003e022c31d86cd0cd20f9c41688650b4e04fa011c5730e821c7c10240158d42019c01a8423059608b40179219083e107404585850076017428083b5096223942d7823f0d9a00542ab862101fa20b482c86470e420e7c0ad80b9004601a202ec067006a108c2c286a1083e00ec165841d00ba1bec4a4822d0456007c2c288db0ade170407e82a307ce20b202ec067006a108c2c286a1083e00ec165822b0116236c31d403ba1e201c201ac6a10b0a1d0404586a10b0a1c242fc80930e1216142fc8035095a12d42b740358e12209438e871f219a063c5e180670f4a0e1c2c2871b01161a843678553086e014c23280e501fa03ec04f86f70df603e4044867904e60b2401a83b90ce609b401d808d00c6017417b8c911932324c64d82ff010a11cc0e08ff280c731b46328c6718d631a4042847300c602a2046c75f0ece1f943e284171976362465f403b991a318c6568caf0076167c237841681131c7459882ca80cf1a842c2808900ce18d414687411122249c04682f905e6029400a863b0ded023603386a10b0a1d0414688910c6a022404682e301250236385859711f5019e04486a10b0a15cc20e80670e821c2c49388db072215bc05284b50121019e044841f083a15cc04685850d420d3c46d83910ade159c05282f902fa007403340898b0a022404c85850aee1c248354099822a0a3410240918d420bd417c882d058a1762027c1b5009e03fc05b40558176438c798911500aa4aac05d809101323ac41b28e76813302ec88a8091018a09dc0598099067d02ce88a8f3100aa02ec96690e3012202cc0ec8119017e44744ea40c5a22a3cc402a80bb259a438c0488e810746031c05f80c4818f031c05d80910165031e0ec911d023103164ea828702be02ca05fcad5017102ee94880bb068e00f405d8f310e0a4c442c1906102f101ae925806a81771c1409f80bb017e030e88e807b003a01246c68174817f07541cf40bb873e4a440ea817881230e64109826880cf019c48d40798122031c03c409181862c7a03cc9f1017e02ec58f92d70122294402d807917dd02ee4f8801306da2ada048c0c9156e034c0628bf506de024405d8bee817f2fdc1b88377017d03160618b1f018a004c55b80d301ab4b5c03740d386e22fda062c9f1018a03260618003163d031e00180c586de2ada061c36d06e602fe55b801313e1021e2c3808680f32fc45fa80bf00f2294205fd1b713e2004c55b80bb847622e203ccbf10c9e02ec03c89f08177436c1908395117208c48968dd717e5) (ReplayFast.packedGroup 6 0x2d9c1b68b09012a0d444638011175e43dc1ee839503ce16a40d0874900a604cc2cb81a316e9007600f8b67001600840098aa3021e011c0928109019e2dd200bc34d07e100560948256801b002c01240018002005a005c0070016000c1bb83731612002c0068711002a1ce459a8f4f002a002c00e80cb03c90076005826d04d203dc019870500d50056006872f00161c8c018837304da2be400a8aff1952015200ac0151e9e0dcc58185f1001600c457c864d23aa144457b40158096002a006c00b00963d3c1b98b031ea6151c00c800b23b60dcc57f859d09922c148db8035144d002e1b7837314fa0034326836f003a008c023810106de0034005801d04da19cc01580470046094400a815680470dbc006826d003a19cc0158f55001619348758329030600bc01182cf07c608c402e814f00ce2b1a00ec37704da0072011c26d06521a8c13c8023107a0572006c37704da003400ecf4f001d0036136826906e60dbc53e826d001a1a8c12880f71552040c03d804902fe20f4350836f06ee002c20183bf003a00dc5d38ae700e2287c0a581671be1007607b8aa9075a058c022828b00d100361b7837706e609b453e800b001e09b401f8251155203dc0bf833300f60124201883d0e3600747aa9145249205bc54c80371592003455d403784da097401b8653008d00de1288e531b3a37640cc8e2c80673cc402f90e2806344d47b6402b8a9a0072005c00b003a00c2005c0310a9e002c7aa864d0056001c00c8f4f06de2a641368599008e217454e85f109922a7c03a8051161d00c61368377001d002e13680e9001e3d542a791dd168200c41368269001500c61b7831c801700c413f8271001639a2018cea505160a541488e511a0a3c3c73c402b86de00ac0018a9680570dcc57e400b81b63a94787817a800b001465b400180020dd40058003000200a41b8886880170004005885706ee004c419400b86e20006005800100260db442d400180020dcc01581e703d620ec4628001010201fc018883921da067c29e8830806323142c4804e80570004040807f033900060008820801b14cc15d400b805621e2000c02b0002224c005887100260dcc421400b805600041b68892800300ac0208f610002002c018800d223a019404080850ac623ba006cf610e3600342c8807880630db4430400d8002151c453803711410006000800900620034504400b8002002438d800b110200c4006924880630d1c026400b9ec20204042800d0ada434443e4001812e018403f80850062020c6d182c706020e1c6db818500da00cc2cb80010b7e01dc245808b1b7a127c1cb888e800301fc0428301030a064c58784450356069c0008d7f00160304042807f0b7e2d042458dbf1b7a0f8c0218db8806700c4042807f00c237040418da3058e0c041c38db7030a3d84036807d161e021c01985471b7e1d0c6e2848d0d8a36f422985c702d101f6018808500fe01846e080831b460b1c18083871b6e01b40d38089012235fa019c06d017a02941cb888280633d8403680610016020403f852d00660b1c5388a6d111610cc21882050062038404d815b00fa35bc6bb8d6d1ae6028c6b0407d80da01f2019cf6100da01841378185073e00cc538820500fb0234049808a806701f406e833b058e2434872826f0d12124c0c2810b064600ca048c081010a01fc04187431b8a12346de85cb11ea365c484408980c201fc04283010106368c1c38db7030a0b1c036807d0b7e021c6e08b0f0ace069c6d88d7f074e22042cd8882810f01fc04286c90b7e37143a18dc080f300343a0406d82e2161c587808880c302b4040808500c21a8c40d8a0900da232c87c88c880db01b40408085010e23d48688078810f021403f806525be2362036c091120901860368087013e028405380ad010a020c0308883013244241a3836d1531018603e808101060294884869f00c20b1c38a834f224203ac70f838f0282157c70685cb1c41029604290df1192370c467409f8102021448590f911fd021e04f8057015a021c042808321be4414467409f810a020c48580870133441448440778102232c484807711e9024e04080850106437c48f8d9711fd024604088df232223e2046c08501062424882890a8117021446888cf1b8606244644089914e225c86f805680db06a40d6871b0e820bbc1b1800c80831c6c04080850106163403681a500820bbc17380891c3a06a404540898b1a2c3c227850a80831c6c52c8b450b1a0104137836101120d8403f808314e2222c5368d9f0bca244444b4041834a0b94798804081170d8c02040898ae636aa036c02b0082004c03f808310f22124012831105ad00ae01588c50a9e0072020c00d034900ae01588a70082240c032c081010a43e2020c8a11eaa00742a68037810202148688ee911ad00ae01588a700061c6c020803724922082020c01d0a620034020885b00da3d540b588d6806f000c006402b8056248c00180371056161c0408085001206240c592dd124a49a42a5870b194a236c24885c88057000c01b882b121e00ac07788d3001a019486f892480cb06242c3807d0102021403f80830e82205c3858ca3194a31d42488123066a03f407f86f6806f00dc0018870806f019401b885280cb01b403288e880db020403f90ec80cb243c042807f0106049449290d911a6)) (q (ReplayFast.packedGroup 4 0x2600280131426002402b8063015d00260098001154e3d542a785310032054454c40058016001401280070002184c03740058002289c02385f1000a29f48db81bb04760094031860f06824a2c1ac84e500722be2002c047144e004c0084003800a003c01680570d3600240018a9f153a43148ce4011a36e0092007c001005a3d3c02b4009808e000c004836d15ee1a840034009801a000401680570cda000c00487330e721c8c2988039003205440a68af88013000401680570cda000c8a2836d15fd000e0168057001a0354000c0470052001c0048001171e000c05a832919063dcc1ca83891731000e0018b09000a0432001c047148600045c7800315460d0411d800f175617cc00a8b670c0a00649618b75099e0dbc42f80210e7e004200ac0471486003c0018aa304760d043bc808f16ea25cc0998358801f011c0018aa304761a6c007811f174e17c4008c04700022e3c8ec8b990b3618344a68744801f000c007400180020026551800580260032000c01d1486154c1a880110326161c023823b003e06240028009002e0054222804711822dd424083e30c1e26f470885f70bea044c09a81811f1a0002002c189003e008c24083e3005600140ca402b89c214ec298820105e212dc8ff4023803e1c740398172802325cc00e8a43003e) (q (ReplayFast.packedGroup 2 0x14005836d004a004c54e4001800a22d400180010016001c0138024800b002400286130002002c003802500b23dc40db4009800e00340048001000a004c02d8059064a06dc12586bf0006000438d8741058e0cec01e801b08be03fc058803b013a135a004c0050016168c0124005801a011c004836d0009) (ReplayFast.packedGroup 0 0x3c00280011606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35568 : (runProg 6 (evenMask 217) (s35568,get4 s35568 0) p35568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h63 h64 h76 h87 h91 h93 h94 h100 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s35568 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),(R Z5172 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1813 u100 100),Z5779,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2550 121),Z7263,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4439,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z980,Z5342,Z980,Z980⟩,⟨(R u7 Z1995 7),Z6070,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7601,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z365 71),Z4642,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z6813,Z2194,Z2194⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z624 u29 29),Z5018,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5677 u36 36) u100 100),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u126 Z2377 126),Z6941,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4075 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5204,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,(R Z5804 u114 114),Z1903,Z1903⟩,⟨Z2640,Z7340,Z2640,Z2640⟩⟩,⟨⟨Z287,(R (R Z4483 u36 36) u100 100),Z287,Z287⟩,⟨Z1006,(R (R Z5360 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2050,Z6214,Z2050,Z2050⟩,⟨(R u126 Z2812 126),Z7627,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4714,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1219,(R Z5611 u114 114),Z1219,Z1219⟩,⟨Z2234,Z6857,Z2234,Z2234⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5049,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R (R (R Z5696 u36 36) u100 100) u114 114),Z1606,Z1606⟩,⟨(R u63 Z2409 63),Z6975,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4179,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z887,(R (R Z5255 u36 36) u100 100),Z887,Z887⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5838 u114 114),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2660,Z7483,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4505 u36 36) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1047 u29 29),Z5380,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2082 u100 100),Z6582,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2857,Z7801,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z477 76),Z4933,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5632 u114 114),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u76 Z2272 76),Z6884,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z713 7),Z5084,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5727,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u127 127),Z7024,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4283,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z5283,Z940,Z940⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨(R Z2689 u36 36),Z7541,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z331 71),Z4573,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1106,Z5399,Z1106,Z1106⟩,⟨Z2131,Z6751,Z2131,Z2131⟩,⟨Z2905,Z7849,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z576 76),Z4989,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1339 u94 94),(R (R Z5658 u36 36) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6901,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3352⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,Z5758,Z1756,Z1756⟩,⟨Z2495,Z7151,Z2495,Z2495⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z801 76),(R Z5179 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1817,Z5786,Z1817,Z1817⟩,⟨Z2576,Z7291,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4453,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z984 28),Z5347,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2010 71),Z6098,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2757,Z7606,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z369 71),Z4659,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R (R Z5596 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2212 u59 59) u171 171),Z6817,(R (R Z2212 u59 59) u171 171),(R (R Z2212 u59 59) u171 171)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u93 Z635 93),(R Z5030 u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1490 93),(R (R Z5682 u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2386 126),Z6953,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5236,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,Z5814,Z1911,Z1911⟩,⟨Z2645,Z7416,Z2645,Z2645⟩⟩,⟨⟨Z291,(R (R Z4488 u36 36) u100 100),Z291,Z291⟩,⟨Z1015,Z5365,Z1015,Z1015⟩,⟨(R Z2055 u36 36),Z6306,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2825,Z7632,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4905,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,Z5615,Z1223,Z1223⟩,⟨Z2238,Z6867,Z2238,Z2238⟩,Z3071⟩,⟨⟨Z683,Z5066,Z683,Z683⟩,⟨(R u28 Z1623 28),(R (R Z5702 u36 36) u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2423,Z6979,Z2423,Z2423⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4207 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,Z5263,Z901,Z901⟩,⟨Z1951,Z5843,Z1951,Z1951⟩,⟨Z2664,Z7490,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z314 7),Z4523,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1067 93),Z5385,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2091 57),Z6690,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7812,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z482 76),Z4942,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1270 121),(R Z5639 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,Z6888,Z2280,Z2280⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z720 7),Z5116,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5734,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z7032,Z2461,Z2461⟩,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4291 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z968 u87 87) u91 91),Z5289,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1973,Z6002,Z1973,Z1973⟩,⟨Z2699,Z7564,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z337 7),Z4583,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z5404 u114 114),Z1114,Z1114⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6762,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z2914⟩,⟨⟨(R u76 Z583 76),(R (R Z4995 u36 36) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R (R Z5663 u36 36) u100 100),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2326,Z6920,Z2326,Z2326⟩,Z3359⟩,⟨⟨Z768,(R (R Z5136 u36 36) u100 100),Z768,Z768⟩,⟨(R Z1763 u114 114),Z5764,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2504 u128 128),Z7171,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,Z5195,Z808,Z808⟩,⟨Z1893,Z5792,Z1893,Z1893⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7312,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z263,Z4462,Z263,Z263⟩,⟨(R u28 Z988 28),(R (R Z5352 u36 36) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2018 71),Z6126,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2766 u125 125),Z7613,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4679 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,Z5601,Z1193,Z1193⟩,⟨Z2222,Z6827,Z2222,Z2222⟩,(R u121 Z2957 121)⟩,⟨⟨Z647,Z5038,Z647,Z647⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5687 u36 36) u100 100) u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z6959,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5245,Z864,Z864⟩,⟨Z1921,(R Z5823 u114 114),Z1921,Z1921⟩,⟨Z2649,Z7440,Z2649,Z2649⟩⟩,⟨⟨Z295,(R (R Z4494 u36 36) u100 100),Z295,Z295⟩,⟨(R Z1020 u92 92),Z5371,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2070,Z6334,Z2070,Z2070⟩,⟨(R u63 Z2830 63),Z7701,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z458,(R Z4915 u114 114),Z458,Z458⟩,⟨Z1227,Z5621,Z1227,Z1227⟩,⟨Z2242,Z6873,Z2242,Z2242⟩,(R Z3118 u128 128)⟩,⟨⟨(R Z699 u94 94),(R (R Z5076 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5712,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2432,Z6986,Z2432,Z2432⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4233,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z912 u114 114),Z5270,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1955,(R Z5854 u114 114),Z1955,Z1955⟩,⟨Z2668,Z7498,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),Z4543,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,Z5390,Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z6715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2884,Z7820,Z2884,Z2884⟩⟩,⟨⟨Z491,Z4948,Z491,Z491⟩,⟨Z1288,Z5647,Z1288,Z1288⟩,⟨(R Z2289 u100 100),Z6893,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3319⟩,⟨⟨(R u71 Z733 71),(R Z5121 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5741 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7088,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3586⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4307,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z972 28),Z5296,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R (R Z2715 u100 100) u114 114),Z7581,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z341 7),Z4606,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),Z5412,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,Z6795,Z2164,Z2164⟩,Z2923⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4999 u36 36) u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R (R Z5668 u36 36) u100 100),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2334,Z6926,Z2334,Z2334⟩,Z3378⟩,⟨⟨(R Z783 u12 12),Z5150,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1788 u36 36),Z5769,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2509 57),Z7207,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3927 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z819 1),Z5200,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1897,Z5799,Z1897,Z1897⟩,⟨Z2620,Z7332,Z2620,Z2620⟩⟩,⟨⟨Z269,(R (R Z4474 u36 36) u100 100),Z269,Z269⟩,⟨Z999,(R (R Z5356 u36 36) u100 100),Z999,Z999⟩,⟨(R u71 Z2023 71),Z6146,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2771 u125 125),Z7621,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4687 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1204,Z5606,Z1204,Z1204⟩,⟨Z2228,Z6834,Z2228,Z2228⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z663,(R Z5043 u114 114),Z663,Z663⟩,⟨(R u63 Z1563 63),(R (R Z5691 u36 36) u100 100),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2402,Z6967,Z2402,Z2402⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4151,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z879,(R (R Z5251 u36 36) u100 100),Z879,Z879⟩,⟨Z1925,Z5830,Z1925,Z1925⟩,⟨Z2656,Z7464,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4499 u36 36) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1027,(R Z5376 u114 114),Z1027,Z1027⟩,⟨(R Z2077 u100 100),Z6430,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u63 Z2840 63),Z7730,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4925 u36 36) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1231 u87 87),(R Z5626 u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2254,Z6879,Z2254,Z2254⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R Z704 u94 94),Z5080,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z5718,Z1659,Z1659⟩,⟨(R Z2448 u127 127),Z7010,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4266 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z916 u114 114),Z5275,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1960,Z5864,Z1960,Z1960⟩,⟨Z2677,Z7516,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z324 71),Z4559,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5394,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2123 121),Z6723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7831,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z526 76),Z4981,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R Z5654 u36 36) u100 100),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨Z2313,Z6897,Z2313,Z2313⟩,Z3325⟩,⟨⟨(R u71 Z742 71),(R (R Z5128 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z5753,Z1729,Z1729⟩,⟨Z2485,Z7105,Z2485,Z2485⟩,Z3642⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4423 u36 36) u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z976,Z5305,Z976,Z976⟩,⟨(R u7 Z1987 7),Z6046,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2719,Z7585,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),(R Z4627 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R (R Z5588 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,Z6807,Z2186,Z2186⟩,(R Z2929 u128 128)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5010,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1405 28),(R (R Z5673 u36 36) u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2344 u125 125),Z6930,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3386⟩,⟨⟨(R u76 Z791 76),Z5163,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1802,(R Z5774 u114 114),Z1802,Z1802⟩,⟨(R u57 Z2518 57),Z7224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,Z5174,Z798,Z798⟩,⟨(R Z1814 u100 100),Z5781,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2551 121),Z7284,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4443,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z981 28),Z5344,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1996 7),Z6082,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7602,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z366 71),Z4643,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R (R Z5593 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6814,Z2198,Z2198⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R Z625 u29 29),Z5019,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1484 93),(R (R Z5678 u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2380 126),Z6943,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5205,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,(R Z5805 u114 114),Z1905,Z1905⟩,⟨Z2642,Z7377,Z2642,Z2642⟩⟩,⟨⟨Z288,(R (R Z4485 u36 36) u100 100),Z288,Z288⟩,⟨Z1008,(R (R Z5361 u36 36) u100 100),Z1008,Z1008⟩,⟨(R Z2052 u36 36),Z6246,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2813 126),Z7628,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1220,Z5612,Z1220,Z1220⟩,⟨Z2235,Z6858,Z2235,Z2235⟩,(R u121 Z3047 121)⟩,⟨⟨Z679,Z5051,Z679,Z679⟩,⟨(R u28 Z1611 28),(R (R Z5698 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u63 Z2411 63),Z6976,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4183,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z891,(R (R Z5256 u36 36) u100 100),Z891,Z891⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5839 u114 114),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2661,Z7484,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4506 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1049 u29 29),Z5382,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2083,Z6594,Z2083,Z2083⟩,⟨Z2863,Z7806,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z478 76),Z4935,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1244 57),Z5634,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2274,Z6885,Z2274,Z2274⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z714 7),Z5085,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5728,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u127 127),Z7025,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4286,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z5285,Z947,Z947⟩,⟨Z1968,Z5970,Z1968,Z1968⟩,⟨(R Z2691 u36 36),Z7543,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4574,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1108,Z5400,Z1108,Z1108⟩,⟨Z2138,Z6753,Z2138,Z2138⟩,⟨Z2908,Z7850,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4991 u36 36) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5659 u36 36) u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6905,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3353⟩,⟨⟨(R u71 Z751 71),(R (R Z5133 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5759,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2498,Z7158,Z2498,Z2498⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z802 76),(R Z5181 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1871,Z5789,Z1871,Z1871⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7292,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4454,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z985 28),Z5348,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2012 71),Z6102,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2758,Z7609,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z370 71),Z4663,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z5598,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2217,Z6818,Z2217,Z2217⟩,(R u121 Z2953 121)⟩,⟨⟨Z638,Z5032,Z638,Z638⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5683 u36 36) u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z6954,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4115,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z5239,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,Z5819,Z1914,Z1914⟩,⟨Z2646,Z7417,Z2646,Z2646⟩⟩,⟨⟨Z292,(R (R (R Z4490 u36 36) u100 100) u114 114),Z292,Z292⟩,⟨(R Z1017 u92 92),Z5366,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2058,Z6318,Z2058,Z2058⟩,⟨Z2826,Z7665,Z2826,Z2826⟩⟩,⟨⟨Z436,Z4908,Z436,Z436⟩,⟨Z1224,Z5617,Z1224,Z1224⟩,⟨Z2239,Z6869,Z2239,Z2239⟩,(R u28 Z3091 28)⟩,⟨⟨Z685,Z5068,Z685,Z685⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5703 u36 36) u100 100),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2428,Z6980,Z2428,Z2428⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4215,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z902,Z5264,Z902,Z902⟩,⟨Z1952,Z5844,Z1952,Z1952⟩,⟨Z2665,Z7492,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),Z4527,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u87 87),Z5386,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u57 Z2093 57),Z6702,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7813,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z483,Z4944,Z483,Z483⟩,⟨(R u121 Z1271 121),(R Z5640 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2281 76),Z6889,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z722 7),Z5117,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5736,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z7077,Z2463,Z2463⟩,Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4298,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z969 u87 87) u91 91),Z5290,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1974,Z6006,Z1974,Z1974⟩,⟨Z2701,Z7567,Z2701,Z2701⟩⟩,⟨⟨(R u7 Z338 7),Z4590,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1115,(R Z5405 u114 114),Z1115,Z1115⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6767,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z2916⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u27 Z1358 27),(R (R Z5665 u36 36) u100 100),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2328,Z6921,Z2328,Z2328⟩,Z3372⟩,⟨⟨Z774,Z5140,Z774,Z774⟩,⟨(R (R Z1764 u100 100) u114 114),Z5765,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2505 u128 128),Z7200,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R (R Z5196 u36 36) u100 100),Z811,Z811⟩,⟨Z1894,Z5793,Z1894,Z1894⟩,⟨Z2613,Z7314,Z2613,Z2613⟩⟩,⟨⟨Z265,Z4463,Z265,Z265⟩,⟨Z989,(R (R Z5353 u36 36) u100 100),Z989,Z989⟩,⟨(R u71 Z2019 71),Z6134,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2767 u125 125),Z7615,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4682 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R Z5602 u114 114),Z1195,Z1195⟩,⟨Z2223,Z6831,Z2223,Z2223⟩,(R u121 Z2961 121)⟩,⟨⟨Z652,Z5039,Z652,Z652⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5688 u36 36) u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2394 126),Z6960,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4139,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,(R (R Z5248 u36 36) u100 100),Z873,Z873⟩,⟨Z1922,(R Z5824 u114 114),Z1922,Z1922⟩,⟨Z2651,Z7457,Z2651,Z2651⟩⟩,⟨⟨Z296,(R (R Z4495 u36 36) u100 100),Z296,Z296⟩,⟨(R Z1021 u92 92),Z5373,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2071,Z6338,Z2071,Z2071⟩,⟨(R u63 Z2833 63),Z7714,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z459,Z4917,Z459,Z459⟩,⟨Z1228,Z5622,Z1228,Z1228⟩,⟨Z2243,Z6874,Z2243,Z2243⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R Z701 u94 94),Z5077,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5713,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2434,Z6987,Z2434,Z2434⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z913 u114 114),(R Z5271 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1956,(R Z5855 u114 114),Z1956,Z1956⟩,⟨Z2670,Z7499,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z319 71),Z4547,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5391 u114 114),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z6718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2885,Z7821,Z2885,Z2885⟩⟩,⟨⟨Z493,Z4950,Z493,Z493⟩,⟨(R u28 Z1290 28),Z5648,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,Z3321⟩,⟨⟨(R u71 Z736 71),Z5123,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z5744,Z1706,Z1706⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7090,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3587⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4308,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z973,(R Z5298 u114 114),Z973,Z973⟩,⟨(R u7 Z1981 7),Z6034,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7582,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z342 7),Z4614,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),Z5413,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2173,Z6800,Z2173,Z2173⟩,(R Z2925 u128 128)⟩,⟨⟨(R u76 Z594 76),(R (R Z5000 u36 36) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R (R Z5669 u36 36) u100 100),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2336,Z6927,Z2336,Z2336⟩,Z3382⟩,⟨⟨(R u76 Z785 76),(R Z5151 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1789 u36 36),Z5770,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2512 57),Z7216,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3947,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z5201,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z5800,Z1898,Z1898⟩,⟨Z2623,Z7336,Z2623,Z2623⟩⟩,⟨⟨Z270,(R (R Z4475 u36 36) u100 100),Z270,Z270⟩,⟨Z1000,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1000,Z1000⟩,⟨Z2024,Z6150,Z2024,Z2024⟩,⟨(R u126 Z2800 126),Z7622,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4694,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,Z5608,Z1205,Z1205⟩,⟨Z2230,Z6835,Z2230,Z2230⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5044 u114 114),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u63 Z2404 63),Z6968,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4163,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R (R (R Z5252 u36 36) u100 100) u114 114),Z882,Z882⟩,⟨Z1928,Z5832,Z1928,Z1928⟩,⟨Z2657,Z7465,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4500 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1030,Z5377,Z1030,Z1030⟩,⟨(R Z2078 u100 100),Z6510,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2848,Z7771,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z469 76),Z4926,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1232 u87 87),Z5628,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6880,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u126 Z3204 126)⟩,⟨⟨Z705,Z5081,Z705,Z705⟩,⟨(R u1 Z1663 1),Z5720,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2449,Z7016,Z2449,Z2449⟩,Z3525⟩⟩,⟨⟨⟨Z88,(R (R Z4267 u36 36) u100 100),Z88,Z88⟩,⟨(R u27 Z922 27),Z5277,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1961,Z5866,Z1961,Z1961⟩,⟨Z2679,Z7520,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z326 71),Z4562,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5395,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2125 121),Z6725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7834,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z545 u91 91),Z4983,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1322,(R (R Z5655 u36 36) u100 100),Z1322,Z1322⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6898,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3326⟩,⟨⟨(R u71 Z745 71),(R (R Z5129 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,Z5754,Z1732,Z1732⟩,⟨Z2487,Z7112,Z2487,Z2487⟩,Z3644⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4424 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z977,Z5308,Z977,Z977⟩,⟨(R u7 Z1990 7),Z6050,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2731,Z7586,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z362 71),Z4634,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5589 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6810,Z2187,Z2187⟩,(R Z2930 u128 128)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5015 u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1407 28),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2345 u125 125),Z6931,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3388⟩,⟨⟨Z794,(R Z5166 u114 114),Z794,Z794⟩,⟨Z1803,(R Z5775 u114 114),Z1803,Z1803⟩,⟨(R u121 Z2544 121),Z7225,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,Z5176,Z799,Z799⟩,⟨(R Z1815 u100 100),Z5783,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2556 u114 114),Z7287,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4446 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,Z5345,Z982,Z982⟩,⟨(R u7 Z1997 7),Z6090,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7603,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4651 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),(R (R Z5594 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2200,Z6815,Z2200,Z2200⟩,(R u121 Z2949 121)⟩,⟨⟨(R u93 Z628 93),(R Z5023 u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1485 93),(R (R Z5680 u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2382 126),Z6947,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4098 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5206,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,Z5811,Z1908,Z1908⟩,⟨Z2643,Z7387,Z2643,Z2643⟩⟩,⟨⟨Z289,(R (R Z4486 u36 36) u100 100),Z289,Z289⟩,⟨Z1009,Z5363,Z1009,Z1009⟩,⟨(R Z2053 u36 36),Z6270,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2818 126),Z7630,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4723,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1221,Z5613,Z1221,Z1221⟩,⟨Z2236,Z6861,Z2236,Z2236⟩,(R u121 Z3058 121)⟩,⟨⟨Z680,Z5052,Z680,Z680⟩,⟨(R u28 Z1612 28),(R (R Z5699 u36 36) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u63 Z2413 63),Z6977,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4203,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z892,Z5259,Z892,Z892⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5840 u114 114),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2662,Z7487,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4507 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u93 Z1054 93),Z5383,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2086 57),Z6674,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7808,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4940 u36 36) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1245 57),Z5636,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2275 76),Z6886,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z716 7),Z5086,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5730,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z7026,Z2454,Z2454⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4289 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5286 u114 114),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1971,Z5986,Z1971,Z1971⟩,⟨(R Z2692 u36 36),Z7545,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z334,Z4575,Z334,Z334⟩,⟨Z1109,Z5401,Z1109,Z1109⟩,⟨Z2145,Z6757,Z2145,Z2145⟩,Z2910⟩,⟨⟨(R u76 Z579 76),(R (R Z4992 u36 36) u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R Z5660 u36 36) u100 100),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2323,Z6918,Z2323,Z2323⟩,Z3355⟩,⟨⟨Z754,(R (R Z5134 u36 36) u100 100),Z754,Z754⟩,⟨(R (R Z1761 u100 100) u114 114),Z5761,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2501 u128 128),Z7164,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z803 76),Z5183,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1879,(R Z5790 u114 114),Z1879,Z1879⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7295,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4455,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z986,Z5349,Z986,Z986⟩,⟨(R u71 Z2013 71),Z6110,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2761,Z7610,Z2761,Z2761⟩⟩,⟨⟨Z386,Z4666,Z386,Z386⟩,⟨(R u7 Z1149 7),Z5599,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z6823,Z2220,Z2220⟩,(R u121 Z2955 121)⟩,⟨⟨(R u93 Z641 93),Z5034,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5684 u36 36) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z6956,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4123,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z5243,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z5820,Z1919,Z1919⟩,⟨Z2647,Z7421,Z2647,Z2647⟩⟩,⟨⟨Z293,(R (R (R Z4491 u36 36) u100 100) u114 114),Z293,Z293⟩,⟨(R Z1018 u92 92),(R Z5367 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2059,Z6326,Z2059,Z2059⟩,⟨(R u63 Z2827 63),Z7673,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z440,(R (R Z4909 u36 36) u100 100),Z440,Z440⟩,⟨Z1225,Z5618,Z1225,Z1225⟩,⟨Z2240,Z6871,Z2240,Z2240⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z687,Z5071,Z687,Z687⟩,⟨Z1640,(R (R Z5705 u36 36) u100 100),Z1640,Z1640⟩,⟨Z2429,Z6981,Z2429,Z2429⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4227,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z904,Z5265,Z904,Z904⟩,⟨Z1953,Z5845,Z1953,Z1953⟩,⟨Z2666,Z7493,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z316 7),(R Z4531 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,Z5387,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6710,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7817,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z484,(R Z4946 u114 114),Z484,Z484⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5641 u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u76 Z2284 76),Z6890,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3317⟩,⟨⟨(R u7 Z723 7),Z5119,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5738 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z7079,Z2472,Z2472⟩,Z3583⟩⟩,⟨⟨⟨Z141,Z4299,Z141,Z141⟩,⟨Z970,Z5293,Z970,Z970⟩,⟨Z1975,Z6010,Z1975,Z1975⟩,⟨Z2710,Z7576,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z339 7),Z4594,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R Z5406 u114 114),Z1118,Z1118⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6780,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z2917⟩,⟨⟨(R u76 Z587 76),(R (R Z4997 u36 36) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2330,Z6924,Z2330,Z2330⟩,Z3373⟩,⟨⟨(R Z779 u12 12),Z5144,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,⟨(R Z2506 u128 128),Z7202,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3899,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5198,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,Z5794,Z1895,Z1895⟩,⟨Z2616,Z7326,Z2616,Z2616⟩⟩,⟨⟨Z267,(R (R Z4469 u36 36) u100 100),Z267,Z267⟩,⟨(R u28 Z990 28),(R (R Z5354 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2021 71),Z6138,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2769 u125 125),Z7616,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4683 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,Z5603,Z1197,Z1197⟩,⟨Z2224,Z6832,Z2224,Z2224⟩,(R u121 Z2962 121)⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨Z1553,(R (R Z5689 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2396,Z6963,Z2396,Z2396⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4142 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z875,(R (R Z5249 u36 36) u100 100),Z875,Z875⟩,⟨Z1923,(R Z5825 u114 114),Z1923,Z1923⟩,⟨Z2652,Z7458,Z2652,Z2652⟩⟩,⟨⟨Z297,(R (R Z4496 u36 36) u100 100),Z297,Z297⟩,⟨(R Z1022 u92 92),Z5374,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2072,Z6342,Z2072,Z2072⟩,⟨(R u63 Z2834 63),Z7727,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z460,Z4921,Z460,Z460⟩,⟨(R Z1229 u87 87),Z5623,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2245,Z6877,Z2245,Z2245⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R Z702 u94 94),Z5078,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5715,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2438,Z6988,Z2438,Z2438⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z914 u114 114),Z5272,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1957,(R Z5858 u114 114),Z1957,Z1957⟩,⟨Z2671,Z7504,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z320 71),Z4554,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5392,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),Z6719,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2888,Z7822,Z2888,Z2888⟩⟩,⟨⟨Z506,(R (R Z4979 u36 36) u100 100),Z506,Z506⟩,⟨(R u28 Z1291 28),Z5650,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2306,Z6895,Z2306,Z2306⟩,Z3322⟩,⟨⟨(R u71 Z739 71),Z5125,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7092,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4421 u36 36) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z974,(R Z5299 u114 114),Z974,Z974⟩,⟨(R u7 Z1984 7),Z6038,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2717 u100 100),Z7583,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u7 Z343 7),Z4623,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),Z5415,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,Z6804,Z2183,Z2183⟩,(R Z2926 u128 128)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5006 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R (R Z5670 u36 36) u100 100),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2339,Z6928,Z2339,Z2339⟩,Z3384⟩,⟨⟨Z788,Z5155,Z788,Z788⟩,⟨(R Z1790 u36 36),Z5771,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2515 57),Z7219,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3951 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5202 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R Z5802 u114 114),Z1899,Z1899⟩,⟨Z2632,Z7337,Z2632,Z2632⟩⟩,⟨⟨Z284,(R (R Z4478 u36 36) u100 100),Z284,Z284⟩,⟨Z1002,(R (R Z5358 u36 36) u100 100),Z1002,Z1002⟩,⟨Z2030,Z6158,Z2030,Z2030⟩,⟨(R u126 Z2806 126),Z7624,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4710,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1207,Z5609,Z1207,Z1207⟩,⟨Z2232,Z6837,Z2232,Z2232⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5045 u114 114),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1582 93),(R (R (R Z5694 u36 36) u100 100) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 Z2407 63),Z6969,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4167 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,(R (R Z5253 u36 36) u100 100),Z884,Z884⟩,⟨Z1931,Z5833,Z1931,Z1931⟩,⟨Z2658,Z7480,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4502 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1044 u29 29),Z5378,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2079 u100 100),Z6526,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2852,Z7779,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z470 76),Z4927,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1233 u87 87),Z5629,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2269,Z6881,Z2269,Z2269⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z707 7),(R Z5082 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5721,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2450 u127 127),Z7022,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4268 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z926 27),Z5278,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1962,Z5869,Z1962,Z1962⟩,⟨Z2681,Z7534,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z327 71),(R Z4566 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R Z5397 u114 114),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6726,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7842,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4985 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5656 u36 36) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6899,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3328⟩,⟨⟨(R u71 Z746 71),(R (R Z5130 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u36 36),(R Z5755 u114 114),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2489,Z7137,Z2489,Z2489⟩,Z3645⟩⟩,⟨⟨⟨Z194,Z4431,Z194,Z194⟩,⟨(R u28 Z978 28),(R (R Z5340 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1992 7),Z6058,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2735,Z7587,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),Z4635,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z5590 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6811,Z2188,Z2188⟩,(R u57 Z2945 57)⟩,⟨⟨Z599,Z5016,Z599,Z599⟩,⟨(R u28 Z1409 28),(R (R Z5675 u36 36) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2346 u125 125),Z6934,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3390⟩,⟨⟨(R u76 Z795 76),Z5167,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1805,(R Z5776 u114 114),Z1805,Z1805⟩,⟨(R u121 Z2547 121),Z7244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,(R Z5178 u114 114),Z800,Z800⟩,⟨(R Z1816 u100 100),Z5784,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2563,Z7288,Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4447 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z983,(R Z5346 u114 114),Z983,Z983⟩,⟨(R u71 Z2007 71),Z6094,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2755,Z7605,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z368 71),Z4658,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6816,Z2207,Z2207⟩,(R u121 Z2951 121)⟩,⟨⟨(R u93 Z631 93),Z5025,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1487 93),(R (R (R Z5681 u36 36) u100 100) u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2384 126),Z6950,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4106,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z5235 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1909,Z5812,Z1909,Z1909⟩,⟨Z2644,Z7389,Z2644,Z2644⟩⟩,⟨⟨Z290,(R (R Z4487 u36 36) u100 100),Z290,Z290⟩,⟨Z1012,Z5364,Z1012,Z1012⟩,⟨Z2054,Z6294,Z2054,Z2054⟩,⟨(R Z2821 u114 114),Z7631,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u65 Z430 65),Z4904,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z5614,Z1222,Z1222⟩,⟨Z2237,Z6866,Z2237,Z2237⟩,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨Z682,(R (R Z5061 u36 36) u100 100),Z682,Z682⟩,⟨Z1614,(R (R Z5700 u36 36) u100 100),Z1614,Z1614⟩,⟨(R u63 Z2417 63),Z6978,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4206 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,(R Z5262 u114 114),Z895,Z895⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5841 u114 114),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2663,Z7488,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4508 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u93 Z1058 93),(R Z5384 u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 Z2089 57),Z6682,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2874 u87 87),Z7809,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u76 Z480 76),Z4941,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5638 u114 114),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u76 Z2278 76),Z6887,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z719 7),(R (R Z5115 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5733,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z7028,Z2459,Z2459⟩,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4290 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u87 87),Z5288,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1972,Z5994,Z1972,Z1972⟩,⟨Z2697,Z7558,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1112,(R Z5403 u114 114),Z1112,Z1112⟩,⟨Z2151,Z6761,Z2151,Z2151⟩,Z2911⟩,⟨⟨(R u76 Z581 76),(R (R Z4993 u36 36) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z5661 u36 36) u100 100),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2325,Z6919,Z2325,Z2325⟩,Z3357⟩,⟨⟨Z758,(R (R Z5135 u36 36) u100 100),Z758,Z758⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5762 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2503 u128 128),Z7168,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z804,Z5188,Z804,Z804⟩,⟨Z1885,Z5791,Z1885,Z1885⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7308,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,Z4459,Z247,Z247⟩,⟨(R u28 Z987 28),Z5350,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2016 71),Z6118,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2764,Z7612,Z2764,Z2764⟩⟩,⟨⟨Z387,Z4667,Z387,Z387⟩,⟨Z1182,Z5600,Z1182,Z1182⟩,⟨Z2221,Z6824,Z2221,Z2221⟩,(R u121 Z2956 121)⟩,⟨⟨(R u93 Z644 93),(R Z5036 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5685 u36 36) u100 100),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z6958,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z5244,Z859,Z859⟩,⟨Z1920,Z5821,Z1920,Z1920⟩,⟨Z2648,Z7428,Z2648,Z2648⟩⟩,⟨⟨Z294,(R (R (R Z4492 u36 36) u100 100) u114 114),Z294,Z294⟩,⟨Z1019,Z5369,Z1019,Z1019⟩,⟨Z2064,Z6330,Z2064,Z2064⟩,⟨Z2829,Z7675,Z2829,Z2829⟩⟩,⟨⟨Z447,Z4911,Z447,Z447⟩,⟨Z1226,(R Z5619 u114 114),Z1226,Z1226⟩,⟨Z2241,Z6872,Z2241,Z2241⟩,Z3105⟩,⟨⟨Z689,Z5075,Z689,Z689⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5711 u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2431,Z6983,Z2431,Z2431⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4231 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z5266,Z907,Z907⟩,⟨Z1954,Z5848,Z1954,Z1954⟩,⟨Z2667,Z7495,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z317 7),Z4539,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z5388,Z1077,Z1077⟩,⟨(R u121 Z2112 121),Z6713,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2878,Z7818,Z2878,Z2878⟩⟩,⟨⟨Z485,Z4947,Z485,Z485⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5645,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u76 Z2287 76),Z6892,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3318⟩,⟨⟨(R u7 Z725 7),Z5120,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5739 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7087,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3585⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4306,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z971,Z5294,Z971,Z971⟩,⟨Z1976,Z6022,Z1976,Z1976⟩,⟨(R (R Z2713 u100 100) u114 114),Z7580,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z340 7),Z4595,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,Z5410,Z1121,Z1121⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6793,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z2920⟩,⟨⟨(R u76 Z590 76),(R (R Z4998 u36 36) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R (R Z5667 u36 36) u100 100),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2332,Z6925,Z2332,Z2332⟩,Z3375⟩,⟨⟨(R Z780 u12 12),Z5149,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1787 u36 36),(R Z5768 u114 114),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2507,Z7206,Z2507,Z2507⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3911,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5199,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1896,Z5798,Z1896,Z1896⟩,⟨Z2619,Z7329,Z2619,Z2619⟩⟩,⟨⟨Z268,(R (R Z4471 u36 36) u100 100),Z268,Z268⟩,⟨Z997,(R (R Z5355 u36 36) u100 100),Z997,Z997⟩,⟨(R u71 Z2022 71),Z6142,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2770 u125 125),Z7620,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z410 u137 137),(R Z4686 u114 114),(R Z410 u137 137),(R Z410 u137 137)⟩,⟨Z1203,Z5604,Z1203,Z1203⟩,⟨Z2226,Z6833,Z2226,Z2226⟩,(R u121 Z2963 121)⟩,⟨⟨Z657,(R Z5042 u114 114),Z657,Z657⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z5690 u36 36) u100 100),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2401,Z6965,Z2401,Z2401⟩,Z3471⟩⟩,⟨⟨⟨Z35,(R (R Z4144 u36 36) u100 100),Z35,Z35⟩,⟨Z877,(R (R Z5250 u36 36) u100 100),Z877,Z877⟩,⟨Z1924,(R Z5826 u114 114),Z1924,Z1924⟩,⟨Z2655,Z7463,Z2655,Z2655⟩⟩,⟨⟨Z298,(R (R Z4498 u36 36) u100 100),Z298,Z298⟩,⟨Z1023,Z5375,Z1023,Z1023⟩,⟨Z2076,Z6370,Z2076,Z2076⟩,⟨(R u63 Z2836 63),Z7728,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z462 u12 12),Z4924,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1230 u87 87),Z5625,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2248,Z6878,Z2248,Z2248⟩,(R Z3121 u92 92)⟩,⟨⟨(R Z703 u94 94),Z5079,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5717,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2440,Z7003,Z2440,Z2440⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4263,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z915 u114 114),Z5273,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1959,(R Z5860 u114 114),Z1959,Z1959⟩,⟨Z2675,Z7506,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z322 71),Z4555,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5393,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2121 121),Z6720,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2897,Z7827,Z2897,Z2897⟩⟩,⟨⟨(R Z515 u12 12),Z4980,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1302 28),(R (R Z5653 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2310,Z6896,Z2310,Z2310⟩,Z3323⟩,⟨⟨(R u71 Z740 71),(R (R Z5127 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1717,Z5748,Z1717,Z1717⟩,⟨Z2482,Z7101,Z2482,Z2482⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4422 u36 36) u100 100),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z975 28),(R Z5301 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),Z6042,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7584,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4626 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),(R (R Z5587 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,Z6806,Z2185,Z2185⟩,(R Z2928 u128 128)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5008,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R Z5672 u36 36) u100 100),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R Z2342 u125 125),Z6929,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3385⟩,⟨⟨(R u76 Z790 76),Z5157,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,Z5772,Z1791,Z1791⟩,⟨(R u57 Z2516 57),Z7223,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5203,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R Z5803 u114 114),Z1902,Z1902⟩,⟨(R (R Z2635 u59 59) u179 179),Z7338,(R (R Z2635 u59 59) u179 179),(R (R Z2635 u59 59) u179 179)⟩⟩,⟨⟨Z286,(R (R Z4480 u36 36) u100 100),Z286,Z286⟩,⟨Z1003,(R (R Z5359 u36 36) u100 100),Z1003,Z1003⟩,⟨Z2044,Z6166,Z2044,Z2044⟩,⟨(R u126 Z2807 126),Z7625,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4711,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1208,Z5610,Z1208,Z1208⟩,⟨Z2233,Z6838,Z2233,Z2233⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5047,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z5695 u36 36) u100 100) u114 114),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2408,Z6974,Z2408,Z2408⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4177,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z885,(R (R Z5254 u36 36) u100 100),Z885,Z885⟩,⟨Z1937,Z5835,Z1937,Z1937⟩,⟨Z2659,Z7481,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4503 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,Z5379,Z1046,Z1046⟩,⟨(R Z2081 u100 100),Z6578,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2854,Z7795,Z2854,Z2854⟩⟩,⟨⟨Z473,(R Z4931 u114 114),Z473,Z473⟩,⟨Z1235,Z5630,Z1235,Z1235⟩,⟨Z2271,Z6883,Z2271,Z2271⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z710 7),Z5083,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5723,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2451 u127 127),Z7023,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4274,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z935 27),Z5281,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1965,Z5954,Z1965,Z1965⟩,⟨Z2684,Z7539,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z329 71),(R Z4567 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5398,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6729,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7844,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z574 76),Z4987,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5657 u36 36) u100 100) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6900,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3351⟩,⟨⟨(R u71 Z748 71),(R (R Z5131 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5757,Z1743,Z1743⟩,⟨Z2491,Z7149,Z2491,Z2491⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4432,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z979 28),Z5341,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1993 7),Z6066,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7599,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z364 71),Z4639,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),(R (R Z5591 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z6812,Z2189,Z2189⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z620 u29 29),Z5017,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u28 Z1412 28),(R (R Z5676 u36 36) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2347 u125 125),Z6940,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3413⟩,⟨⟨(R u76 Z796 76),Z5170,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1808,(R Z5777 u114 114),Z1808,Z1808⟩,⟨(R u121 Z2548 121),Z7261,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35568 ok35568)
