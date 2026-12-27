import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s19932 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131952670539816) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 720660604922314774) (lf 127005875364007) (lf 127005875364007)) (lf 9003002018649834406036) (lf 3162383)) (node (node (lf 918828891648401540) (lf 102266795671606) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226795) (lf 855771895499833376) (lf 12819226795) (lf 12819226795)) (lf 123160269340878) (lf 3424613)) (node (node (lf 84023517546408279781031942) (lf 8412724220483030745172) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 499757) (lf 972881979022901310) (lf 499757) (lf 499757)) (lf 66528037642343) (lf 9150359763266782461976)) (node (node (lf 12819095707) (lf 118755511042136) (lf 12819095707) (lf 12819095707)) (lf 14564253833) (lf 1007667) (lf 8855211860285916020764))) (node (node (node (lf 1597603) (lf 9150503889449974857772) (lf 1597603) (lf 1597603)) (node (lf 3288670217) (lf 96764002959382) (lf 3288670217) (lf 3288670217)) (lf 1108004270019068102) (lf 3309861)) (node (node (lf 5435957261) (lf 8412724203990356328502) (lf 5435957261) (lf 5435957261)) (node (lf 132503030800529) (lf 792723701350400036) (lf 132503030800529) (lf 132503030800529)) (lf 1013431976714764448) (lf 3424633)) (node (node (lf 119307817394325) (lf 8855446079352376918102) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228259873) (lf 8781650087062056714310) (lf 4228259873) (lf 4228259873)) (lf 130857723248810) (lf 100065759117336)) (node (node (lf 123705863905425) (lf 720650714149552136) (lf 123705863905425) (lf 123705863905425)) (lf 42336231399437) (lf 2007253) (lf 9150620974244193681436))) (node (node (node (lf 73735) (lf 136350985551916) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 130849266335766) (lf 12550774955) (lf 12550774955)) (lf 136903762043093) (lf 3408193)) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (node (lf 4228309031) (lf 7969885246033140170794) (lf 4228309031) (lf 4228309031)) (lf 13134604255219359170628) (lf 11275395112)) (node (node (lf 102265185853586) (lf 9150612004428334268512) (lf 102265185853586) (lf 102265185853586)) (lf 8338874188302428700867) (lf 13503521126143398363182) (lf 9150548914451132366872)) (node (node (lf 55528894308389) (lf 76972793446412) (lf 55528894308389) (lf 55528894308389)) (lf 13893198023) (lf 2039929) (lf 9150395800859894513704))) (node (node (node (lf 106507) (lf 9150548929844295155764) (lf 106507) (lf 106507)) (node (lf 1062946280693907620) (lf 891797395594592282) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 52232909840411) (lf 3473749)) (node (node (lf 99516071190661) (lf 8855464088253328293964) (lf 99516071190661) (lf 99516071190661)) (node (lf 434201) (lf 96764003221552) (lf 434201) (lf 434201)) (lf 108203214782563847118798886) (lf 9150287705672744402968)) (node (node (lf 990879889489084556) (lf 136355548954736) (lf 990879889489084556) (lf 990879889489084556)) (lf 8412670172895966150788) (lf 1657386792662138928) (lf 9150620972045170425880)) (node (node (lf 125906229502117) (lf 81370839957524) (lf 125906229502117) (lf 125906229502117)) (lf 14295916739) (lf 1941725) (lf 8265105207707556298792)))) (node (node (node (node (lf 286731) (lf 8412526040109193527340) (lf 286731) (lf 286731)) (node (lf 8486322024707362447494) (lf 855771894291628054) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1761367) (lf 3326223)) (node (node (lf 1302673) (lf 7896161326730020814902) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 7969885240535582031904) (lf 16040583343) (lf 16040583343)) (lf 1008928926440472734) (lf 3424615)) (node (node (lf 48929945346069) (lf 123159530176596) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 8191327250706466537534) (lf 4094009373) (lf 4094009373)) (lf 62129454227497) (lf 8412526029114077249560)) (node (node (lf 1318945) (lf 630578719991365640) (lf 1318945) (lf 1318945)) (lf 13289160840) (lf 2007267) (lf 9150395794262824747036))) (node (node (node (lf 1409392645) (lf 9150539918246993887276) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 972881979022753814) (lf 92919941079177) (lf 92919941079177)) (lf 53332287348821) (lf 3326251)) (node (node (lf 5436088337) (lf 8486529194683838267446) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 7010555472807673069606) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1859683) (lf 3187075)) (node (node (lf 118757524668552) (lf 9150621006130030886998) (lf 118757524668552) (lf 118757524668552)) (node (lf 1597507) (lf 8191327257303536304202) (lf 1597507) (lf 1597507)) (lf 1974509) (lf 9150503878454858579992)) (node (node (lf 1008894837821472912) (lf 7969786148149640167432) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 990904631520952460) (lf 8121147479) (lf 136349911810076))) (node (node (node (lf 1122439) (lf 9150503893848021368884) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 122052770775062) (lf 1417261) (lf 1417261)) (lf 16711885015) (lf 3227975)) (node (node (lf 1220629) (lf 125356808634426) (lf 1220629) (lf 1220629)) (node (lf 12752183462) (lf 972870984980430890) (lf 12752183462) (lf 12752183462)) (lf 125909316706469) (lf 12214919222)) (node (node (lf 15944730714125) (lf 9150666047623862812768) (lf 15944730714125) (lf 15944730714125)) (lf 14295802051) (lf 16175194287) (lf 1116976278525394968)) (node (node (lf 99517145063587) (lf 7231979437793722482700) (lf 99517145063587) (lf 99517145063587)) (lf 16040714439) (lf 1153058410315284696) (lf 8264961092519480180776))) (node (node (node (lf 1155085) (lf 8412724202890844700724) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 972862188887408666) (lf 1433647) (lf 1433647)) (lf 15101305037) (lf 3424599)) (node (node (lf 117110136348821) (lf 9150621000632472748108) (lf 117110136348821) (lf 117110136348821)) (node (lf 991257) (lf 8781623053369664536624) (lf 991257) (lf 991257)) (lf 135805726941383) (lf 7822176175558769311768)) (node (node (lf 2214846491) (lf 855760903269236748) (lf 2214846491) (lf 2214846491)) (lf 12027736550504854511622) (lf 140753663541484) (lf 136349643374616)) (node (node (lf 8412526040113757855906) (lf 7969714097152671875092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 963886882651390098) (lf 17248952545) (lf 117659019165736)))) (node (node (node (node (lf 548899) (lf 6863008545114027376684) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 87967909806102) (lf 22542605918217) (lf 22542605918217)) (lf 103367511432038939215151174) (lf 3293463)) (node (node (lf 1695879) (lf 9150539923744552026166) (lf 1695879) (lf 1695879)) (node (lf 62125695672361) (lf 1071944679627030560) (lf 62125695672361) (lf 62125695672361)) (lf 53332690018337) (lf 3342703)) (node (node (lf 5972893719) (lf 126458065109076) (lf 5972893719) (lf 5972893719)) (node (lf 105015911309471) (lf 8781650082664010203198) (lf 105015911309471) (lf 105015911309471)) (lf 16040960203) (lf 7527091320773662916632)) (node (node (lf 6509830169) (lf 855758700152012808) (lf 6509830169) (lf 6509830169)) (lf 1663051) (lf 1859795) (lf 100066027552796))) (node (node (node (lf 11074084997) (lf 1026915279752085548) (lf 11074084997) (lf 11074084997)) (node (lf 96768366002340) (lf 107757508788246) (lf 96768366002340) (lf 96768366002340)) (lf 53332287348761) (lf 3522861)) (node (node (lf 11879456909) (lf 8855473083357955145782) (lf 11879456909) (lf 11879456909)) (node (lf 3557187621) (lf 7969849215037097885734) (lf 3557187621) (lf 3557187621)) (lf 15369789635) (lf 3416479)) (node (node (lf 50031738724379) (lf 136353804124246) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 1071975465952673872) (lf 13624713411) (lf 13624713411)) (lf 16175177957) (lf 8412670144302153367576)) (node (node (lf 11208532131) (lf 882780299124572168) (lf 11208532131) (lf 11208532131)) (lf 1062970472097415308) (lf 7986667575) (lf 94569274638376))) (node (node (node (lf 79790579942186610048679940) (lf 8412670159695316156468) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068316684945203691532) (lf 720660609754202138) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 16711885013) (lf 3195211)) (node (node (lf 99516071190675) (lf 131953878499386) (lf 99516071190675) (lf 99516071190675)) (node (lf 450613) (lf 855780693203468336) (lf 450613) (lf 450613)) (lf 1099004218327990436) (lf 16644104312)) (node (node (lf 88521223397525) (lf 9150621013826612281444) (lf 88521223397525) (lf 88521223397525)) (lf 15369609413) (lf 16040911023) (lf 8855446045267516456984)) (node (node (lf 125906229436579) (lf 855760901994168332) (lf 125906229436579) (lf 125906229436579)) (lf 62128917192781) (lf 1007707) (lf 100066832859176))) (node (node (node (lf 81000834017446539126980612) (lf 8855473082258443518004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 747685506053357600) (lf 3154468903) (lf 3154468903)) (lf 14832738461) (lf 3490139)) (node (node (lf 7822230218758660702340) (lf 8265105231896812109908) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911211163) (lf 8191237178713918963774) (lf 105015911211163) (lf 105015911211163)) (lf 1108016365720846534) (lf 9150341748868272947224)) (node (node (lf 2080595991) (lf 999887086461632544) (lf 2080595991) (lf 2080595991)) (lf 15503777987) (lf 140753663541424) (lf 92369446043676)) (node (node (lf 8412526040113757855876) (lf 792714903646765076) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12544308436063486623764) (lf 3482023) (lf 8486529186987256873000)))) (node (node (node (node (lf 1204359) (lf 7822257251347178405932) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 93463857414166) (lf 7046766631) (lf 7046766631)) (lf 135804250415303) (lf 3440925)) (node (node (lf 927837191354318982) (lf 9150548930943806783542) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849709) (lf 999887085186564128) (lf 132503030849709) (lf 132503030849709)) (lf 1585320401457250336) (lf 3482023)) (node (node (lf 2214797321) (lf 1117010363385856086) (lf 2214797321) (lf 2214797321)) (node (lf 105015575691422) (lf 108858631127110) (lf 105015575691422) (lf 105015575691422)) (lf 16040878251) (lf 8412535036313332006936)) (node (node (lf 123705863954585) (lf 7969687068957837836296) (lf 123705863954585) (lf 123705863954585)) (lf 13893198019) (lf 958549) (lf 8412724189696705167388))) (node (node (node (lf 13221601413) (lf 9150611975841031946284) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 111056043720726) (lf 1400875) (lf 1400875)) (lf 66526426865689) (lf 3277113)) (node (node (lf 792721505079361672) (lf 136351656640566) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16376045732) (lf 792726999885283370) (lf 16376045732) (lf 16376045732)) (lf 15504007331) (lf 3539325)) (node (node (lf 837756402579759250) (lf 15435874394) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14161600707) (lf 999917871512141912) (lf 14161600707) (lf 14161600707)) (lf 15906676909) (lf 116558433779736)) (node (node (lf 15235080355) (lf 7969660049559096819724) (lf 15235080355) (lf 15235080355)) (lf 7449747535) (lf 16577781975) (lf 8264952085320225423400))) (node (node (node (lf 10268844169) (lf 963869282344288308) (lf 10268844169) (lf 10268844169)) (node (lf 95119232770189) (lf 7231979445490303877146) (lf 95119232770189) (lf 95119232770189)) (lf 15101272217) (lf 3342673)) (node (node (lf 117110136283283) (lf 1117004865827717196) (lf 117110136283283) (lf 117110136283283)) (node (lf 991287) (lf 8781541988576371720240) (lf 991287) (lf 991287)) (lf 61029942616135) (lf 7895909108658213191704)) (node (node (lf 88521223348365) (lf 136354743648356) (lf 88521223348365) (lf 88521223348365)) (lf 15369543813) (lf 62129856913457) (lf 8855464059666025971736)) (node (node (lf 99517145063557) (lf 972854492306014220) (lf 99517145063557) (lf 99517145063557)) (lf 5839167571) (lf 2105581) (lf 8265096200508301541416))) (node (node (node (lf 112711552835717) (lf 131953475846196) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 792721502327144480) (lf 11879702695) (lf 11879702695)) (lf 53332690001951) (lf 3440993)) (node (node (lf 84022336846697872777953286) (lf 9150548947436481200212) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499771) (lf 8191246185913173721150) (lf 499771) (lf 499771)) (lf 1108016365720617126) (lf 7527046284777389129752)) (node (node (lf 6375596055) (lf 972881980969123902) (lf 6375596055) (lf 6375596055)) (lf 127008023044291) (lf 974947) (lf 7822194192156302082076)) (node (node (lf 100616656707747) (lf 891794097059708948) (lf 100616656707747) (lf 100616656707747)) (lf 117112149942421) (lf 3293449) (lf 8855473075661373751336))))) (node (node (node (node (node (lf 286725) (lf 136350717116456) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 855768595756695574) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9002984002601856041108) (lf 3244303)) (node (node (lf 918828892453707908) (lf 8486421108292781178934) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452267) (lf 7969849211738563002400) (lf 16040452267) (lf 16040452267)) (lf 1008928926440472734) (lf 3457381)) (node (node (lf 1253401) (lf 8486511196778003169364) (lf 1253401) (lf 1253401)) (node (lf 499741) (lf 999903577189777470) (lf 499741) (lf 499741)) (lf 62129454243881) (lf 94568200896536)) (node (node (lf 14966579355) (lf 122054045925470) (lf 14966579355) (lf 14966579355)) (lf 14564237449) (lf 811091) (lf 9150359765465805717532))) (node (node (node (lf 873787397950718084) (lf 7896161321232462676012) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7046832169) (lf 1071953475719790614) (lf 7046832169) (lf 7046832169)) (lf 1108007568621101254) (lf 3227943)) (node (node (lf 2214731785) (lf 8486511180285328752694) (lf 2214731785) (lf 2214731785)) (node (lf 797232803100295312) (lf 7969849213937586257956) (lf 797232803100295312) (lf 797232803100295312)) (lf 1153045214564941984) (lf 3449251)) (node (node (lf 119307280490633) (lf 9150593984532266614870) (lf 119307280490633) (lf 119307280490633)) (node (lf 499761) (lf 1071965570348154950) (lf 499761) (lf 499761)) (lf 130857723052202) (lf 102264782405656)) (node (node (lf 725166411895472272) (lf 7305658325498614562824) (lf 725166411895472272) (lf 725166411895472272)) (lf 44535388872717) (lf 2007221) (lf 126454307012636))) (node (node (node (lf 188423) (lf 9150404814656219037748) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 999917870841004054) (lf 12550791339) (lf 12550791339)) (lf 119311441764505) (lf 3547567)) (node (node (lf 14161191059) (lf 12482986042) (lf 14161191059) (lf 14161191059)) (node (lf 4228309015) (lf 891806191687614506) (lf 4228309015) (lf 4228309015)) (lf 13134604255219359170596) (lf 1116991671687872519)) (node (node (lf 1286173) (lf 125359358771296) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 1648379043718479918) (lf 117657945423896)) (node (node (lf 55528894341157) (lf 7969687071156861091852) (lf 55528894341157) (lf 55528894341157)) (lf 14966972619) (lf 8121032793) (lf 98967321215016))) (node (node (node (lf 221195) (lf 117659824472116) (lf 221195) (lf 221195)) (node (lf 1062946280693907596) (lf 972862187813601306) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12765696389844703002698) (lf 3490133)) (node (node (lf 117108257235077) (lf 9150611993433217990732) (lf 117108257235077) (lf 117108257235077)) (node (lf 991285) (lf 1071953475720052784) (lf 991285) (lf 991285)) (lf 131407143526599) (lf 85772107743256)) (node (node (lf 990878240020267148) (lf 720652914045222924) (lf 990878240020267148) (lf 990878240020267148)) (lf 1630279) (lf 1657386792259289136) (lf 126454038577176)) (node (node (lf 125905692565637) (lf 7969687075554907602964) (lf 125905692565637) (lf 125905692565637)) (lf 14295916691) (lf 140753864851676) (lf 8486466136592473571368)))) (node (node (node (node (lf 548875) (lf 8486313016404165951532) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 891800691847462934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232775720983) (lf 3162391)) (node (node (lf 1433745) (lf 8265096208204882935862) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 891800694129475616) (lf 1450033) (lf 1450033)) (lf 122609909481630) (lf 3309929)) (node (node (lf 2214797335) (lf 9150611997831264501844) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 972881980096708670) (lf 1564735) (lf 1564735)) (lf 66527500738601) (lf 8855247886883911794712)) (node (node (lf 2214830105) (lf 7969624018563054534664) (lf 2214830105) (lf 2214830105)) (lf 118760544960648) (lf 2007251) (lf 98966515908636))) (node (node (node (lf 4630618117) (lf 116559775957036) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 999903577189629974) (lf 97318121824393) (lf 97318121824393)) (lf 66526426882133) (lf 3391789)) (node (node (lf 5436219409) (lf 8855464076158700388406) (lf 5436219409) (lf 5436219409)) (node (lf 1080961228892078224) (lf 7969786164642314584102) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6913040483) (lf 3219847)) (node (node (lf 118757994471560) (lf 126458199326806) (lf 118757994471560) (lf 118757994471560)) (node (lf 4765294659) (lf 972888577166475338) (lf 4765294659) (lf 4765294659)) (lf 1941733) (lf 112160387203096)) (node (node (lf 1008894837687255184) (lf 7969849198544423469064) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1062962225558880396) (lf 8121147447) (lf 6641602578033813061672))) (node (node (node (lf 1368199) (lf 112162266251316) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 130849266532374) (lf 26941055131685) (lf 26941055131685)) (lf 14564384921) (lf 3260743)) (node (node (lf 46731190542357) (lf 9150620990736868098106) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252682399910) (lf 8781623050071129653290) (lf 135252682399910) (lf 135252682399910)) (lf 130307497435301) (lf 15033491552)) (node (node (lf 18143888187405) (lf 131956428636256) (lf 18143888187405) (lf 18143888187405)) (lf 15369543875) (lf 132507192058063) (lf 10201284632)) (node (node (lf 125905424130211) (lf 7453340366678639755276) (lf 125905424130211) (lf 125905424130211)) (lf 16040845519) (lf 140754200477940) (lf 8412535045109425029160))) (node (node (node (lf 42334217805837) (lf 9150593965840568942644) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 7010510433512864399392) (lf 3288719403) (lf 3288719403)) (lf 15101304989) (lf 3359067)) (node (node (lf 117110136283269) (lf 126457528238156) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511308763640348606488) (lf 999895881279586352) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 135805726941351) (lf 8264898033328603856920)) (node (node (lf 2214846487) (lf 87969184874518) (lf 2214846487) (lf 2214846487)) (lf 98531217821735768159698950) (lf 1153054011731837104) (lf 6346436651858344083484)) (node (node (lf 8412490009117514285188) (lf 8191075026037589147668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 48933972369477) (lf 141303889133792) (lf 11275026472)))) (node (node (node (node (lf 1204357) (lf 9150404810258172526636) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 972868784883023894) (lf 3288670247) (lf 3288670247)) (lf 103367511432038939215151126) (lf 3326231)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (node (lf 7583703085) (lf 8191327234213792120864) (lf 7583703085) (lf 7583703085)) (lf 53332689952801) (lf 3408241)) (node (node (lf 2214797333) (lf 9150666041026793046100) (lf 2214797333) (lf 2214797333)) (node (lf 105015844192430) (lf 1071961172301643838) (lf 105015844192430) (lf 105015844192430)) (lf 16040960171) (lf 7822239225953552613400)) (node (node (lf 87046200935750735069642768) (lf 972852292208476168) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12175256455500754599946) (lf 135256306630866) (lf 8855274910680699322396))) (node (node (node (lf 13221568645) (lf 11543461932) (lf 13221568645) (lf 13221568645)) (node (lf 92919873962120) (lf 108857020432406) (lf 92919873962120) (lf 92919873962120)) (lf 66526426882073) (lf 3424565)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (node (lf 3557187605) (lf 8191210143922015158310) (lf 3557187605) (lf 3557187605)) (lf 15369789603) (lf 3441021)) (node (node (lf 102815008792731) (lf 1117018059967332442) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 122052770775120) (lf 14161584323) (lf 14161584323)) (lf 16175177933) (lf 8486457120597125791768)) (node (node (lf 11476967587) (lf 8781541966586139164680) (lf 11476967587) (lf 11476967587)) (lf 5436465227) (lf 16712130791) (lf 6715425583125804515368))) (node (node (node (lf 9740061023700435124228) (lf 8486457135990288580660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068316686594672459788) (lf 765696606027989018) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 14564368537) (lf 3391821)) (node (node (lf 117108257235091) (lf 136351925076026) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120623157) (lf 891809488611885104) (lf 8120623157) (lf 8120623157)) (lf 9003074083391570215076) (lf 6198808653873847435288)) (node (node (lf 88521223397517) (lf 126459138850916) (lf 88521223397517) (lf 88521223397517)) (lf 13758931077) (lf 1080995317645164718) (lf 9150593950447406153752)) (node (node (lf 99517413531813) (lf 891789699013197836) (lf 99517413531813) (lf 99517413531813)) (lf 62128917192721) (lf 1007675) (lf 102265856147496))) (node (node (node (lf 95118293082253) (lf 9150620987438333214772) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 7010555469509138186272) (lf 4228243499) (lf 4228243499)) (lf 1008927826794610844) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 8412679184486756958292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12752216234) (lf 882809987549134910) (lf 12752216234) (lf 12752216234)) (lf 1108016365720846502) (lf 92369177608216)) (node (node (lf 4228112411) (lf 87969185464352) (lf 4228112411) (lf 4228112411)) (lf 14430101703) (lf 140753663525040) (lf 6641602571436743295004)) (node (node (lf 88858040197222780681601030) (lf 792714905257377812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12544308434414017740820) (lf 3514795) (lf 8855464068462118993960)))) (node (node (node (node (lf 1597575) (lf 8412553061706957799468) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 93465468026902) (lf 3288670245) (lf 3288670245)) (lf 9076798002144061571270) (lf 3490077)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (node (lf 132503030849705) (lf 8781650066171335786528) (lf 132503030849705) (lf 132503030849705)) (lf 1585320401054597152) (lf 3359091)) (node (node (lf 5972959257) (lf 14362034262) (lf 5972959257) (lf 5972959257)) (node (lf 860289795624386718) (lf 972886378143219782) (lf 860289795624386718) (lf 860289795624386718)) (lf 16040681643) (lf 8486322012608304431128)) (node (node (lf 88521223381137) (lf 7010483398720960593928) (lf 88521223381137) (lf 88521223381137)) (lf 113263389532354) (lf 958517) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 125355869110316) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 972888576092618774) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 66526963769369) (lf 3359035)) (node (node (lf 1204243) (lf 9150503897146556252218) (lf 1204243) (lf 1204243)) (node (lf 16376045716) (lf 855777393057972266) (lf 16376045716) (lf 16376045716)) (lf 1859779) (lf 3383707)) (node (node (lf 86871888846994) (lf 1117024657037197402) (lf 86871888846994) (lf 86871888846994)) (node (lf 15235342531) (lf 1071975465952804952) (lf 15235342531) (lf 15235342531)) (lf 15906480301) (lf 8265105198911463276568)) (node (node (lf 1017906985415508131) (lf 882782497342144524) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 5302214727) (lf 16577781943) (lf 8412526037910170271784))) (node (node (node (lf 11342585993) (lf 8265105214304626065460) (lf 11342585993) (lf 11342585993)) (node (lf 130303739125925) (lf 7969849208440028119066) (lf 130303739125925) (lf 130303739125925)) (lf 136904298930329) (lf 3375445)) (node (node (lf 86321931657349) (lf 13690945612) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120623145) (lf 909823887121399856) (lf 8120623145) (lf 8120623145)) (lf 61029942616103) (lf 8412417942723020161048)) (node (node (lf 121506840682645) (lf 9150666050922397696102) (lf 121506840682645) (lf 121506840682645)) (lf 125908377247941) (lf 62129856716849) (lf 9150611964845915668504)) (node (node (lf 125906229469349) (lf 720657306387398676) (lf 125906229469349) (lf 125906229469349)) (lf 6107603027) (lf 2105565) (lf 8486457129393218813992))) (node (node (node (lf 112711552966797) (lf 136351522422836) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 8781442900588476366880) (lf 12819243183) (lf 12819243183)) (lf 105784551419033653416149022) (lf 3490145)) (node (node (lf 84023517438318590189256710) (lf 117661971955796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124077) (lf 891817186803892286) (lf 4094124077) (lf 4094124077)) (lf 62129454243941) (lf 7822194189957278826520)) (node (node (lf 10805829787) (lf 972881981371777086) (lf 10805829787) (lf 10805829787)) (lf 8486466157489704943750) (lf 974931) (lf 7895981168451274506268)) (node (node (lf 100617059377319) (lf 81370840432660) (lf 100617059377319) (lf 100617059377319)) (lf 121510599237781) (lf 3178765) (lf 9150620980841263448104))))) (node (node (node (node (node (lf 286727) (lf 7527082324569524437036) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 84669374873622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9003002017000365523092) (lf 3260687)) (node (node (lf 81605370723245044590002182) (lf 9150503894947532996662) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8191210140623480274976) (lf 12819226791) (lf 12819226791)) (lf 123160269340830) (lf 3506533)) (node (node (lf 18143619768341) (lf 8855446078252865290324) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074925) (lf 104460584615998) (lf 4094074925) (lf 4094074925)) (lf 66527500754985) (lf 7822230218754297856024)) (node (node (lf 14966841503) (lf 7231754255613330292744) (lf 14966841503) (lf 14966841503)) (lf 14497136836) (lf 811059) (lf 94568469331996))) (node (node (node (lf 872488965) (lf 8412670155297269645356) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 891817184522125334) (lf 7046766601) (lf 7046766601)) (lf 1108007568553951430) (lf 3260711)) (node (node (lf 3288473609) (lf 8855446061760190873654) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026328744) (lf 972867686445547556) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1153045214564909216) (lf 3473785)) (node (node (lf 87971199090824) (lf 123159664394326) (lf 87971199090824) (lf 87971199090824)) (node (lf 401441) (lf 972888576092667978) (lf 401441) (lf 401441)) (lf 129757540335786) (lf 918817892907712536)) (node (node (lf 1008894837821505688) (lf 7969741112153366380552) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1495239061920104516) (lf 2023543) (lf 9150666010240467468316))) (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 118754235842582) (lf 12550758563) (lf 12550758563)) (lf 15101272279) (lf 3162439)) (node (node (lf 14161240211) (lf 123157785346106) (lf 14161240211) (lf 14161240211)) (node (lf 3691307031) (lf 7969903260431649685546) (lf 3691307031) (lf 3691307031)) (lf 13134604253569890156580) (lf 1116991671687872523)) (node (node (lf 18143888236565) (lf 9150621011627589025888) (lf 18143888236565) (lf 18143888236565)) (lf 55531042086981) (lf 16175194343) (lf 1008889885857890328)) (node (node (lf 88253503491431971867082756) (lf 7969714092754625363980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16040714443) (lf 13872496543863466164312) (lf 7822239234749645635624))) (node (node (node (lf 352267) (lf 1035926877187555380) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 84669375315994) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12765696389844703002650) (lf 3359063)) (node (node (lf 117110136316053) (lf 125358016593996) (lf 117110136316053) (lf 117110136316053)) (node (lf 335897) (lf 8191327243009885143088) (lf 335897) (lf 335897)) (lf 131407143526567) (lf 6641584554839210524696)) (node (node (lf 990879889489035404) (lf 720652914447876108) (lf 990879889489035404) (lf 990879889489035404)) (lf 12027664488512300269574) (lf 132507192107185) (lf 9150666008041444212760)) (node (node (lf 125906229436549) (lf 693635713455046676) (lf 125906229436549) (lf 125906229436549)) (lf 14430134467) (lf 17249018097) (lf 8855401018067335692328)))) (node (node (node (node (lf 286739) (lf 9150395803058917769260) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 972865486348091414) (lf 1384489) (lf 1384489)) (lf 48934106488855) (lf 3227927)) (node (node (lf 1695889) (lf 8412670160794827784246) (lf 1695889) (lf 1695889)) (node (lf 7583703087) (lf 7969903254934091546656) (lf 7583703087) (lf 7583703087)) (lf 1843297) (lf 3285391)) (node (node (lf 48930482233367) (lf 125358553464916) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228341815) (lf 8781623061066245931070) (lf 4228341815) (lf 4228341815)) (lf 66528037642281) (lf 9150395792063801491480)) (node (node (lf 53328528777241) (lf 7969660047360073564168) (lf 53328528777241) (lf 53328528777241)) (lf 14497136776) (lf 2023651) (lf 6863008536317934354460))) (node (node (node (lf 9463472261) (lf 9150548925446248644652) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 104460584468502) (lf 97318121808009) (lf 97318121808009)) (lf 48934106603545) (lf 3440941)) (node (node (lf 9731940489) (lf 9150611981338590085174) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 7305766428382346068006) (lf 3959873587) (lf 3959873587)) (lf 15504023779) (lf 3375485)) (node (node (lf 972865490711117960) (lf 9150666042126304673878) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5033746499) (lf 8781623067663315697738) (lf 5033746499) (lf 5033746499)) (lf 1941709) (lf 7896161310237346398232)) (node (node (lf 2617548835) (lf 855758702970912776) (lf 2617548835) (lf 2617548835)) (lf 1062970472097464460) (lf 7986798679) (lf 6715389554328785485864))) (node (node (node (lf 1630343) (lf 7896161325630509187124) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 7010483408616565243930) (lf 26941055131661) (lf 26941055131661)) (lf 15101272277) (lf 3293511)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (node (lf 16510337207) (lf 855780691592855600) (lf 16510337207) (lf 16510337207)) (lf 1099008066820260036) (lf 15301927012)) (node (node (lf 10478020867438799962132) (lf 136354475212896) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 117111747289283) (lf 132507192058031) (lf 8412724187497681911832)) (node (node (lf 99517413499043) (lf 7969849200743446724620) (lf 99517413499043) (lf 99517413499043)) (lf 1071978770998051014) (lf 136905708437720) (lf 8486322021404397453352))) (node (node (node (lf 80999653353768227677749252) (lf 123157382692916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 7969741125347505913888) (lf 3288719399) (lf 3288719399)) (lf 14832804045) (lf 3391835)) (node (node (lf 7822122132367603810436) (lf 9150666036628746534988) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638576050203) (lf 8781650074967428808752) (lf 34638576050203) (lf 34638576050203)) (lf 131407143297191) (lf 8412471985918548705304)) (node (node (lf 4228128799) (lf 855771897982861344) (lf 4228128799) (lf 4228128799)) (lf 13893165251) (lf 132507124990128) (lf 6715371533333206204444)) (node (node (lf 8412526037914533249156) (lf 720657311219318804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734814781461) (lf 3318163) (lf 9150593959243499175976)))) (node (node (node (node (lf 1335429) (lf 100067101294636) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 999890383049900054) (lf 57727649128487) (lf 57727649128487)) (lf 119311441748167) (lf 3375389)) (node (node (lf 1695903) (lf 8486466144289054965814) (lf 1695903) (lf 1695903)) (node (lf 7583703081) (lf 972865487422292000) (lf 7583703081) (lf 7583703081)) (lf 53332287299617) (lf 3441009)) (node (node (lf 48930482233365) (lf 131955623329876) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015844192414) (lf 999906876395864132) (lf 105015844192414) (lf 105015844192414)) (lf 15906660523) (lf 7896026202248525037592)) (node (node (lf 88521357631641) (lf 999873890375352328) (lf 88521357631641) (lf 88521357631641)) (lf 13893214411) (lf 991349) (lf 9150422815860589019164))) (node (node (node (lf 10000375941) (lf 9150593961442522431532) (lf 10000375941) (lf 10000375941)) (node (lf 96768366002312) (lf 972886377069330454) (lf 96768366002312) (lf 96768366002312)) (lf 66526963769429) (lf 3522869)) (node (node (lf 11879456905) (lf 9150666024534118629430) (lf 11879456905) (lf 11879456905)) (node (lf 3557072917) (lf 855775195645329446) (lf 3557072917) (lf 3557072917)) (lf 1892579) (lf 3473789)) (node (node (lf 102814874558611) (lf 15301640282) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 1071978764487606352) (lf 15235326147) (lf 15235326147)) (lf 16175177901) (lf 8855392002071987912728)) (node (node (lf 15235063971) (lf 909801896888844296) (lf 15235063971) (lf 15235063971)) (lf 5436465223) (lf 16712130775) (lf 7822230227550390878248))) (node (node (node (lf 11342520453) (lf 9150539922645040398388) (lf 11342520453) (lf 11342520453)) (node (lf 97318390292645) (lf 792718202181648410) (lf 97318390292645) (lf 97318390292645)) (lf 136903762026649) (lf 3178833)) (node (node (lf 99516339626131) (lf 116561923440716) (lf 99516339626131) (lf 99516339626131)) (node (lf 450601) (lf 7969885249331675054128) (lf 450601) (lf 450601)) (lf 1099008066820014244) (lf 6346382606463792283672)) (node (node (lf 86322065875085) (lf 9150666049822886068324) (lf 86322065875085) (lf 86322065875085)) (lf 15369674949) (lf 1974385) (lf 123155503644696)) (node (node (lf 95119098552453) (lf 76972793921548) (lf 95119098552453) (lf 95119098552453)) (lf 12396716465226540220432) (lf 208915397509180) (lf 112161460944936))) (node (node (node (lf 112710479126669) (lf 126455917625396) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 792721500716531744) (lf 7449468971) (lf 7449468971)) (lf 1826911) (lf 3342687)) (node (node (lf 7822230220957885309060) (lf 8486466160781729382484) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12752216218) (lf 891817185193279550) (lf 12752216218) (lf 12752216218)) (lf 1071983720075411622) (lf 6641602569237720039448)) (node (node (lf 6375596059) (lf 972874284790382640) (lf 6375596059) (lf 6375596059)) (lf 15503843527) (lf 974965) (lf 6862963500321660567580)) (node (node (lf 88859811084653856798556166) (lf 8191210134026410508308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12544308436063486509076) (lf 3178761) (lf 9150611973642008690728)))) (node (node (node (node (lf 1335443) (lf 8855274919476792344620) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 855780690384781334) (lf 2751766537) (lf 2751766537)) (lf 999917878962176198) (lf 3522845)) (node (node (lf 1140957193) (lf 1080963973643976758) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833321) (lf 1071944679627227168) (lf 132503030833321) (lf 132503030833321)) (lf 123709890961569) (lf 3252619)) (node (node (lf 5972893705) (lf 8412724221582542372950) (lf 5972893705) (lf 5972893705)) (node (lf 516145) (lf 8781623065464292442182) (lf 516145) (lf 516145)) (lf 15235375275) (lf 8855256894083166552088)) (node (node (lf 123705863938201) (lf 7969714090555602108424) (lf 123705863938201) (lf 123705863938201)) (lf 44535388921925) (lf 2040053) (lf 9150611967044938924060))) (node (node (node (lf 13221666949) (lf 9150620983040286703660) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 111057654333462) (lf 102815948431523) (lf 102815948431523)) (lf 123709622509781) (lf 3506491)) (node (node (lf 1543675923) (lf 112162668904506) (lf 1543675923) (lf 1543675923)) (node (lf 134152566636692) (lf 7969849217236121141290) (lf 134152566636692) (lf 134152566636692)) (lf 1859747) (lf 10201653272)) (node (node (lf 102265185861787) (lf 16107044954) (lf 102265185861787) (lf 102265185861787)) (node (lf 14161633475) (lf 1071978764487688286) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 8412679151501408124952)) (node (node (lf 1351717) (lf 909804095509020684) (lf 1351717) (lf 1351717)) (lf 6375989319) (lf 16577650871) (lf 8486313014205142695976))) (node (node (node (lf 11342651529) (lf 8412679166894570913844) (lf 11342651529) (lf 11342651529)) (node (lf 97318390243469) (lf 8191210137324945391642) (lf 97318390243469) (lf 97318390243469)) (lf 16711884953) (lf 3391829)) (node (node (lf 99516339658901) (lf 123158993305676) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120623129) (lf 972874282441506864) (lf 8120623129) (lf 8120623129)) (lf 57731273252903) (lf 8486204919017992585240)) (node (node (lf 121506572181645) (lf 131956831289446) (lf 121506572181645) (lf 121506572181645)) (lf 117111747289221) (lf 62129454063665) (lf 125354526933016)) (node (node (lf 125905424130181) (lf 855765297221779476) (lf 125905424130181) (lf 125905424130181)) (lf 6107619411) (lf 2007277) (lf 9150539916047970631720))) (node (node (node (lf 774704907479523460) (lf 8855274924974350483510) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040468655) (lf 7231979448788838760480) (lf 16040468655) (lf 16040468655)) (lf 123710025162959) (lf 3514795)) (node (node (lf 84023517546404981246148614) (lf 1117009263874228308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124061) (lf 7969903271426765963326) (lf 4094124061) (lf 4094124061)) (lf 66527500755045) (lf 7895981166252251250712)) (node (node (lf 12819112095) (lf 972886379418288198) (lf 12819112095) (lf 12819112095)) (lf 14564253893) (lf 1007715) (lf 8412490002516081475612)) (node (node (lf 127005875314855) (lf 1071938082557263892) (lf 127005875314855) (lf 127005875314855)) (lf 119311307415701) (lf 3195149) (lf 126455112319016))))) (node (node (node (node (node (lf 155659) (lf 8264952087519248678956) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 747685501624123414) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9003002018649834291348) (lf 3293455)) (node (node (lf 1187975) (lf 112162400469046) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 855771897110446112) (lf 16040452263) (lf 16040452263)) (lf 123160269275294) (lf 3539301)) (node (node (lf 1677910037) (lf 9150593983432754987092) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 1071961172301447230) (lf 4094074909) (lf 4094074909)) (lf 66528037642341) (lf 8264952076524132401176)) (node (node (lf 999903581619609754) (lf 7453115184498247565320) (lf 999903581619609754) (lf 999903581619609754)) (lf 118760544960648) (lf 111830139851395718072385586) (lf 8486313007608072929308))) (node (node (node (lf 2483101701) (lf 8486457131592242069548) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 104458973855766) (lf 97318121824421) (lf 97318121824421)) (lf 1777753) (lf 3309863)) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 7010528451209908797478) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1153045214430691488) (lf 3506553)) (node (node (lf 118757994471572) (lf 125358687682646) (lf 118757994471572) (lf 118757994471572)) (node (lf 1441185969645944864) (lf 111057654382666) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 130857051963562) (lf 8855355973274968883224)) (node (node (lf 1008894837821505680) (lf 8781397851398063046664) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1062970472097464516) (lf 8121147495) (lf 131951865233436))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 1071975465952673814) (lf 837765199746654370) (lf 837765199746654370)) (lf 123709622509721) (lf 3211591)) (node (node (lf 115459056894099) (lf 9150611983537613340730) (lf 115459056894099) (lf 115459056894099)) (node (lf 135802505322663) (lf 93465468338218) (lf 135802505322663) (lf 135802505322663)) (lf 13134604255219358924836) (lf 12080701492)) (node (node (lf 18143888236557) (lf 126458870415456) (lf 18143888236557) (lf 18143888236557)) (lf 13758931139) (lf 16175194319) (lf 1026904284635807768)) (node (node (lf 95119098552483) (lf 720652913172807692) (lf 95119098552483) (lf 95119098552483)) (lf 14966972615) (lf 141303956299993) (lf 7896026211044618059816))) (node (node (node (lf 614411) (lf 12080332852) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 8191327230915257237530) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101305045) (lf 3408215)) (node (node (lf 99516339626117) (lf 8855473095452583051340) (lf 99516339626117) (lf 99516339626117)) (node (lf 991273) (lf 972874283515314224) (lf 991273) (lf 991273)) (lf 127008828350631) (lf 6715371531134182948888)) (node (node (lf 1302559) (lf 738667312957390860) (lf 1302559) (lf 1302559)) (lf 12027736546106338197510) (lf 141303419363505) (lf 131951596797976)) (node (node (lf 6641602578041397330052) (lf 7010483405318030360596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14430134419) (lf 17249018081) (lf 9150548923247225389096)))) (node (node (node (node (lf 548883) (lf 98967589650476) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 999887084514967574) (lf 2751782949) (lf 2751782949)) (lf 52232641372183) (lf 3277079)) (node (node (lf 1302663) (lf 8855392018564662329398) (lf 1302663) (lf 1302663)) (node (lf 3288703017) (lf 87967910199328) (lf 3288703017) (lf 3288703017)) (lf 53332690018385) (lf 3309935)) (node (node (lf 1677910025) (lf 9150621005030519259220) (lf 1677910025) (lf 1677910025)) (node (lf 105015911309487) (lf 999903577860980798) (lf 105015911309487) (lf 105015911309487)) (lf 13282196226605860044840) (lf 98966247473176)) (node (node (lf 6509830173) (lf 720650709317632008) (lf 6509830173) (lf 6509830173)) (lf 14497120392) (lf 2023635) (lf 9150404801462079504412))) (node (node (node (lf 10000343173) (lf 117659287601196) (lf 10000343173) (lf 10000343173)) (node (lf 792726454291169416) (lf 909834881834975254) (lf 792726454291169416) (lf 792726454291169416)) (lf 66526963769431) (lf 3457325)) (node (node (lf 10805715085) (lf 125356540198966) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 855775194034716710) (lf 1482805) (lf 1482805)) (lf 1876195) (lf 3391869)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 118754235842640) (lf 13356277955) (lf 13356277955)) (lf 1941677) (lf 8265096191712208519192)) (node (node (lf 2886000675) (lf 7453367386077380771848) (lf 2886000675) (lf 2886000675)) (lf 8707854107422429315212) (lf 7986798647) (lf 9150359772062875484200))) (node (node (node (lf 1122313) (lf 8265096207105371308084) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672508964) (lf 7969714100451206758426) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 123709622493337) (lf 3342663)) (node (node (lf 86321931657363) (lf 9150666026733141884986) (lf 86321931657363) (lf 86321931657363)) (node (lf 16510279846) (lf 7969849220534656024624) (lf 16510279846) (lf 16510279846)) (lf 1099008066820260004) (lf 15436144742)) (node (node (lf 10478020867438799912972) (lf 8855473108646722584676) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 14295867589) (lf 16040911055) (lf 8486511163792654336024)) (node (node (lf 125905692565667) (lf 8191210129628363997196) (lf 125905692565667) (lf 125905692565667)) (lf 62128917192783) (lf 140754200461528) (lf 9150404808059149271080))) (node (node (node (lf 81000833945388945089052676) (lf 125356405981236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 8191102054232423186464) (lf 7449485359) (lf 7449485359)) (lf 14832803997) (lf 3440987)) (node (node (lf 7822230220957885309074) (lf 136353133035596) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 94905178124558541550665754) (lf 1071953475720249392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 135805189808295) (lf 8855193843688383250456)) (node (node (lf 6375612447) (lf 855771898385514528) (lf 6375612447) (lf 6375612447)) (lf 14430036163) (lf 1153054011731837104) (lf 9150341751067296202780)) (node (node (lf 8412526040113556504708) (lf 765693307493105684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12544308436063486623812) (lf 3350935) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 7527109346167288709164) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 91266444738582) (lf 2751782921) (lf 2751782921)) (lf 135804653084887) (lf 3391773)) (node (node (lf 1695919) (lf 8855401025763917086774) (lf 1695919) (lf 1695919)) (node (lf 97318524526761) (lf 8781623044573571514400) (lf 97318524526761) (lf 97318524526761)) (lf 1585320401457315872) (lf 3457393)) (node (node (lf 1677893641) (lf 136353669906516) (lf 1677893641) (lf 1677893641)) (node (lf 105015844126878) (lf 909835983359918150) (lf 105015844126878) (lf 105015844126878)) (lf 16040878283) (lf 8264961083723387158552)) (node (node (lf 123705863954589) (lf 74773770190856) (lf 123705863954589) (lf 123705863954589)) (lf 13758980291) (lf 958565) (lf 102265050841116))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (node (lf 96768365985928) (lf 108858631045142) (lf 96768365985928) (lf 96768365985928)) (lf 53332287332377) (lf 3227961)) (node (node (lf 11879587985) (lf 131953610063926) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 972868785957175334) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15504007363) (lf 3506557)) (node (node (lf 102815008776339) (lf 1117019159478976602) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 130849266532432) (lf 13624729795) (lf 13624729795)) (lf 15906676941) (lf 9150539907251877609496)) (node (node (lf 11476983971) (lf 972852293282758664) (lf 11476983971) (lf 11476983971)) (lf 6376005711) (lf 16712130743) (lf 7896017203845363302440))) (node (node (node (lf 92919001391241) (lf 116560312827956) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292621) (lf 792718203792261146) (lf 97318390292621) (lf 97318390292621)) (lf 16711950553) (lf 3244369)) (node (node (lf 117108525670547) (lf 117661435084876) (lf 117108525670547) (lf 117108525670547)) (node (lf 450585) (lf 891809490222497840) (lf 450585) (lf 450585)) (lf 1892455) (lf 6715317487938654404632)) (node (node (lf 121506572230805) (lf 131956697071716) (lf 121506572230805) (lf 121506572230805)) (lf 14295801989) (lf 62129856913489) (lf 8486529178191163850776)) (node (node (lf 125905692598437) (lf 8191327223218675843084) (lf 125905692598437) (lf 125905692598437)) (lf 12396716473473078771728) (lf 2105589) (lf 7896161319033439420456))) (node (node (node (lf 95118293049477) (lf 9150666023434607001652) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 7969786161343779700768) (lf 11879702699) (lf 11879702699)) (lf 53332690034775) (lf 3408225)) (node (node (lf 47832447000599) (lf 8855401042256591503444) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550750362) (lf 7969885257028256448574) (lf 12550750362) (lf 12550750362)) (lf 1108012517094375590) (lf 6862963498122637312024)) (node (node (lf 4228112407) (lf 96765278486576) (lf 4228112407) (lf 4228112407)) (lf 15503909063) (lf 1007735) (lf 7527046286976412385308)) (node (node (lf 88859811120685952419553286) (lf 855765300040679444) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 119311307530389) (lf 3260681) (lf 125355600674856)))) (node (node (node (node (lf 1597587) (lf 102266124582956) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 96762392346646) (lf 7046766629) (lf 7046766629)) (lf 1108007568621101266) (lf 3244321)) (node (node (lf 2214731789) (lf 12214550582) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 7969786163542802956324) (lf 132503030833297) (lf 132503030833297)) (lf 1153045214564942040) (lf 3408249)) (node (node (lf 88520954912905) (lf 8486511197877514797142) (lf 88520954912905) (lf 88520954912905)) (node (lf 516129) (lf 999907975907491910) (lf 516129) (lf 516129)) (lf 130857723248842) (lf 9150404799263056248856)) (node (node (lf 123705863938193) (lf 8191075019440519381000) (lf 123705863938193) (lf 123705863938193)) (lf 44535388921869) (lf 2007269) (lf 125354795368476))) (node (node (node (lf 13221798021) (lf 9150666019036560490540) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 6979977238) (lf 11611234467) (lf 11611234467)) (lf 14564384981) (lf 3350935)) (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 855777394668585002) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 10470088732)) (node (node (lf 102265051635858) (lf 16643981402) (lf 102265051635858) (lf 102265051635858)) (lf 15235375299) (lf 62129856897071) (lf 8486466127796380549144)) (node (node (lf 55528357437477) (lf 76971182833676) (lf 55528357437477) (lf 55528357437477)) (lf 7449731143) (lf 1117028512710705334) (lf 8855247895680004816936))) (node (node (node (lf 6198790635083801870468) (lf 8486466143189543338036) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577765) (lf 855768598575562778) (lf 130304007577765) (lf 130304007577765)) (lf 9150593986187843240088) (lf 3424597)) (node (node (lf 117108525703317) (lf 8486529206778466173004) (lf 117108525703317) (lf 117108525703317)) (node (lf 434217) (lf 999895880608383024) (lf 434217) (lf 434217)) (lf 61029808136231) (lf 8855139800492854706200)) (node (node (lf 990879889489084564) (lf 136354877866086) (lf 990879889489084564) (lf 990879889489084564)) (lf 125907840311429) (lf 1657386792662138960) (lf 8855473066865280729112)) (node (node (lf 99517413499013) (lf 999880487445118996) (lf 99517413499013) (lf 99517413499013)) (lf 14430150867) (lf 2007261) (lf 116559507521576))) (node (node (node (lf 918820095555379332) (lf 9150422830154240180278) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11745452199) (lf 7305766425083811184672) (lf 11745452199) (lf 11745452199)) (lf 123710025162911) (lf 3391845)) (node (node (lf 84023517546408279848181766) (lf 14227816532) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 499765) (lf 909831585313407038) (lf 499765) (lf 499765)) (lf 57731273498665) (lf 8412490000317058220056)) (node (node (lf 14966595743) (lf 972888578441543754) (lf 14966595743) (lf 14966595743)) (lf 13356277897) (lf 1007699) (lf 8486276978811053899804)) (node (node (lf 127005875298467) (lf 972858890352525332) (lf 127005875298467) (lf 127005875298467)) (lf 9003002018649834406084) (lf 3326221) (lf 9150666016837537234984))))))
set_option maxRecDepth 524288 in
private def p19932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1164250c4a50bb612822e7c5cf034d2f46060817b02a204e2038c0a100560e8c03844e9897a2f42271c4e309d2164a5efc27b054d2f7619d83390b252f6e296852497b312bc2664bd788da178a5eac2bb03d9183e0c2860e97970ae407a4b9d8aa612d42924b6f887e0f7c5ce432b86560d925b0c54701312d660fa801106cd183e1448b6e83ef0b145d4860f03ed2d1e2948524967f0e8c03746b9892a064a358c2890aa51abe06a81c900451aa6197837a835f0b140d7860f17511a8e29782628d3b17945af46998166047c017864480070114001469181c22d62347c16b1795014e2ce8b6080830104029405180820142231c5d108c513162cb84c480e30184038423b80ca08ea1b3c04706cd01b6030806c86cb011c1b2436b808e0daa1b4c04706d107d602281f483ef01140fb41018086040207dc04301f503f602180fc81ff010c07f40f9808603e2037c06100dd0e961e883a4856f166c15b43f58b320fd21f9c59907e50fc62cc83f08727019c1c944658ba21192177c5d305dd0fbe2cc83ee8d1b0c0c5a3468986022cfa263c597098d13062cb84c08987165c26145c98b3a1722340c6a30d1119a635186688cfb1a8c34046538d621aba321c6b10ca518ae358862a8c2f1ac430b46378d3a18da006c6a9001918d632186348c63190c318461d8c86187233dc67d0cf519c633e86708cc719f4331461b8cfa186a341c6990d0518fe31f86908ceb18fc33a46598c7e1962339c6730d1d1a2e339868a8c4319cc31046398d1a18e22eac6b90ba91ade35b85d48d5f1abc2ea46ad8d5a175235ac6b50ba91ace35985d4835f01140d74ba9817e010c5d44b8b88de2e2a5e9c0ad005a19125dec5d11779173e2ce85ce96cf16745b344cf8b3e133a101c04b0405082e025820a840f012c103420580960812104c04b041110062d08400899b167c26644d58b3e1352268c59f09a1134e2cf84d2880f168420344038b42100a1ffc5a107fd10162d08404857b168c15e45cb8b3a172a5c9c5b317250ae62d182b89687012c5a14bd18976008a2e4c4490b6a17225e7c53b074d0dee026837a800305c41628000979b0d1c1a048e1806223825e5c0bd020a03e25e4c01f06c12f1e00e8140976706c40f54bb186ee10825d6c32d1765237e44e82d912751aae1cf88de84e3116425341af84e206ba328c6470d56194214fc29f013102160428bad01f52e9e01b80828c4f02341544611876601045d846098c120212300c03900f907ce198838883e3124c32a400d8c020212001c1f103e9000602080010ce6189c0f9800d00062e9a000c0410bf21844000464f8c7e193a5e2c1b303cd195604283d70caa18025e1c27d0ad12f060d881e6977f02241514bbd87ba11dc2324bbb88ee250a5cfc04b173d2ee613c82a28bff196431f85fe976b02c412e8bb89747175434f86b10d5d017e044808f00bd17ce2f98662973f09e45cf466d8d6219b2350c6a30d41181e30380848cbb1ac432e431b83020c6a0acc0af02b12d460568bb48d7702245d146238d3a188a34dc043010a2eb4080463b8d7618ea2fec6ab0bf9161e2c385d516a21a6a5dcc03700f92ede01c8080976b00b403e45ef8c9e02142f786088c07180c0424bb3810a0d9c30186498d3a19225d8c32d06cd0006028800101f12ebe0be831680bf00bc02f46058c0a0212306c69d0c192eb6306869d0c0518163028b7b01f105660ac8ba28c171aa43054bab85020c5a5d4c17101f11916024805e862b022418a46258d521912307c60f0d1a18925d3c0f900a2182c35485f48bdb17b43134ba5850a0b3a0f8c627010a17b430341e983d200540f841af835e07ca5d1c03500f92e860258285173f06c4101469780960a140d882048be317c434b431581160c5a189c31501260c4a5cec5a1069e11b41ff46a78372164a2f9c5f30d4d2e6e098814c9733037415dc5a3057517362ce84490b992e5e2248b958b6e2e425c9c59d0bca17225c8c59d0b992dd65ba8022971f03745c6c59d05752e2e0cd80df02bd2e262d083df088611bc06f8400970f168407282ba970b186432fc6a30cbd196e32d866b8d7619aa5c1c59d0b91199623581608823104432d86bb0cc918ce35186328b6316c421880f708252e06140824696ff167c26685e107fd238e0d982f691c3012405a822d00bd108e19b842291bf237c47084fb0a0e23a2470c8ed09fa239a46fc8e311c2140446f45cf8bce173a5bec089011a121a5bdc68d0c1d0246048802296f3165c2638b778baa1a0435186b296eb06d42c94b738b6a12025b8c5690ae609f45b7c3cb01312db606183e896d711a41d64b698b1a164420f448382fe120a5b3c5b30b992d9619983350b252d8e23483b08357021c04781a6834b06ac04481a496c3115c2e74b5f8b3a173a5aec093034d2d6e05b82a68cab1aa432a4b5981a207340114b5784fa154a211c3c107351076211858f083912162d181db09a91206242809509012d560f281d100452d4e23885e296a31aec3564b4f836e091a5a6c69f0cff1ac433f4b4b8ba22d26127862f8baa18bc34c86b4924311a42f1458b8b16039c15d49058b22163c27b84f1050e080a47bc8f7120a10ac49048f7885e10d447b4b4786021e025a2c3e107c6008a5a1c1b704fe082a5a0c5d108ee0f742314b3f8526093a2e2c5950b89) (ReplayFast.packedGroup 6 0x1c3a696c3db1899161e1a28c0885670acc2c34d2b80ba0e32694c06b029d228621a88a09a0f0bdc683813a9a4f16d42c94d2588d2127a689cd130d091ec60e087b09a470b8439c4bc3978615ca690c5bb059d31362cc8c4c9a3f0a842b64d1d85420a6c04c4d1b85c6215a2b8c33d0ae134662db85ca9a2f10ac21a891c9a2b01ac31782508fdb13f463a47b98f720b8c3f64d138cc60fd2688cc690999302e60583f49a1f0d146484d0d85ce1f0a685c38500660e323f6c2df0fd91f063e082d51085342609d82f69a0f0c441794b7796ee130a682c2890add340e0c7818b0e9934062d5889a99ff025418c47b585ce1ed267ec2df100533ee170876899f316742f385e299ef0f940114cf586863252270c13302c1083e10784e099e70fcc678c6630d0908c614e8230998f0bfc6634ce985fe33a2677c5b909e1106e2c8858d083533b61a88c6c99d7075c267465b9682196c60f4ce986061e22673cbe9029d339633183f299c712ac27d8c5099c30c441664cdf8b6613c266ec2df05a21f4266dc02319b30f9c2c94cd78bd215a23dcc7b905ce21aa66ac3e71809334e0c78c6299a30b9c3dd4c0d8b3a3032667c5db0ae533362f484a2999717142d4886299930b8c4ac4cc786061e2a662c58d0999126e0c7849a998715dc3294cc18d3e171265fc0c101e51cb6217872c997b10d4214886099770b6442246af83b21aba000c21700012e6e17e8b9a98f70ba463d4c738b4231ca0d6c02703592cfe0508b3e988f09ec6234cb98bd215ca65bc5330ae52ff62338bfc978308a45e04c2f830630ba4c4c0b1131132562388c94996b13ec6104c31850e30c2347c0430d1d014e2f3805297eb14ac5fa4b4f84fe2d3a659c337071132c61418098995f11745af4cad88961072655c279041132a60d88206994f12bc29584ce986b30d42904bc180622f025cfc227173d32961e589c5830a121a4c6c03b01e505160a289c5149d045e08b8993020e2632651c46708011cd62d685a912bd1c9e3ac8727068a1cd2650c0b70941327e2dd84ad09e1327611680b5055123a6487834511d1326e0d981ea8973164c5b282d38972008a051c7210e1e0b4c3b440518232028c0284c2f8786121a4e1c52d09760e5c28f49b58362082a4c4c2570c01241e21684310866241a0a9c15300fd19d61ed83ee893730bc24d4145829605144e144058b22101223dc47b0cea184a1d0c9b507422622003c64b0c922dec301800701f5326625684ce992f16442c6842089f312ac26044f589f2163427a4c958a7601ec1d8421182e20842649c531099901be5f2806e99230f641f749db809a01241c6498f8222263a08bc119022e043c4ed4b2199222c7c26d8b209923137426f8b3c991f012c2db82ce991b09541514c8b80960b3a644c4ad09ed321e28d851d09e132162c881ba8037005c00d8021168a100a641c54f190312d42784c7f86620e6a5a9c07d16a60202080c171017e04025f0c177017a041c5f04c7d87ca15c619f85928adb15b42ec857098f70b9417087c098f3111424f4c6f85d21c72338cba318dd18f631e867108c931de38d84fd0e31319e035830918cd31d62d385c498e70f7c638c5bd0b2531be23584a2985b05f461643ed8b060fb42624c6d895a1332635c5db0bb20e541d64c6986960d640114c67829e2e141f94bc980262f22632c039010528c602e8236937f12ac2cb8586937728c44df839d137528c61cf83a114612ace51582c51565318e617849688af115c5c14c618cc60fba62fc05d0251317623883ac98b7114c2004c5980ba04aa5ffc467087a2ffa62bc43718ab0f6c1f84c53804a0142628c6b50d061302627ca5b1506051c4e645f38be60fc25f5cbeb0d65313660583ee977316542e2869f0cfe194c2be84c2938b05244e24a7d84fe06dc1024a59844e2ee2336c2790362089c10246518cda19dc24b460780ca09ac303436b87760cb41b583938ca20e4a108c0bf0109071653e814714b106b610881ad0389312e07082bc93970e741d189ca989302c412b8080988f02dc622c17d0131310e05b8c4182fe026261fc27704aa30f60d982469877007c6138b4501d930e60598c378062191261ac5270a5a0e6a619c39f00dd30c6276820a985f19ec35b4c2d85020262615c52d0a4102160218084985300fc0114c27896e30962dd859298470efc26c8366855702c404042a58556022c152484785fe211a509c2c31425308625584c2983f0f6421483f0983b119c2f14c1b88ce0ffa60cc5b7182f17942e540f5818204e2077c0f5002603ba60ac3ff182716442664c1185020c62607c5290bc530362f285e29817198c35b4c098cba19fc260858307dd301e0f082bc980b16f42124b71816e127c0bf8b70980717a42f14c018bd2129a5ffc3df08012ff622683fe89a70d6c2694bfb8b7a0b325fcc1e105712fde12082f697eb12bc28f4bf380ba0e3a5f8c44b083d2fbe2de8443083d2dfe1aa8b7e97db19bc5f5c65f07e12fa630e85d4853f12cc258802285330a6414f4ba3833e065c04c463b83b60ae230ac44d093d17b631d861486372e8c2e241f584820bca022c28105e20c6a004c0450c9a19242f68603001207d25f3c01303cd2f962fe86468c1700a4021809f17ca1a3c30585fa97cb052c0364be3896a147a1d7c53b075d2f8616180f8894b)) (q (ReplayFast.packedGroup 6 0x316e2378c5a955b0b0c5564e4b86aa324a50ac2c3058228522f9c5f30b89322e2dd8c8a9c8f13b467e4e0b820a391a1d7c5291c1501ee03d83ae9b5f11b46d7477385fe1dca724c5e5196d134e29b84d2839f14e40e7445b8b6e116a61dc021187518162cb8c628757010c30240078086001a1d4c3ab0bc20ea2723c16b01f5084603182109c8b165c3294e438b320be46054e4186ee112c1c64e3f83162e1271ec67f098d38ee2668d3718d138e62278ca29c6f0c0414983269c6b074c15c4b8587b6032c1f88b85173538ce13e8c429c63017422581289c5f16ec716c1fd059d38ae11482ce9c5308b42b64e278b1e031a712c29b0a9215b26f0c0ad0101210e6f08acf064a2a0a051c0a31085388e2de84209c4316341664e1f83f206ea70ec4eb0b25386e09182349c33061418b4e178b7613da06bcb4501ae008a70ac17b028103c601e80f09aeb008c09a82f48f670f941a047358b7a35d2386c7350f651b9638682e30dc9384e0a88e1185ea05f46084e0f83ce38360d88d9a9c0f20dc0b2456f8a92381c2b748c38ba2174c4614e0b8a8a148266cc5b919b12f1e5e382469c1303740d44e0784ee09f42904bbf84ee091a419c4af099e20cc01f84cc967f024c5df402b80562cfa702c18102812f9e00e8be69c070cc401140fb817a03ea6bbc33d073531c62cf8c710b3e37b46bb45e78112179a700c0dd025137fe6cd8bfb1bfb0a141024dfb91a60c3445c4df9895e14c45fa8525036637ba6fbc2e705d21bca000c10f000137d617382d90fa12c265498b0906422b9248ccdb7123223f206bc0d7026a031a6f8cdf116a937ce3e8830d0fa51ed617187b484972b3c551824b157937c606a82ba9bdf14942a48246906f03540114833895e14945e284ce905f20dc4198477105d33f614382048f6f0b8c3db4cdd99ba0b8c67e4ded8b7a33626f5c46f168a008c06b8400980711ac6014de980f631726f3c0dd057933ee67d8d2f85c634ba6f2c19d0941378e2d585c49bc30c7418f8a768e470c343914c7b85c21f0a5dbc74b08ee1d0a386c70d18f62eda372cc7b05ce1b923e7c7cf05aa0b5c37847cf8e3e0b943e74ddf9b2a22426eec2e905b20b9c3734cf988d633e26edc0c30b2535660468095035134360b0812102c53376686887a875f11c41d747c199ba1f0a3d9c5a7125519a63348d590f8119a617187b2860b0c14334485985c621626ecc3c70719375e4898765085a24b2411c2d90e411bf6411842b08721bf2411c82308661bea6eac3db0cd5374e1b7838c905b20a4416842d0e0137465a086528147170417480a29a83350443d4dcf832e0544608470d98f61c326e6c08b01120c626e5c19d094d37262dd84f29b8f369415c4c7d87ca31f41a04dc585b2224a6e1c45918011ab62c782ce8cd719ac3564dc180ba11641c74dbf85ae224a22bc5b308ad179e046848a88b7179c22d8b829b7b16dc22bc5e708ad36ee1ec891a9b731a0c65a4db787b60f7447c491d8e9a10cc48e473d885e10ec39e4db585c621ba6d9c2e90eb9345e16c88ae91e7345c21788f298b7037c62d4db18b72164c169c4b705a536be299834f074d36b621589249b5707e46ae46eb88721baa6d4c4330ea9369e28587ee9abb01741194cfb99f621ea421cd5d108536960e481d90045368e2dd81fd096e0dc427b4da185c6219a65dc2e31975367e18c8289050a13d26cec87b05a222e26cdc5bd059d36661f28c2690d30b8c434485185c621426cbc43908561cea6cac2d905ae1cda6c9c2e90e251ec60e187b0900f0bfc4034d9197ba0e226c7c67d19691ec63d8880e9b0711c46c14d6188ee06443284809860220225a0c2ff1ac1194621886511681363601d8bb29b171d74170886e9b130a5428485609a47348c42b4d878b6e361622e8b909b0714cc6064d818c621a1a6bfc34f1aad20c618088309af706f415c45b187ba16c25decd7b071116c623b85b1177935f62b988e1071135ee5ee837a9af30d1433a8cf1098d121e20f8421078e121a6bbc3e516a935d61f285929ae7197c6b983f08cd719ac2324d7381920aea01cc15f0072058a6b8c2d1113d304617b8c1105e917362da85cc8b9317942e44d6f8a6232620afc15f02c602bc0404d6d8af631326b5c59f095a30926b4c1dd09a9203617f830110191ece16c82e70f652ede16f86f089272cbc54a8493167116ae2d585a711652e2e23780df17162edc0b1480586022012421c70d05ae210a6b3c0e9057535962ec84cc9ac7219c23b88629ac30c044074d5f86021eaa383c2e90e0d357617182d105c21c7a6adc5370999356616882df0f9d355e23780df08a6101a6aac5b708a22e426a9c5b708aa2e4269ac3551a6930be1e18c2f090e35460c282f499db14dc6764d4f88aa2d9a6a6c45d16cd352e2da8b909a5b17446964d4987622d441c4496780d6259a334c1c316f116c633786690b61351e0a8813a8c33186430e86330baa160415b4d458a6213526a1c6330b0a0ada6a0c1c3108134fe01a80b100f934f62df85928f6f0b9c3db4d079a0e030417b48078602201a69dc09719fd34e602e83888637165418d4d378966072c2674d358a6231b2475c5a711d5073e25981cf099d34ce2ce85b70b25099e14e826698c331843424d0988d63422698c3db12330f6448c477386060c043b94d2f85d2) (q (ReplayFast.packedGroup 6 0x265608c810b132925962c782cc92c7258c4b28ce69327012c723498f9326263a752c0d5180d34561848d149d47168c2f147f9869e1fe2750c52b048a31a45ec4e9f860239126d3cda712853a760c284889d37176c2ec83a69a8f05ec15d80c11a8d37562e885991ba937a629d8de89d2716341654c4585123112311c0a70c453a462a983c50a493a0e2dd82cc8c4b0ef43128368991b09dc6464621836e2e7c13245f98c4217e2737c6a70409391e0d889b496b30cb4741462384de180a007c26d076a137420a86570c92188c5ac4007876a05ac086840d000e002c0074007821a05ac20680069c3b16440634e07891a1222694c4e709de164a0f8c4e51c3905be0b781f0800f001c1b24c9d8c26193c1b44c59881e0da2614c3c906f52fc60bb8272876f0cb41b341f1876e07c2139c06504e6180a4dacb65185117be0bb85ee8c3b06c411482048b9306c45ea4415815615741eb40f184522eca051c555193901ce039816480ab13b41e4805506f60024748405581e206140be85c900aa1114250405580960dbc051861d0b2210541f38b470846015401181b103f20ae466e4055802a0d4c7238055071d232615c82bb0f0b00ec076461d89da03c40c2836f01460b1c62c8529062205f4044804b083e2fc4213837d17b239bc0d8866d1c8e15cc2eb85db0832145c1d38cfb136a076415d80811c0e03243cd88c90c3a1b8e18083030f0918762cb879b11861754359861d0cbe3a4c38186e31a521caa749c2e9129a24fc62b8916919323243ae4e7f85fe2122423c2f9108d39be07880a3030a0b1c5f88e6e9993332443748c98f3e24344648b85126939be15c8cfa98b30f7c73740a3814613b41438e92920310e421d8900936b14d414e8e7e814703c42768287041205f405181b988963162078c4ed037200242e480f10ace26d274cc8cd061a22ca74bc8af061a232220cc419082a164a74ac815061a207a391c7230e4126d6276800917f613b41438209136a0f5402e82b901450f561ea820881e313b40dc800901e22dbc211498f931e26740878a0c931f04744c740f1850e13b40dc800901e22fec749c9b5057103c607881b909da00241438bfb04110f564da823681e306e42768287001217242118cb7045603c42258bfb014503c61c7835307aa00740fc8e9301e203cc0ca812a9d2704a4051441f8b7a107a0dcc4ed079206e41bd8e9186762d1a747c4fd063511c623883a6837314a427682870a4a06e41eacbfb041501b6050839f07660f540364e8787923a1a746c59f0b4606c40f64e879c8e13b4010837a92a323a44a840ff82d6103407f4ab380ca3a1a2ffc2cd0302031a1eac5ff07a9126e181849a8c531514314400f810a001c0078364942b28545594e8b85ee06041794bed83321282231c3db17da118a45fc893061a22fa460c8c1061a226a2b7c5290add1fce582831f151d186e1ec842b07e1053635b861b029905160a287f2980311346004c1386aa304c5fe4e898b821b92743c27307552e762ec8b9c9d0b07f411a49b389ba26ca0c9c14703253a0e32483669d03193c304436b881e11841b54de783a6379a202c0d3088604a21adc46d06b610142694e7f83a6098273ec2b9057600ec73545dd893e17842b4425784ae2d422ebc5d70bba15ca3afc4fd0ebd39ee1b984209cf302f407e4c79853a32da2efc5df0bae31e404c4e7782ee03ea628c4ab18a131e623e8c789ceb240c21d87329ce710d421c874e9ce313ec3d0429b853607ec11a4b718bbe175c2ee8b709bc337842b44b7199722dc46004bb7976e1d52737c43f083d39b629784b50a4139ae120824503d536066c086889cd3376c0114e6798123302732c035010510461a284109cc714e40f08c989c67075c29c84ce9c1737b40114de1879638ca6a8c5310ad1060e0c18d5082eb05c40ba8a4897df17840b04a5387be388a016c02d1bc127a61ef8bee882332441ec84108e0b16642cd8704875f12d41d749e38a8a2f8a36bc6e105b21b5a4adc95b150d26e64948761085a243a4adc325063e2b424aac58f0595000e13684dd0005253e53c831d150d018e032806314a51fee2068e0a80830274020460982da02a430447f988da101a3f9c9b913c6051c4f447f18fe225543fa87ff09f61fea3f8c94f0ff21fcc28087f08ff313f428387f8929f1414285850d129d25564ad89550a0625424adc4ff0a12256a4c9c10b0232046c4c94a0382da280a651c32d07760d9a177c44d19450ab615682ee955b0b1455641e7806207b40f3853909991ae605486b884ff2ed412b81ba836f06dc13f82029cc33954018808b0c89004605981a880130f0419b837a800700241b3800b0022000a3cdce610f36062c3aa4e618322063c371462784fa189c5ab4e4d8a56393272fc0e50579397623b84969cb7008c72cc0d10575185623385e90c2938367068dfe9caf141c416c597177215e42bb8b768f8314c40ed8d37090a133c15e8335007a034401146fd8dfa20b231fc5a3184d18a625a84f28a87151c2904275807e380a11dc7c105be0b5442240058ab602ac13a83b300c6001431f8542800b18a43048005047539561148e538362080a728c27f0131393e1dd832d06c933ae29784af19d5393625785208d8f1b1c726804b05a20b3c3644e4d9c9a1b442db86c705a21b22726c2e30d8d) (ReplayFast.packedGroup 6 0x9bc573406394fa018c1034005809206c432a822900623a3434d8005136905c61b483b7081a2caa05fc16b076a001c1d580bf14d1001632a80310452191402481b104ea026c44c816b0d320e0c1bf85bb058e29c453e820519fa024c1348c69176607b412482f301ba03d43f9864b000a0c840b8400596462b0c58b800514c1192e3258ad68d3708a40188e8d03620124045869b1369226632a809b11320c7c11480311d1a06c40248a2d144237f416388e1136a271e06180d11ad607b244cc32501351a6e2dd861c8cab026c114838306fe06c40db8b9f04062e8413482870d36292c51f8a37145a22645108a1b077202a42ad804702da019432a469b8d362b5c4a7c32115f51a6e0b883210c972b840038ae682e32c140038b0a813708a434c809b173e2e844a7409b870608a434c8a9506fe2a2c04d8a11081a040c54783b500623a340d8804902e208ac6fe894e82e30afc26b85bb06d2192c5bd80fd017626d204dc37f04521a645458a8f076a0e0c54a80311d1a06c402488e11cc219145e98a79057e022c04d89c70c3a01842dd89b5017603040618a1114a207c42068171153a09bc34d4d139a26349611481b100622f52689cc9f095a0dfc2664d118d320aea577c32515dd29c6741866c80a3087402844df953a2a2c26f8a70931b030c4c64d09894e05fc24f4a4d87f22db2501c5d118a128062e988d291ef23dc4a4892d0852244a11fc1f9045d05ce29784bd047e14820b4c16902e205ac0bb8a4c82d328040b48173141128065018a008d4709043514c7f83a60af2251cd0909452f961e28c7e865706dc53e85bb190d01c61958be500e10c3618687969a0b12ec25e8bb097af16845eb4899948a125451f4889858a28b23e1c049005e39a223dc47b03831f0c0df81c1101d00ce01983608e57218c215885688231cac3a184110eb91c7e44488990e3e10ac38a4899885a10e444c48898e2622242198890842304441084cd1958e27541268ae096632cc42ac8adc9963257c4b084fb12b12fae48b84371299000e1de80028c33164c15d80c31369166e032826b0c0514e62f085d91b95078e2cd8619029d073e29c81e3039e31a2300c3451a2639ca1d6c3ad0c020e9a5f4c23f097a387a5c2c23f03751fe60fc82328ac7114c3fc4491831a10dc5c2413187b604c42e98dd517d612445f443d187a2158a5d2c44b02562e9402e801d07ce08546ff4c5986a2278a629c3c507352f6623f841e978f0c5c13d8d0483c7078c2664ba5824e04ac01780f283c70a7c0f184d48c7b073c68842ad82620f6c31e82ac9523071c0ea802294f716f45d28bfa813b02746294a7587be306a3dfc961052a200a186c30d0f211d463a88a750ab22a423a8c55d0aae29ea385c2e319a11bbe38586ef05c21efa385c2df05ca1c2a36fc751031e1b7a3ddc949031e1e92384c7090f760b84376470985ca0b7c3844bb181a6038c011409f82d2027a10ac5b91761003e10a800e821b0ef462c40078152001a07fc10d01fd0cae1da832a845709e411540f18b72365a020c03101e10096012804094a7110c5294b7580963942386c5c10e1901fe0a8807e93c714ac5ec47cf8a52278a3d8c5291bdd11ee15787b085e337743e7427188d209c207dc47b01f5054e28f8525079232c2057c0af02a5064e01d8b74813f027c0c94207840e081415f8269075501ce1788089011638145e380c100e50a162f48d2484130a1410445cf8b9e04aa2b0c345086a399a146c28d0a7e1582517c4ab145e13ec6788e72941f041c5074ebf871e1aa41c64caf8bca32ba75ec59917d536761a483fe825b037c0964c1d88b204b2335c1310cd5241e2cc89068197032c2f94673830204f22a0c6730a812e6e2d08c1c96872e6c5a182f2997732ec6ce4ebb8b721082730c2291cc118be72d80e10575094e184806b0c5e094a75cc35119253ade47d84390e853ad6292851f0506154a6f0cde10ae53ace23683fe9d6302dc0d44e6f848a06ea707c2cd059e0a147374b9b850a082a2f6c13105fa062c1868b9b0bda0ab2687c52b09a9339e6738e0e98170aec15c80e117652d1e74984f2945f10a4687456789d22d1a2b2c5670aca178a08ac1150d711dd618082f90ee926c62cc8c0a935f26c41cf89ae8c2326ec517406f814200940378610802b005400e80ec9d5f039c06a82d2845708ac1024ead807600dc0b14cf78d6615f426046a7818633da202c36f0b7a0f7c2d0835706fe10146cd86a700452fa617e8be917353aae060813a80ff03040bd813a806b00d403f4ea985c621b261ac5e9181d2ec62258bb084ef025c13e827718693a9e01082470506270a73ac435063538ee00e801303d50996297824104c9157e1e8855e924314cc2f48920983b17a460e42678a6a07541334d699c7634dc14f8c691ad12d862a48b609ce70d142604c418af615dc5f54379888e366c0fe81ff057231041f28379084131066738c409b2f12dc1bc84f099cf00ec01881289883008c0688bd498730684252490781962faa47cc83f106a0f4441048f1920e23e421c843b11e12cce7398e7487870f0c620465188ee19424cfc229187123e64838923120e10dc47c47538ea62ccc2ac8ade8ea7155c2ad8aea8e8311dc497472d8e5a1d4c39b84290e811cb63968d970e5d1cb621a872c932b2654507810f133d)))) (q (q (ReplayFast.packedGroup 6 0x2e2dd81b1193e13c40f684b70c5d001e1bf8229006206c40248203050e002c13a82d319be001a005c22900ce06c4036400786fe06c41148203050e019c02181b7174200c40f683830092241475d8b9f09ae0014003802900460ca4005402981a20104063400b973e08a45d081b1006207b40db82f304060a1c2b68097012600141c1837f0092008c1a4802901ba04e4051848900ca1d44005803515be2b6c52a836b15a500d6190808480532e7c1148ba10362080c143856d04d2025c04981b7020600141c1837f0082028c24480650ea2002c01489f10ab227f2014c035017a0c84014406591ee2c245928a6308c224f2003c0310ada0dfc1c18049120a3aec13480970126135c03680230692001a021c22900621a642e44007800e0194021406d806207b4024801f1cb5019e1bf81b1045201241018287099231a403684f080cb028c47b404380862a5c5468a8314ee2a2450683b900ce0edc05580470bdd010e05383b9008628ec5148a3500ce0edc0238e8080870ee4054804302d6019456a8ac10a82181a032c16b008602a40328acf15fa2af45ac859a80cb010c032809f158901960b5804301520194139816f0c12192432c83b707ae381c59440a781522c345238acb163a2cb40b6804300ca0ed45d640078ea215742ab800715d101b605380d100d9029e0208e26800f15742ab8a23000e2b62051c48b094902161928a8080c70b9c3694041845200c474681b100920aec0f684c918d203140208e610c8a022c612861c808306c4024822900620aec0f683510996132402083831d1a049c057806d00c608ac53e826280db08a41c18ca916ce19a2020c041010a01b204dc7ff05261eba042c1b1009201045e080310696396a036c37f045200c473086450116187464f81b1045233f427284eb00623a340248593018a391a01aca1f15ba2b4c57187fb081a02ca014ca27159a2bd45838abb160205ac05383bf00ca1034042400b9466286450f8a271482011c611806502da0efc3248622800b002c51f80051a4a026c1438e55036208a467e84e509ae00d4036837f000a002c51b83b500623a3402483510146018c4f08a3d144228141db80ab0c8e17f401489c104b200b2014c029029230ca051c09b050e39540d88229006a01b41bf800b146e00c4746804918d233f427284d7076a011c51e8a21143637b40318067076e02ac1358a050c92180c0b381750796122a04dc005045200c40d8809b000a08a4654838316ce0aec334409f80ce3a041db406d800a08a4018806d013e06dc6548e4d1cda2eca04fc005045206c4018809b813629f4056406d97ca0d446924035800a08a40d880310cda2e7c5ea809b06960d4462980310452002c5cf800503622f5405a8a59049219b404d84e504ba09e474680a3009227844e08a3d00c600a4502814900d9002e002838306fe08a40d88049001606dc5cf82031cc22e846548905050e040c75d8035163227e45918ad715862bec05e83b9015605dc1618ab2806b15b426b804301760ed404f80bf081a0da432480f913de27cc01a89f681f339e473b8b1315a2156c5b3892d05b61f9205fc9ff17c22c2a04fc3b50c261834327809f081a0da205dc9fb165e2c1459b840d1cee02ce1df8c9c801700141c1837f045200c40d882bf001627ec5978b190212103473c8bd50c260d443278e4f164e0cac5f28e4c8017001411481b10062002c53e8cfd015b39345ea409f80862b9c5648b0b006b02ac5f8400b80160e0c02484d7040200d41da809f0c26193c056810d06d2103454a8b3901660f0a04fc09b09ca0afc0058005070608a40188e8d0362012404f80bb133e040c5ea80bf1cf210340318a68817f018c4f240bb93da2a5405e8109081a03f204fcba90202040c206899f152900d604d84e5001600141c1837f045200c474681b100922a2c58d89f901662f541a584cb06a200d4629852480c731a40628c24806b04242dd851b18d2309458b82cd018a0ecc3078a6102ea2c7c2058461091e03ea005c00507060dfc114816b001600d415f806314fa135c04d809f0d1e184c306864f0c3e02ec58d81150286052c4e9825916a102ee26b851b0159027e4ff89f9076a03fc2068c9c80c70e0c0c4800500c6049c4704063800a018c15d8bc080c708a41c18189000a00c469284cb013e018a056c3b502e1027e0568262813716ec002838306fe08a40188c9f1a2613c45d985e10a76164425b840106c1018e0938644806b06c45cf8203174209a4325803506422c2a01ac007129d002e0b5800507060dfc11481b113f62cbc58c8105017a103400581b7173e080c5638ae104d20a1c03280a7010a0efc59b400b84520dfc58c8383165e103400289fb0ff6184c3278e4f164e062401882bf024e23843228bd30116275430e860b0b76321c668400587060dfc11481b100621a6404d865511320014085800b165e2c642068035138e37f43f94035818229940618229036200c43228bd30116275430e81471d7635ac36c80d503d9002e00280c10176007c04d889902d6195415f838306fe08a40d88031009203e4306861f00162c6c53084950d72027c0a189d316a202b45e980350d220d440f6400b817605ac15f80f90c26193c05480c3018208a40188e8d03620ed403184d706d20d9c206800b017e07c44e38b3b11c2) (ReplayFast.packedGroup 6 0x376c4644369802e0da2247c06d1c5e335c29a86c91a420aec6c682b880670ddc222838d070a123c685828500662f2430c46cd896e172232ac0eb0ca90d7623683e1058e17bc1ae84068d970c0c3ba46c99c5e3a222cdc1ab0575129e0cc812a850b17a429982850b36129a363c5e10bb615aa360c54d013102ce14e80b28d7f3adc21584330e711af62a5837509e91ae668f80988d5f0c0c66946a78d4e249421d87428d4f10bc6d443c18a520f02351c44b195a325c2788ca517f504b60ce812c8d3713f44ae450d818204fa036c50d09fa141c036895c8d2300241c4406d9c5e01b4286468f888a017409581a103321a3c0fd8d9a8d1f111404c867186e634aa336c44500ba06740954659842a0ddc2c88cad1c2e11fc23e820101320164720423380ba08cc30f86590045199613986b28cb3034462f465581b2008a327c2d31c2d192e1ec89068c8f0a9c31fc5e7187118f62dd827b04fa2d1a311c2e310b914364ab850d0fee255c71786228c5f0f1c04c46238a02254a119c1f9039208ca30fc1d918950c8615d8321057118762f083fe8c330f942924613818203b2308c3971d35032e21c80ca887b10f453a460f86123912253c5e908d2129a306c54f0aa202621e0c54f19060f045f143a180d6258a1cec3df0a49079e0458b5c82eb11bc20083e302c5010e021810f02ea0e841ce83a3130d058e0f381628c1726dc0878a44816302c415440ff82763aac71d82bc8093012407f40f9809203e2056c049015901ce0248072814f01240534609809234120c9c0490325181e02486188bfb012454845ef80922ec20e7c049039d054e02481528bbf012431e45c9809218ba2cdc0491bc115ee0248d1c8acf01242b34405809210122b0c0491d410de602483788ab301243534541809219c2169c04905a514960248db089db012475744e980922d82265c049136909d602482748973012462244a38092177a14fc049053d12560248cda891f01245b8446180921f02206c0491cb50fe60248d6887b701246ba40d78092035a1ebc0491c050f0e0248df08777012463843b9809237aa1dbc0491b490eae02484b887270124634436b809230b21b4c04918750cf60248c42865b0124623429980920a62195c04917450c86024869085b701245aa409980920262011c04900450b1e0248b44852b168c490427387b210ac6b9426f8b46303a131c507068a098c115426b868a1584131c5790af63184260422b8b0e3302114c5d1065a328c1dd8392840f164c102c04909d1080e06881ed8092371a07bc0f712d5079e70a816482f705ec0a881a283630d3475941ab8092039c41b417783fe37220bac9af130905c64cb8119142105be087810b134105b62bb857f0be505ae1ec8ebc811f0bf4335408787b6241a026cb4d09f1012e2e886b28093012c02482d90d91012e02482e7010e012c356804d13b6109c22c86cb0d8e322c5cc81ab05721afc3868303031e1b040ed86cd0d9e13f44b98e8e809b01342258e2280930124368408780921af417486d08093323c364804905ae1af2024c6c7011e021c024845d1c02173a0a5caad144904e616182c1142d04c64448ab48247176428f4115895613ec260410d88ce3002084c59719c504161aa8451170617642ed8c14820316342c7845116fd03fe2d08ddb07f2064a07ec4b30362133a00cc01f00320aec35782b88083155c2ae8ae88063358c4364005806208a400281b1008232a453e8dfd19fa38846ff83850012149a07dc9610a12200a036c5070a162002032c3710709017e16c87ac806300c4114800500da048c73086450116187447085bb059a03ec5d9805f17a601941318e6b175501960188229000a01b40918e610c8a022c30e85bb059a03ec5d985d904b6172c03282f7062903ee2958c6c81f3325c05640bf851e0a5441f40bd8b2e166448540bb8b523402059c535197102be2268467080d02b639a8e0a815323c4396406d8452010465481b11bfa001471082bb03cd01060028229036201b4688800501520e1402081b1045200c40548e8d09de139c1b887c3024d02a60d88229000a01b402081230575029e5d88402814704f4063409f863e0c9450e408585fa04c2039c0670c5d0106730803104521914045861d0b762f4c470800500820b342e583150bb231b43518bb280db00c40f684ad03cd019e19e863e808726ec30880431379010602080659cc200c41148645011618742dd8049059a019425682d301821722032c03104521914730808b0c3a16ec0468089133e001474681b10092079c2c982bb018a2d143e186a701da0dc419e8157070a13c403981410bce117c2518ccd17390106730803104521914045861d0b762f4c4cf80051d1a06c4024804109da13941c281e703e22d1415d8ddb0d4e03b4332845e80870e8c51c40419cc200c41148645011618742dd8c811cc200c41148645011618742dd80051d1a06c4273837103ce1f0c15d40078a762d8a002c03104520014322808b0c3a001c1c18b6705761b92003ce61006208a4322808b0c3a16ec74680491c8e12d46ed40058362001411480071952361c67e822b0ada29f472687f0806b02ac2cd400b9b0e3372003c0071b0e002c02481b104520d2c3178cdc805310ac21a87e080170124018822906fe001c00584e50b763a340d8861903d9)) (q (ReplayFast.packedGroup 6 0x12c42598654839f16342c886ce828b200428087fc824b117c75f40b385721622036c453071d018e1498b4a805300a41e04013806614c40318c1300da073c009801f01663a9419081e11796301a059c06300da02cc2c4406d8066049431d8063024a38bc0368d2e824b00cc653812513c60d2c0e885c91bed0496019853100c617a45e18cb90b820a8c59f80b5024a12bc6538eb906b2199422c86e4824b17a402c40fd8bde38e2031c0fd0066018c2988355046e114c2428d2e81fb00cc298806307f2007c69b81450b3603f42e0829d03ae28c467d40fd824a1704230845f01fa018c01985311a6e0fe400f8145002612bc653848f07b60c44332805b045a13a42b6448f994e14c41fc801f1a6e31646fc839b012e151c1238e4c88c300cc03182998a620fe400f80131a6e16f414c43c38b3e12bc6f642998b3e12bc24a4125828a00cc031853107f2004c62c805d08c2033c14d8125025238c40ca819b084e020414c813509d21b446864299975e38846498343108e230c68d8c4d1a5a36ea11bc531099a35141c7858d1c55051601980630c7634bc031803300ba051414e81d7046d0516031805d01fa00cc29883f9002634dc2cf84af015a05142138ebf012a19920a2c0330a62018c1fc80130b3e34dc25780ad13c60d0c23081450312346c14c865d0cee0b8c4368031092d0516031805d006614c41fc81250192278c1a180130b3e34dc25780ad08c2316468d82e3101e218c436884b0f160f640c78c6681fb38bc031c03300c603f433c8e4a81fb16240198ca713c60d2c1e18589057616240198ca703ca078462c808300c603f425781d10776278c1c980c1090206942e0845f028a141424789d714ce051c54946659d7e0e3404686648da729f467e85208bbf023475f450585d21b4c28286dc899f0c0c3b840fd8a62133c0f281d101fa324c1a5840c899f03f426743598b7a167c25789e31bda177c2c9835910662f146bb83c50a41051659985050dd6051421d86e88dd710d4375454d889639ea14cc675192221620a2c9030a0a1f6208bc3110591018e019853118da35bc1a58733078616ec2e0803318b214c46368d6f0e660d2c16d8e630a9a1cb469a8c650532117c05481a5095a16ec2cf8d6b1bb6031408b814500c51cce744854d806614c4636834b1ade162472c82da89e716ec2a6820109e51cb61bf800519111b66484842f11f51b462ed8d508d9f167c70746a3871e001416746798a6203f62c682cf059a03f46fe41a7811a02540d34299895a16ec2cf8ded0467264c167406d8d1e1772019c67900da08cc14c80330d4617746d946a986020c0c3be46a385d208cc14c86790d1e1d72219c6a911ea10cc399467980da08cc14c80330cf2177427e86a28d5310e4215873e8bbb17a422c8d2b17e61aa41e383c90bb919e6019829909fa08cc34786a28b1700141c5450b80123522272c43b085e1cfa139cb651b2108ce2858db30a1609cc14c82331b6909ce28589430a1636cc28584e511e624341398b991b6909ce28589270f3e063c171886f04e619e472e893489cb13942858db289cb13942c582988d9b1d3421a873089cb142c6d9829900da017414d84e48a1700cc27e850b0d451b0667884c48d7b0ba43a746a385d21d8a285c4fd053200cc285858b1256251c3518911170e152a351c42f09fa00cc1ec82e310ea2e646b987a30cf2063c72e89388ccb00240a9465985c6217a2c5c5bd089638c46cd8ce103f22fcc01e8559090d142e14c806d00ba0a6c27e803309ca23342e982f9006613f414c850b122208cc2a5c2e310e9142e27e803312561654171866510e908ce229801b81ca08cc1a4801a89cb0174225812b175e2fea14cc033053107ae010801703d50a6614c87f70a0a254a14cc4fd0a161ff20bbc79f107601ac47240598a5215142b440338b1600cc036829901d60364169854502ee0162247c2e9176d0a6615d858a8327195415d40858bc2333a02cc5a1058e3092019c06d0066064c02c858b1d060614042854b09150216741818509160dd436086bc80b301b40198e2f0b7616542c58b99053234840ff86a30d82152c27282cd00b2150425c8659091e369c06482e70fa61dc404287ea80b3168c02c82b90c0e0e2232cc65905791b2600283888d8307fc2dd86cd09e11a8e0ff83710b9119660028124853317a422c829887d30dc41f48d2885330a642a585dc8baf176c1d3458b9c5e16262e08cdc891f1f7c285890c87831f5c21787d8853317a422c8c390bba2fb436041938b760ddc32c86a2806716ec03683c10066064c240848e83270ddc2dd806d0326151427841939a42123c71785bb00da16442c484b709ca15b43648bfb030a0ae415d82991c76064a247c0330b82123c22f806d1c5e16ec36485a31a4207fc2c586cf0da23a1c1c683851a16001432280b50bae2d945b682bc8da3168c2dd806d09e215b41b883af187e0af46ed87c3004600f41c746cf9cfa0eba2c5c4e709ca0e34685856d016a19122a0c30f06220262247c54106ee1b2424784e503fe168c60280ad19aa162a247c377091e33ba2ebc5d703e1162e2c588c88a830ddc70b848f8b22301201fc03f007a0af2019c06d0b7600cc24785410a9a1b3c70c82cc8d9f152c0c1848a8a8301b424786c91a4213942f4854b0a9a15042d185bb0576) (q (ReplayFast.packedGroup 6 0xaec1fe83f708a20ae40e485a3115a195245dc96b0ed122b639d83888daf051c36b481385ae22b22f6c2bb0c26304208ec813052622d2087c11d1452043c4d5411d822204744c841c58bda272c0e245ed917622142f688d8838b07144e4499794fe042c5124987944e042c54049859272241c515810b150925ae4b58119021626424b5ca09021e266a007ca7312da25bc5408a7f14d6318c00749638b2e2dda4a7c01f01da0aea308c75b05b21c621a6c34d0c222f5a3d8c5290f62147a4a4c5b309022654483816e914b024c04482a6913b04ec608478f85d20b5c3c7479f86260694391879e912f1d0450a88a5113a358444b493b94e615745404939945a042c54347498e921cdc3ad8d790e5124de6988ebc870f0dec1c34925868a280a34dc2f51a8e04aa280c69b0a02141c4a948a3927e23bc45187a8923b1d042838927177624d2483c3db0e81241630684f4920722dc3a08a148f4f1d0415642fb848e206a156c2fb11a21e9c49e8915055a22da3abc7570eb10dd604c83750719240616e88b691f724fc47789591af2245a47bc39717b523d621f834906de0e2a293c4bb0a4d23ce48488dd102e251a478c88911e232d43ad48f1911232d4499894118ae242a472c3830469162e1b88b650b1613da470c23509de0e2a466c3a11081228e2e88d1491431d84487843712891e865f58768810f24fc3d48769122e174404343098f421d844878937010f0c2404345f3996a130c2f9891087431ea40c688ef06120e8244cc345122522364ae8c2112ad222e2ed85d916a20e0c1d84889926e3154487486f89f6141c4af43db90de220c27d83da910724e423b892a90df251c27d894290bb1d044ca876690b7378c34f816f0f4b19fc263875c89231e94489893b119e1d9424889488e770dc419d8d3c8927253449f84771261103e5228a951636124c59c840f02161cea42cc00906620e12427c00907091d5e28085070eae0b74454426f956e084c573415b8576056c13744e78b46139c0a2484d896a20da20cc5b9096a106427b45738a5215ca41bccd90c32008a419cbb71671073e25681ce8f831f0428884f48a872a540858a448737150c1cd481d976e20ca26dc16f103a136a419c481167120961cb801c89b7136c4d184d9134d20760b78119021e282c26e8a0683ef09b40fb45f9993620620d6c5f90359206e748852085070a0c1234819840a148226dc4db13651e163c28213042e26a23c2c9a504422aaa0b8c171058a0b04514417194262ac20b7c16f02e1156e00f801701d901060208b3b15ce156c59747418e82252a0c6c769129a06343d447418e8224f21f3c3770b72108415c82bb07ce1e12273c4e7059d205e27d84ab0c0118762d3861c90230e7c18d480f9c6216f46cd82f703f22dd42ac854c901316a4217831a8ffb228444647fb81ca158a2bac69f0d4219fc2ba477b86060c043bc842b0ef51fce486842b124d1cfe39f884d085e213a3f2c009070d1e6617b8e8b1d551b5618183010da917ce2c185f28f1b0be418088168ef30c0c180877889a7168c601435b86060be43c6423d858e08f464241d789a6075c1ad463d84f218f2096c44f025909ae21a826a80a30ccc5264027804e014205ec595017919ae2e9866a86f316e41bc45758b2e33da1cfc575188101be1cf806e886710cc4dc46db9a061b6c0c887988def0c0417c86f68fc30c0417c88188fb30c04412477786020c0c3bb47d780ba1ba23e9c34716c51f061a0858f09ed1e8e5b2803d807a0d823cfc79b150d0bbe1778bfc8f270b6438f478b85b21b3a3c0c45318bd0bbe1ab83490caa0b1c177477f87c219523bec2ff1abd01060208b308ed70bfc40442fb8ed61e4c17d87808ed70bf4184881c8a73116429c473d8e7a247229cc76b019e14e41fc401d881a00740f64671889619c2130c5d904c11dd602e8bf30cee0d823a7c4590e9d1dae02e819d18391a6e34d89568ebf0d1c26842ab84ba0aaa3acc75f0eb1080e10182ba8e9f0d445f946cf8d9e10d421d87128e9b0a4c129473f886a10ac42d473586f635f20c3c313034a061a399c3570076101a200c4530802114c6ce85ee8b370ae40e6859a8e5b13f474c461b98aa186c48d46eb85ea0bcc099824301311b6636c84351b59099e03b82668dd30e341c7837106c11b760cc84a48da30a8402d83d587aa08d2367c7170872222a366c393192519e659984fd09a919de2258dd28ccb004c16c82e918ed142e2998b6f08da0d3c2858dae8c3b244421a89468c0f0c0c180876a8b430c0c180877e8a630b64459450585b2228a26ac9010d99125606f849489a30ae40e4859a8967061420e44b18ada2e7c27a449786020be4408449588a604a2247c2b9057638ec3c24485802e01f2230c2d91105113616c8c6e873b16841ce43db926a11dc49343c385f20c0440e43c18afe0fba1acc2f90602206a151c2e90e310596016816484fb023415341e184fa08d20a2cddb01d901b61aa844d17fa07841f083e3039500ce1aa805d00d9004e1ac80130a0200cc0a28ca703b6152a009c0330026051417182a286b338bc0a242a38c7621e211bc5bd0b3e14ac65389e3078634dc26541cb83ba072c01140fd858e03f20a2c013046e0b9c0a24237806614ac01985890b7632640e8859f095a181c26641e189a213542c8861c83af) (ReplayFast.packedGroup 6 0x1d72007ce3500a60ae415d823902fa1aec0ed82e906f6003c2508343084e1b8c48b837f9a5a24fa1bdc053017a098e0de81a39146210202cc2b903b20aec2ad80ed03b617a414a8529034601645e4873483ef1a34354877704c61de20b6cbb902d9071647a8610810f000c0298e3510460ae40ed8003010e0ae40e285e90626168c61a852900b215cc66b822d0a8e3afc24e89b2838b0214001808703470ae422281d90bd2168c4a7857312420d8408ec22d071d021e04388228197113472b8610810f0ae40ed8087010a06f406583130346043c1168005023a0b5c38f411d862605c456782e90239068e04280870d96109c1748a01030f24c448b864b0f51032e365830d1d2e37ec35f8e57111d021e04282b903b606f41898003088a0f9c043810f00b60c4c222810f16a20f9c1898445021e061c20e80cb06fe003c211418788fe068c4da41698a0232c2065c445083a2da41b98eb50bb2178424f4087817a1b2c1868e971bf63a6439685a718421a0c16e86b51b2615fc065400f8a5a2d8a001c085057207640438003001e17b40c181db03a6173436a8bb7015706943cd87390eba1d0c3aa897108521812007c2bb0572000c04385cd03b6074c0e4800f06261c8c0558723062622b436a86530c821e6c3818e370ecd02ae0d2896c8007061c04385cd057207640ed81d3039206f404285a300060aec2f68b430192156c309809503060bd417b837b047202ac2f28529181e1a7421385e50b9a06f40d284731c9235f4145822d068626540b486a9121a34b449a41698dc620bc127862d0cfa05a426240ab8b9a0aec2ad809506f6069435880ab17222d7c2c685d91d6a0e440c58651034a1e6c0e284df09f60b5c45b41c5925610c44a3418b8a86241c54980f78216290a055c0950d62229415d84270b9a156c1bd80c9034a02ac36d895712a61d4426f40ab8dc606940b4879b0156241c3a880f714dd05a62be858309563af448840f796422572055c97312c5000e15d8187010e173415c81d303920214001800f982e1794294858d0ade091c290854712de15ec2b9400383b2184c2e6831303b6074c0e481bd034a000c5c8898f16be163400285d905f6024c04b84891d6a0e4444b89850d963a5c74c80f7095613ec4b14003862617340d28169037a0834213818b127225ac11680050702261c18986cb034a1e6c5398a7f001e29ac055800283171b2c1868e971d3203dc255896309f6223a0c3c0870572076404285b30b4612d44d340879046061c04282b903b20aec04385ed0306076c0e481a50b46062c5a181c503ee2fac21c8d950d9d07de0d285430cca1d620e2c1d901da030c0e981db037a109c22f81f7070210942d281c505d2204a0e2c6e3038a19945dc41f7834a05bc0ed8665038b0b5c45c418b909a151422f8e29131d061e411818b05720c4c0ed8085034a20444b5822d1272061c421867917d5061e1898087034a021415c81d303b6062c40881c903b225ac116805b0ada0aec07680c109d2156c06481a510220c4c4c3856d0706117c49c8b510b46061c20b87c30ae6145c4458665038a1e3a0c5c0870572074c0e483af1c4a091a09bc2b903b207244d14087857207640ed81d3010a106415d85ed01da024c04a813703061aec45280c303ee26bc2a980870e42062c4d081a50dae1d8c30886651371062e213899f0e41021e0de879f010e062c21dcbeb087210ec484418b80820ba445a4087834a109c1c080870cca13bc36d87bb031639c2277c7511169021e21285a5034a021c6f1869f0cfe266c36d86a912e60c6a0fbc4190572076404282bb01da17b409b81d3114a07240d285a3041a135c42684b508be02a40a2879f09de00143cd8a4f14da28340fb8a768daf2a544ec86d714d113be11a84ef07191e7e054845f034a263c00282e90eb31b7c0c5878e8dbf29b450682c51171106615c81db0832184436f879f0eb21d844dcc4fb0ec91d6628387588dbf021415c81db083218443918313034a26e41f380a915062c2c36f85070ed126e604282b9096a07642d1845f0b72269e0a282ba88330ae40ed89a708320c4c0d28811136b24e41748cb0916b0b5c45a4419857208b418981a5010a10641f380a91085106615c8005010a168c20c845e934f0c4c15c81db034a263c4d389b382de1cb44b549af812622941ea49a7857207640e4808508be268e2d1884c93430b643d0499f85b2021a0b6c16d1219266e61085a11771021e043884092db165c36d896c81ef06942e9879b118203dc440488f925e223c2e988d0911f192c16b888e92df1434240818691eb141c22648ad834a1e6c4b7481185d237ea1fbc16d1021021615c81c903b20214177c2c705dd021615c81d903920fdc456869d11ea08b415d8655058e0d2404283fe93230b643b44927957e2b4412689d08e5b3a5c3968dfa91eb0aec2d18655058e0d2447a873b071522b61fb82b903b207242d18451087e0aec16380d9115a08b42b688d9840a151469e482390461da23e0ca99064a2baa328c6db124e24d432889428b63249c49a88af0b62250a1fbc2b903b207242d183f70576036432a82c706920ffc2ed8b5f040a0e142c9836f06e216fa1fec36f07090fde15c81d90392168c228843f0bd60aec06c83f707fa0fec4568381000a178c32a82050b261f042df48ad887e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8c204815d001e08c2161c2f9119d003e33283131bc61a7c0e9800e8547109c001833104fa00d40328d67071201740168313030608c66fd88ef02d2274458283a315e5060e46186650305074e32e8e97117e161c62a88da830716ac6f1831b0d3e0d643f085870f1901961988d67097633bc5cc845f00c900d600184d1000600d40a58021067630c40c187b103a608c20c1c035004230c400181830676052c1e4837116ae3ad411a85d907022d7a13ec1db1a1d060e01a85a30305052e19b84d0807f1ad44d88c4d0d060fb201ac003006a00fc0a54273868e11c20a5c75f00f701ec09fc4d10976032e75388f6807f000c01a839709a100d601a80cb007e305c2c68e35057207243d8403f819618ec01a80031ace04fc01f83611792008419983350572074c139814b07062d7c2ec822884e7168c2d983aa827f0ae415d81c903b20354102813f0b1e172c2ec8e350d9213dc114ceb5012e0bea0f8c08b011a154a065c003173238d400180cb006a0ae40e484d103c312ec3d8413f86821342065c003027e359c01a838d005a0e141a182b9037a076c002820b0626032c0f08afd16022c2c35589cc83c31cb40f840cb8006359c18984d7057605c406484970452078417480ca845325fc114897c84171e2c3d041f19d2e37ec2638b4d1bc504fe00184d11c6a04fa0f0c8911c8621fa0d4c8f5038a059e16e82a2827f00d40018d6708be0f9409f838309760d0209fc035027e00841c483350f6104fe01a8003027e12ec6b3845f0f660e0c0a5c14b050e07820a5c55304fa0f5209fc017003e000c2d18d670c32117a038c6f701961da201ac003006a134402e81f2806b38d400184d10662359c2d182b90576076c0648571006a0e140de8331084e117c2d985c700e214446be4071878a0e4418985530116024c14381a9091201c44c28bb7142a1c82038c8c306261c8c74b88bf1d32225c25584fb102e1e344b140358b46145c00184d10ae20ae40ed8331027e0e142dc84090042146c1988329082e09cc2a4820b041a0e2402d802d045a155418984e902ce01c43968665117228540a58047077a0d9432686490d16143c26e8aa9155e00d45534071862607c457d8af3160a2744493807084e70f142a98b570116024c0d481690626256c0f8c8110e4504fe198813e81073a5c47a8dfa801f2c1457d8af300e22742001c003001e38d40f88083040609cc19782bb003e0ea435d889c855b015c0d0812a84e7003c001820304e6007c44e4273800607c40418203097609cc2c78bcc8507220c4a3424f849e20ba139c003040638d404181f105761aec2d18b65075107de48a8e57121907c604180030c3e2092041c0030406168c04180530306000c04184591a55068e2e888fe82db05b418d408786020c0c3c140838006021c00182030b46020c0c1c36f06721cea041c00300ba0e34001805d0406168c22580830b7e2d941c4408381060ae42a284b082ef174444f414995de2a72041c003010e020a09fc5b518f9020e00182030106168c02e86770b7e09ca041c003010e020a047c57d098a2562041c00f0006080c1b8805d0c762e1c05e8e3505760ae40de801f0b46227445280831c36109c1c4834306620ccc0f885270472023c0d181f71a5a0b6444f408f8ef2018e415891500c623fa041c69b02fa04aa007ce35001d016619b836d1d69003e31d8059001e168c49080030c3e003c5c38059011e11643ba85dc80b3000c02c863b001e014c0418d1712b1020e04780030c3e020c0078b870d960c4c02982b9037a05dc0a481690b2e1acc33e8b7912c630842bc858511d20c6c09f8dc482ef37ec74c872d0956258c2e982d9110104fe1f58345027e26fc23088e8827f23ac47485af1109023e001808f170e187c3eb408f80061164007c003001e021e02e8d4d08ba1734042c12b034e3afa007c00f0006016615c802583b20724412808709761032007c2b9174e016400181db03b207240de8313004a37ec007840d00ba007c25d82830d9601743748a01017a2564359867d12c221bc5bc8cb511d1003e225840d003e04fc2498481001e29744e781210109009600182b903b2072420682c30006017415c81d90392007c25d828300b20ae40ed82c306262e9c047802502ee0b643fe417782ee2732012c059057207240ed81d9000601741618313174e023c0a481bd0d9600943eb80bd0d6619f42e18c210a0a10d44884025829202f435986a1041a27344d581831cae1fb4012840906de0ab42fa862515ed0b0e18982b9174e023c02c800300ba07640ed81c90d96109c225840d030702ec0a4801f09760c6c0c187b107ae32ca0c1c4810f4e24742838177139d023e02c800300ba0ae40ed80bd03b207240de86cb011e103400f84bb03060a0e3d883d7066e0e2a0c1ce970306174c45f88d1117a2314283826a83073a5c05e86b30cfa1ba474c872d1841023e74b8e95061a1b2c213844b1cae02ec5dc872d003a0dc4461860f0cce023c1d78545169e13d2047c92f11be1d041ee808f08260b0c43e41498ba625a43cb88bd00d6207a043c52d17b60a0c28f4085950a051c3d44059970e000a007c493090229744fa89cf02921ea2001c0850006014c04382b9057638d40ec86130bda0bd417b8095030605f402c800f0daa1da415c81db037a1284213844d1cae) (ReplayFast.packedGroup 6 0x138a015c54f0aa20cac26b846b00e2011c17a802b0266016c3064071868e14b41cb84708057050c17a82f312d6055428d81c50055011e6e68d9f01021382021c0031732359c0068457026e1afc05d84d1057206f431d8371008e13d4002804280df17143d2869e808f005c001830b05ea04cc00684d106e22e646b38457026e1afc05d82b9037a18ec306805b00870e241a182e9038a171434f8e3d0c21005e001801709a10106161891302d624b200bc371096e0ca400182bb01d204dc71a82b90c762e640e4800d08ae135c246820d002e001411684f709ea16942a785510656091c47b8041005a0324213804700de010c3b4406f8626261c49c806f132e0ed41b3864d0c921a2c32b850f082a24ec0858a1c80df24042838166808f37ec74b88f5008b17140e9869e802f0e340018e35001a005c0cb819f120a18341c48b4f0662149a00bc00d08ae000c5cc84270c7638d400b82b880871c8c18981c5124e1c0a00bc1bd002e01c2020c0410e3e0b5c4c840418626210a015c9ad15fe2bec582806f13a1005e189816f010625aa006c0030b4600346b382b9057613445cc81c9019212ec00b80410a52147c1c883370ae230bc0158b43008616fc2f2869d0ad6056c213822d008a2edc02387430e72196c3a540478e5e118c3a2404589b60a0c4ca4043801a0ae40e480031ace13445cc82bb1c6a12ec00b89c3008214a428f81d901aa20641cc802b1686168c61783370192076c0de8043083a109c68f86eb01020dac02281610d8e08b40788763008e1da427e875c81e3136c298895e811f0c045a4404781ee378c34f867f0cba011c1f88c550b061c947398746808f1cc4610891080570cdc0154041800600342688e35002e270c15c81d903b607245cc82bb1ace011c0478041168603c46e68d3b01022164293836b02ad03c624089c309760bd40788151031602a45af88590245010602380031732359c0478b67015238d400b811d1b9a2f7c020844d12c104760238003001a2e646b3808f09a2005c15c82bb05ea05441b88b67015213d41138842811f011c00680031c6a134400b89c309760aec5cc80c9057207640ed81c91ace109c22f808f168604746e6808117be08d44728381029605f4008414b938634ec74e8dcd17be055c1c8815d029605e43a98aed0aba2cd20bcc92f122a252c32d893c82972cf458a814b0ea61c9a0aec7410506241c5db84df02ba06444a1415d832223ca0abc4bb0a4e147c0228bee829729240858a98823b003415c81c90006134425d801713862e646b3804708be023c5a182bb03b6168c17a815101e204741c0894917b904762408b991ace117c26882b903b6047402d86eb07320f3208ec5a3071225245b240f189022edc50a87150e261c7438d87110e3228bc38b408f86e2337a023c00309a2011c0478d3b138a0dbc20e408f808e168c006800309a238d425d80431ace0aec5cc82f505e60544121820b06de10745be82a71085011e2d1800309a212ec1f285930b4a359c00b89c3057203c402181db057603240de842702d223ec6f1869f0cfe22342f98d1680870f9469340358fb231544184017800600342688e3509760aec5cc80c9057207640ed81c9037a359c2d180350b9a005c2a285290a9217946c1869d182e2d0c60686d102b62d4c213858f0b4a2dcc0ab82f70472146c0218343070623941458047132a1c0c39c874b060234b2023cbb7105e0c04127862d0cbe0fd46df4043884e0d041b1838100862654208873880872edc02188d711ba11dc46d4017806a000c00682bb0572076c0e481bd1ace168c0238b4303e2003c17a82f30dd6005c0978155047231ac71a85cd0902003c5cc8903011e2854459889b112622bc4438a2f114d023e1418bb7105e16c46c08cb4808f00d400184d109760ae42d185b306e22d9436484f6806b003400184d1006a151429485490da213a409982f70a3609cc0068e350572000c01a82bb0a8a152436884e902660bdc28d85470dd605f426884bb1732035406481d903b606f46b385a3010205842ed804700ca0cbc19984b311b1019608e8572808f109c22f836f0f660d0c1c180651bbe0fd43308683011e011c4d840f782de1d22032c66510b500d6001800d0576168c2f58017001e37342d184d109760ae40ec81db03922e646b3854f06e220dc22f80a90b1613ac24084b9081e06a43b4849301ee1b7a00bc2f505e6055c28985e2801f1ac41448cfe801b000c26880350006003468f8017003e00844e18529103238d40408247177e024c363800e808f0c04420400d806a270c006402b99be011a006c00d0676000c01a814b002e007c010802a80c3022c1ea40478662359c19f84f519de13c415c8b9908be001411388e0801b005c00f8021006a000c25d800d0057147c29385e10a5e091c04580930102003e0a081631c120582006c4bb006a003c66f85cd10b2000c01a84bb001e337c0f985cd066209f46b384271c6a12044618313028600b415d80c900ca00344838af916062bc458889cf09b2155c1d188e6801b12045898afb160a2bcc4e88b0f145a011c1df8061014200ac141874102f217ec29f800c80cb3a5c45f8e99118212ac0b5806509f60f0a032c16b0c021e32007c331070a000c198827d006a01946b385eb0626109c151824918fe379c29780c908be)) (q (ReplayFast.packedGroup 6 0x22600182b9022e366c15d80c90e1a007c0de800f0a52004c2e081251972117c05485c513021a7c33f865d09022ce418d828318420222092c1c90a52168c1168133007a2f2413a84bb0ab6147c6018547024904ce1168529071e117c2f484d319ae35f42ad8c28805708b4294838f08be17a40158cd6822f007c15c81c9001e14a40018013044e001408b8d671736064c0d284bb18e6120408dc7c102de2eda08bc2b9000a089c001801f03b207240078529002617042d181170576046c0568205023b030417b85190ad9046e65c845f0152177c573831d064a2c2c54a8d590a81045e2d182b903b2000c0e48117015a16445a7822703f6003c02ac5bd17f6386418b842500aa15b208bc00f057207240ec8111000a089c00f85c100af14a465c845f071d007e00f8003057207640078529004a080c41289c30a8e012c08b80458af60112025c227008b32dc1a385d6803f000c00d8b870089006e00d801f0405011615c800303b2003c15d80d1008a012c10181170236151c274857b00ae08d208dc205022e14a440c851f04860e6435c404b857207640e4800f0222046c00180450576034415c81d90392003c294881917020b22022c2bb0572000c0078005023a151c75f8b9901921c3400984270b8a1a7c32e804500961aa43bc85870eed048e2a082f4823b089c2b6800e823734e4614800903c104465e4836104ea0782041c8c300971c3418d4035840a032c011401b8c3e168c6cd81f90095003e001800f003600d415c82bb039203642de85a30caa132c2de84270b46020a078c0d901d603c200dc2b90392003c15d8047001e0ae40ec81c9058e00d4213801b18361a9a07bc42718361cf44b184ab09ca1af200dc003001e00d4213801a801f000c717800e81072f741c2406383920ae2007c035084e000c00985a3001e0ae415d81bd0392076407b86bf0b7a02b42ac84a90976134464b8d0700c6107c5fd82cf06e6147428a89c5000a2dac0ac898f0daa1d74041874a80c7000c0098035001e0ae415d81d901ee06f4213855b1a0e0d8411c80630b7a1a8a07bc5a30006004c01a800f05720aec0e481d9037a2e6410184bb015a341c11c8063012320944e181f100fa0d1c1d440638ef616543f98063085624ac46b89251235003e01a80030b46003c35f82b90392076405684bb09a2168c0018013006a003c35f82b9039207640568591084e1b2c0488bd9027a081470e80e98186107c5fd8a7b1c310246461861d05d21ce473a8754801f000c2d1861f0572072415d80d1001e012e10280ac801f0aec06882b90392187c01a84270db2003c2ec85e11a12127c02580910915012e684849f0916025c1e58399187a149a007c427040a003c17d8097109e3ad201ac0031c5e000c01a8d6700260ae415d81bd03b203641028c730e1a171434f867f01d2171435085951772012a078c20518e5023e2c982cf03f20b1a01ac0031c5e000c07b82b9039206f415d80e7019203542d18013040a02b438685c50d3e1974047803501e1023e33f84c3184215f42c1865d07e2023a083c3cb1d6903de00182b9057603240de80130dc603c60b6839f03ed03a6354868d196a168205dc7e5074d02e632a852d069902862e8893e809724d441d83010095023e74f88268113135401a40838ba2258a03dc8a1061220f2037c9310ed2245c21687690f520c0c0c3406185e63a2c18c405b8526375a023c3490ca901162bf83f1034500b63ad890b1266231c71f879c805735f40048c2900420cec3d8400f84ea0814114400d801a044c08589dc801b279c0838a088007168c001800d08d630d400740178056058a007c02d0b46000c268800d00a6005c02285bf16ca15c45ee82b90576373c0ec81db037a2e6471a8d6700e2003c1798239070a109c02387690eae16ac0378de30e4e1a7c31586890df21bec11586fe808f0e1421381bd02d2011a007cdcd001e02040ab404785d223ea022c02d0572076c001800d002e0aec5cc8dcf088a014c41181690087150c088811b1421010650482c514d500b6006805300060aec00b802d09a22e642df80e90572076c05e80c9037a38d42d18b650ae201ec461804310820c0435b86b50cc61a0c4ac8041086632d46eb4041808232d4444402d800613442048003057603a406a80c9057207640ed8b991c6a0c4c00b800d0b460f9425d85930b4a11141b78071008a011c1c28331071a00b402d841d08fa11fc0a0809904d205a457f8b0513a228b452f80a107660842023c169161501166fd872d117e1c8c21c8044805b0aac040802d00c1010e3c98182805702040448140802f000c00680170576373c6b38457026e032415c81d91c6a1344235802b0086270c1b884f5008e001411382f505e604bc0998155071a0e2405c842706622dd41e68475127e36dc232866f0cbe0fc448b4043801a115c00180171ace0ae471a8b990c760aec6e784d100560764235804300e2020c1b8804681070bd4099860d00b622ea021cdcf017a06f4185893f05ea0bcc09981550472183402d80b90516174404788408057000c00b84d1001a0aec15c81d90c762e6471a8457026e010c01589c306e2373c0de84f5000a020c213838c810702ec235804712d60e240e2834300dd00ae02180170572076431d8003173238d426882bb001a115c2d1802b0672) (q (ReplayFast.packedGroup 6 0x406080810481ff0ddc1f440f78b2e280a078c30703c503b62028a5281d710b432540e985fa19aa06bc5e71941032e1718706817f1edc21787b8814f0f7c22180a6817b07e45c240b985c61caa055c59500f61a7c2e285771ad901ee32e807a81470ae4697409b8b52169c32c402985ce00a2048c7b508561eda047c3df088616f42434083848a035a03ac6a50be21a7c321807480f70f043294075874a157c1c8853d17e901c600187df08561fa2037c0031bed01a617386ec80c7000c0314065817e026a031ce0d0571016e0018e7c80ab03440708022808b0024022404b871a1a6425240459852148a021c00305ee3a2c07f40359d5a057a016c1bf12c5007e0018ca90571007615c81cd0325006e0e8829f0d9900661638e38801f38ec2fc4003801e38bc001401181d60e72007c00f002216d45c8800f0892004600785a30572000c2db801109a22d9402a4011801e000c2db8c190572076471a80110b4614b400c8203104a270c5b281f11d362d4c1d440198036003c0018c19003a00642db82bb0572076431d85a3011e051430981a5044e001417b85190902217400f87530059007e5db83db02dd0076008801f003900b62408149120e2bb41928a9a803b003c31d8011000638d460c85b70d96006400d8d851a322e5424081a50572222c04782270236241c4ca80aa8037000c6aa800e8033014c007c5a300060ae40e481d9005a02b400780190409003e00e8003057207640e485a3005a02b415d81bd019218ec71a8011001e14b405c8d9b0036184c11382f70472147428c856d014202f404388410ed21adc2ea86b50cc618c4341825100d22dac4b0843b11e100b600e80030576004401a8533005a13444e183970a8e31740aa8075024500b601a8011003a00b410189c30a8e000c15c81d9104a14cc02183110089010e10185330572012c164402d806a004414a82b903920aec05c8043001e00b201ac011006a01c42684035803a003c31d8e35057207640e481bd0576004405c80350122080a01ac0bd010e032430982f70472028442080f700b62d22012c2410f310076008801d003f38d409f401d8006007c00e8e3501060ae200fc01f003a38d4008800f0b460ae44908043004a00b60d2845f0902124c0c68a92803f38d403d801d800638d4008800f0a5a007400d85bd003e0aec078808f03f6045c2c882b9037a076401684690b7a14b407680e9059a0c5418b818500fa30141be83b0803b004471a800f00ca00d403180d101c20814065801c80c728040374035802238d406c80eb00c600d2032c003057a076403285910b1a08142ff80a280cb000c15e80110a5a38d408b80cb00ca0eda03dc50b002100b605e86cb14021244016807b010b363c359402d8eb60214016401f83b6075c2d1827d095e0d7c0a282bc8023168c00f82b90576359c26881db0022000c2db87a300ab2f742db86c9059d004600f82b903b2072426885a30006004425d80ac8023007c6b382b903b6003c71a82bb019206f45cc80110a52134c22f80a90902124c0928ae50646028402a4011814202f400886fd1bae10cc18086b50d0632d44ac401181ee0c04008883e81ef02f449b86b5121e242c6dc891280af376475f4055926e245a015c97b063a25d200fc02b0b9a007a015c01f000616dc6c282b9003e0aec0e481d91c6a00ac0018053090216dc60c81db011e069400282270236241c4ca86d5015500ae06c82c7040a34cc001401f801e007c15c81db00ae02f471a82bb0f3208e4131401f800600ac5cb800f000638d431d82bb0192007c01585bd11861b2c00d808f03f62d3c15c81bd03b2089c07b80ed01860152047c2cf0005007e015843f0576036400f83fd03d9007e15d80d9003d015e0078e350576399406480e501d60472015c0030b4618ec04782bb005616dc3d182b9059e0b340fd8005062e02545de402b857603240478e350c76230c365800f057206f40e481d901ee044401585c903c2108c69c402b801e000c71a86cb118618ec04782bb01920ae40de80f703b20724088855b0056015c002813281ef02f435a868312b2031c4a88cb501ed04ce29482cf059216345c0839b0f61023e00780031c6a168c15d80e501d60364102808f0b6e3994064811d8572072417781a51199045e0fc81fb05f503de44c88ec818f1adc35a86630d0613142c184ab07e6243a044c929121e10a44a24085921610dc4a0404786060be43ca4011904220f441488171071003e71a863b001e004400185bb03fa18a2021c42701522e6402e8084803f0d240f640118572072402382bb0172003c02182bb057207640e480030b4600440568d9b040a089c08e40118b82003c0238043052a007c15c80030026117c054881d0c16001416483110022150a021c2b9001e000c02180839b36089c5a781fb0b4607640e480ad0b220152021c047001e010c6b3850a8087011c00f800f0006004c2e0804280cb1ab406386730591010e2d1892108be02a409f81a50902010c4194047857207640e4800f0006045c6cd80891ace0b1c04182bb1a0e072432a84bb0a52168c0238065046a03dc66783fe81ef12ec1c083410a3615b2032c22d01ee176c1fd806481ef14a42b283890012147a041c0030112359c36582b90392076416381171b36007c0de80130576011c46180f70105) (ReplayFast.packedGroup 6 0x70c43d406b81221ea44a6887b108223bc0de818f00d5012606980e300ba114c2dd813d1b460b4c024838e81231ea443d8841027e23ba014c5970052314441e408f98b6020c16383571aad020e0fc86ac80ff20d441088f9107e126419283d08053165c1828c5110e5005e2cb8156800f001c0378d2f000f005c00384bf005201f66cd804d8006302a014c589002e1a3c0268007002e00a43b980131c620324171885700fa10d4436407d87ee346a026c179002d00e62de8e310896033c06d80230ab20dbc210402996de2e240a5808e802f00a400b8071000e00a40018b9905ce181c0098d7b1059005e01487fb002d00a601c802905ce004c003809105c61df40a0403985c600e402e8029002e013439582e3002605f434f867f0cba346c22c84690a5a02ec1a184f90cea2192026c0290026001c2cb816d02fa1a7c0ae8dd08073001c09e81bd0052005c009803900ba3a1431e8459050a191a01cc59702da05f434f867f098615f46e84029800e00a43b980170026170401c87b70b52114c2b1834f071e2d4408f811d085e1ee413885d916c500e60038029002e11b425f84530ac60d3c02e810501c600e4026807d0a5a0ec2026c08d070d00e601c813c805335fc00bc0070026005c0148b99014606f403884bf105a055436540298026005c00380b902fa1a7c1718857024a161c4024017970e005c233844f000e12fc02680a303d21ccc0a881b50052370c2ee8199034213cc0914029802e12fc003804d01461dcc00980390052032405181bd0ee6165c0ae80ed0d66258c319858509560adc40587870e9a21c2026c467033a037c0b2812c8053028c0de815f015d005e5c38029000e12fc01c80a301be11bc6ab8c5b06ae2e2c1f182c7002e07fc08d40398b7638b40f440298b82001c0098029037a028c01c8d570f721edc09b8343085e0132014c453000e004c2e08029154a00e405f402988a6001c25f81e900ba00a4094405797be08d2014c013000e032406f8773005220b201cc0a301be11bc6ab8c5b00720d241ab859107c60b1c00b81f9010606ea014c54b095630844b186870b0218d415b80f6800f001c014806e809714ec08882590fa500a600382bb01a20ae401d8205064200a400185a3097e116402280790a5e001c15d80d1057200ec102832100b200a422c81cd0006012c13a838480971164083804a808b16ec2c54029800e01bc00382bb01ca0ae40e680c90006004c01480d10076168c08b85590a49001e69785891c5e162404d80450cda026c0228447055a38c40dc819900fe015c003809880af026c02281b9033201740b18447055a028c0e381d5015901162c4809b008a116402e80571bc9058e0fd8297046904de17182e70f7901162c4809b026e14ec22c8dc11a560d1c0048b6b02c628c44c4804482c704dc29d809b08b234ac0048b6b1b820d1c12c8044826f028c0ea81c7013604dc0a8c46702cd026e2e0809b19b902f671881510371026e04d8179017a16220b0c671174a056c51840bd813602f47188671174a056c51881e703aa32fc5fd8bf7175d056e1968bfa817b2dbc047c0a313d2294c1e38443011e27140bf82c9000a04aa04dc58902c2056c0b6809b0026171434f80bd02c633d460441638d3e19fc171817482c3056c0b6809b0026165c2e2869f198e058a0adc1611afe056a0b1c15d0ca505860b180a303aa071c1638453198e0582033c0670f9d01e62f485350572073415d80d101c22e640aa82050ade1b4c16485e9178e386436e407185ce01c2003c07906a6001a014c0290b520b9c3f440298052060e2e2869f0cba186c17387de82fb0b8c66541799c6206e406d815182a206540cd809994f616f440780990a9a0c5c4b2417590a633d427c40ad888a0264251847d06e6106c05641378006004c66380ed05c604da0b6c2e30e7d056e02e8d5708a6316c1ab83490b220f8c1dc85fd03f206ec117823d1892056a0b3c2c70801058e29d846d069e0174229856307fe0414069859106ba17f40fc822f04fe0ec20b0c15d014606f40098b790686004c20180c9004a165c46189630d6616142558633056e21d20afc34316f205762e88da082b7114c06f817482b31a442384107820e147a0abc6b31a86258a02cc37100b102ce05989be82ab0aec02d879881470ae4051406985d201a2051c0a3194e36d2099c1f91b35028e15c8cc70572028a026c04d18e9028e05180ed85c6212a059c2b112c5028e15c80b305c603b405180f79d5210bc43140a381e2004c05982e301da028c05e845310da218c4c08808817b0b8c05e40ed81460b8c2e08cdd016603c402e81b903ce069c05e8a5313d203b41b7833d047e029a05ec013026502ce07880b302aa052c1718e5f0026170466e813d1cbe113c43a886701ee0d0c05e40b38166055407882e302ad04de42b872b026d055e001813d0026165442b8867124a21d20aac5c100de33ea05ec5dd00ba119c1ff80af0c7e163c2c883e10bde07e405e822f17be0b2a0a5c0ed0879052625a8c2481e305246fa406b80d603c20a4c5c1000632ea0a1c4ab0cfa1a041078c2082830704416413f8386259a09ec1fd1ab904de1a280aa826721b442b826b109504962ba8857068a212a091c05d08b20dd208ec9810635046e25e8e6e822f000c7064111897623da082c3e10361)))) (q (q (ReplayFast.packedGroup 6 0x2e640038017016612fc0f581bd015a17240d98042815b021c50080b88133258c25582e50ec101f60108017000e200c172876880e70b9438040198146005c25f801900fa01cc15c82bb007602642d182bb01aa0ae401d85bd0b360f941034099897e2ecc6cd40918ffe0b943b2407d80fa0c8415c83e5042a045a039c0190042028c2d18017097e01cc3f8809105760ae401d81cd1099024600b8021097e01cc3f8801906ee028c15d80b31c7600ec5d9864e80e700642de80210146001c04c876880230364008401d8b460da432a40198032008400b800701f500660518021000e00645cc80ac8033008405185eb0b46001c05d82bb0572073400c85bb003a034407280910f3201cc265825b04b23a8c1d4847281232464249859701221ea200ec019014602ec15c85bb03be0aec2d18369003a12d40a24019814602ec15c81df037a0aec0108017000e006406880e50f7e02fc313825504be206205fc0c912ee022401280468033005c05182b9039a00642c68007004214bc05f80c70c4e095429040c7834a063453c40bf802e008400387be817702cc05d85bb002e12fc1678bb3007602f615d80a28177005c05981bd054a001c0108065010e25dc05cc9630956257a059c2b9014502be5688ab905da295c07a80931c42206a044c59712c61acc2c184ab0cbe243c04483f0815b359c024c0a908be0122053c80309fe257a051c021002e3372048c8d301d224fa03bc4290fbd00866c385b7002e01dc01082b9039a35540488018813716dc15c82bb0b3a13b42cd8593059e0ccc1b886c881330ae40d282cf000a05ba048c5b70b9a0ae415d859d096a0b3c6ed83e913261b2203bc017004701dc16f82e50e1d00866c385b7002e12fc0108d55182e008c03f848e81070b3c34b82cc80ff0ae415d80e717660b3a011c017097e07a415286ef004601de63d86f28047008c28482911541008e17282df0de900860de8017057211ea00ac01500330b346fe82ce802f001c0018017003230640104019803201fc00b80030a5e020c0fa8bf704820c3c011881b198e12ec09a82050bfa01dc13240838006211c00b407f802e000c5a0406b80d6044c507406b93be042c4f540598a5a02341ca83ac809312042498b38802f00642e6801900a601ac00c8c19002e000c0118b95084e01fc024842700b2015c27d82e10322120401889830c0901fe02484ab0b2e1c3c3a185ad012217443a5406b8032005c0018b9508a2348a02cc2e110f1015e170886c80931d8c1708874804716dc7164019802e000c67d4017800e000c00c801708b6008200cc0171c5e1a3c2ee845b000e37041a1895f00ae258200bc0170006001c00c8c1900462034674806b053a099c7178a31017a01fc0de84ab00920d0c1a280591cfd0126360809a8047005c00180230b7a04cc71881b9089600e40d3815b1462263420f817f090d008e00c8c19002e001c0118e2f122e25340248343068a23bc02ccc790bb62f3c0048d3880930a7451881bd0b2e026401f402380323064003894d000e005c00c80031832020c7178049004621ea024c05d18320d0c1a280490a66056469c8009074e0ea42ed8cb70ad20a842428c288093001c47740238b2e24c44208429038600fa00cc0070032000c6c3802185fe21ea00ccd8700b20d0c00c844b17e5006600b801900b238bc00180070046028c041802110d6251449184fb07b216b405084ab016500860118103000e012405084fb0686000c10680070b2e0afc35a85f1192a029c36282eb0d86008443087890c6e0a3424d86af079e0f4c23c8602814f165c35b8663095613ec4b18007056a307c49840a3800e000c71780230142165c359867d12be350465a409187b20acc0b540599b0e005c0018007012233a402c8e2f00fe0454342866302f2026e03582ff004232444304091800e253400180170046001c71780910b2e026c0998e31007203240b081bd018e15f42bf8cf30989026e003895f022a0424342857f0cc60fbc04cc4291261024648781090ba223f201fc03f0afa15fc63084c4811f12ac2cb84c118a21a142bf8ce48047001c4b04019802e361c01180070031020e00389168047001c6c38e2f0006008c02c807f09f6045433f869305fe0c8c43583d1109101fe17f887280d70bfc42a405985fe21da011cd871c5e008c003804900af02840844049800e257a011c0071b0e2582010c86b197a215200cc8ef068a245a00bc0170032113c02e8615021a129c0d0829b0c5e34aa00cc0170032017401080e300d60542010c44f08ce38e420383e106ae020c07e4019802e0064071805d02a207e411a80170032038c0a881f90042034c011844f01ae2f7c1538e9304ed00662278467080e2ffc71c805d0c7e0d5c00c81f900ae255200bc0170f02034c2298059053a28c402485fc80b3005c02c8780804704cc529836f004501ae0e387f880b3114c02e852f0c1201ac1a48059071501ae06985ef0bfa2fa200bc01708a601741a7838e802f354c00b8003097e1e0406980e308a601ac0f781b30052159a035c4531b5617bc024c34917e5005e25f8781009205a400b4029884634aa00bc007011e000c3b9878101920124732806b0b2e1adc33d86b50be200a41a1801700fe04cc529836f014d01fe249809100fd005e2cb86b50d06308400b88728123) (ReplayFast.packedGroup 6 0xec00286450022263c3c286f2801f32340074005804600145b38208800b009415c8025004600bc00281b70062092c014826116bd00c60028df3036e0bca014c7ab05a21eb2012c02316ce32a2011c1b70066394c65482871cda00140db866900460bcc6f98033173e2b3c6548e5301162af4012824d139a00dc0408ced1765009602f87ae800b00943348005173e0ae2002c025005200c41118033000a26da019c2b90cd100c60db866900460bcc56780f11bf500a60db80250cd2008c1798221159e0b9c6fd4025805e0094014402f995609e42d98b9301622e0c15285d90c4100a6014802f043e086c573402f800a2a7c1118aa4805326a411189b6804b088410e822515ce2e7c552402397420ae2010c2db01e5007609c81308033001c178400d8312040c00c8645005e003200cc10b016a027a00bc345007d004e00380f0802305ec708400f80c209ec179400b9d62024c05b82a8800f004c007800b000e12b41dd82b8800f003c00585a3002636640038d9b06420132003c00f0016168c0098d990b7a000c0038017004a008c008803b003207342cd883709ce112464b40198016000c0098023004a00ec5d98d208027003c031800a801f008c0058013001e348415c80050b7612b42d181ff1ad6376c3bf805101fe0e22009c00b000600840098d4d001d004e0058013001e16ec001807f000e026c00b40138016003c2d180230026232406181488027003c0058d2103fe0072007c00b0006003c5cc82b905760354041801903a2004a00ac39313c5004e29583931989003e0058023001e00543868013019201c40018182802b002c007802301ca01ba007c0330016003c01281e5037a008c00a8bf90006021c018801b01b2034403980a1005100c6007852b0016003c5fc801500660094011803103a207945d38039000601941528087037a03241a5805500e6024401a8433005225dc28188028053010c02280ad05ca166401440358006028401a8937008900e600180c901ca0bbc03981a5074100d605089370fb900ce007800b06a214dc018c003039e1332014c6e1051e094a00ac00f0016008c00185b70202361c00a40258572002a011c2bb0015003e005800f0006008600387f705ce0082007c00f001500660018007001e005e03487f505ca1d6a007c0030b6e020c15c400b801e002c011800f801e33ac00b80071b0e332200bc00f19d60062007c007004a00cc014800f002e1c2a007c00f00521a3c0194029804a1624019800f006a00c422c805d094e18fc22c84af0a5600a40a98d2a806b001c6da8024806300cc00780250026001c3a786230ed637041a1834f10a210ac0554025804a003c018845b19b900c66de86e4804b00940078dbd0d1e33ea012c025001e36f443d4025801e00946de8033006214e4498874f00ba116448b83d910821ea447780cd071e0d0c6338189025500ce0078dbd19f500c6012806d001d0096003800f00a6256200bc44b19ce329a007c00f19ba001c01280350062005c14c8868806300d401280310b3e005c06581330372112c01c81e716b628c40ee80f906de072c6f684c917e5005e0128031006a032c0198e2f002605b440380170b8a1a7c2ca89e3068601ec4844035806200d414c8031004a004c007804710c633ec217803302fa346c34f83d90cba0fbc1a189e2806b00c411b8031004a004c023886310f210bc01a817c808f0b8c01240358d3e19744f1834306a20d54648807511a900c601280071b690096007894d004a003c11b8020804b003c4988025006200cc00789e30686203448b842906fd00c60078cfa804b003c010c00712b1005e2d485a7123d003e6c38007001e005c384400f801e00642db8d190bb617641fc859d095e329c62c85931bb6031401a4019800e362a007c00f00ae1d5200bc5b70b3a329c4f18be70465003e2e68b951aaa1e6c24080ef084e1dcc0d28017001e01aa00bc4810e0a2edc4b88c62801f2edc1708030800f028c25f801900fa001c15c8379022d001e051801900fa001c15c84590c7e34841008005094e0dd2003c0a300fa00640108017000e02cc00782bb01ca0c840de8b99097e012c0128a01008e01e425f87f10091003e05980a300fa2e6400c80210b46005c00384bf03d602f407080e500aa06d425f8c9b1c7607ac0de80590a5224842b38c53001d016604384bf0fe201941528977009211a4296805918561e643588963015e12ac465404996f2258c25588e880871bc4021876e808b0b9439b40438fce03ac3ee40198146168c02182bb0572077c0e680190ab201f41908c27022d006605180430032022402280670641011604480a300860ae40e681df057600842d18017000e3484002809908be02a44018049044a088c4d4825d1316029c0d584ed0089029e0d28613133a263c4cc81470dc1012601080070146010c15d82b9039a022402480999ace0072044c021002e001c05380a300860ae415d80c90042001c04c8b9901ca00940de80888133008400380990091022650080470111026600b80a3057200840038d670142026405c82e506061b8205cc3030edd026640181bd013102b617287288087010c0598017097e001c01080a3014e16ec1678bb300760aea039c0730f5d010e25f8017016607ac051807d0032010c2e481b3075d010e01080a300fa)) (q (ReplayFast.packedGroup 5 0x10a43798b870fb500b650a800f005900be0298012805b000c3f4800308ee1fba005c00b0025009601287cd116214244544025804a140c27f88aa804b200427d87ca8003000c0004021804e009200cc0031001004e00c801300060082015c00f1be50096012870e8043003c40140178042000c00b885e8043003c3f14017800e0b4444a400f85aa003c1738016801f0014007800708ba1a7445b400f8042001c00788870e421174016802b115d00b61a88d5b0b1a2e42015c02d000e00ac00787211a9a22cc2818b87112616640188d890d261a546618142805b001c015800f0e4235344598b87112600c401088870a7a270c62c88af0956140c2cc802b000e05dc0168085102a06f40b98055057900860028007005600845c38d4d005e00cc01a80c9171900d60038893116622bc1a2808e806700ac003803186062e3c3c8402f8a12140c454402180560404002845d05722d7c5c881e50bb2163415d8b99099a03441a5802080570b7c0038844805300ac01488668057001c00187eb05aa227a014c0071ae1009e16b800e804b0b44002402388ba1f4416b86f28037001c11d4019800e32ea00bc00711710016002800f800e0b841728845001b000c3e8400b8882352a002c0070e41000600b800f000a006c6f98ab1001a26ac0118001021e2b3c00580188047005c00d8df3001e00344d580051506046400c80dd02e21b9a006c017003637cc00780050d322a0c0b8800d0dce037400cc00f000a005c00d8df31562008c4d58699003205c4514876d0a1a296c62781af04ae2af2011c00f000a005c00d8df31562008c56780011085008e00b801b1be6032400780050516008c0c48bd102e228a452d835b0eda2ea41938b7b0c8217dc30b809d029d008e027802302563772011c01b002e37cc00782af000a2ac45418023139a02742fb863902e20baa011cbb51a7e2a8c12481ad004d0006052826d17a228a40008a5a8033003c011400b81ba006434e82a5001633e412f82b88037003c002801b0d320094558821916150096002831f14da086454a401b800a006c10c8217136d006e4d28225156d005e00782f305720aec17a803b0182005c12a8e6b00360a9200bc00f000a005c5678aab05821f44007800505761e14011c6991085005e00782f5025e0aec0648005002e084c18e802b10860c9419189791c2605c40a6876c802f003c002831d1561003e0028dcd062608ec15c800f002e09bc11182191555005e11d83130576008c0688b99170e0ae401d81bd099e1f7c00b802500c1005e14082890b3239341028c2b0fee005c3ea40258ac2016a011cdcd062608ec15c800f0576) (q (ReplayFast.packedGroup 4 0xe3c75f8009065e025c046809507aa173c1538e331bd200f4094400580ba125475f808d012a173a000c0010041000e00d8001800e004c2e680010026003c00180228003000418982bb057237340078003000a1bcc0088c37131d0016000800d00020c4c15d80d10572060474588e3002900060098003001e009c37980011a9a007a000c0130006003c01386f3000a005c00c80010312000c00780270de600bc012400180020aea00cc45d1451000600c8017000a2824001800f004e1bcc5c38121000201dc3f440198006003c01787ee802f005c001800f004e1bcc0178189003a0064012c427024e037401287ee8033006400940258006063c3b8401d801e1f4200bc003001e1f4400980170033000c00780270de611740b84017802e000c00780270de62e1c002802f00320104001802f001e009c3798b870032069c2418a1508161fa200cc7c70f9210a43e240178006003c0138b990de5005600a805a801b004c18982bb18222e3c068813a800b001c001802b00260c2c00182f3036e003422e84490052001401784810059003600982b9057600ec18582f303660bd4060800d07260a7c6b28b5e801b0c2c1798003036e005c00e800f0019005e009830b1a962d9c17980030d3a06dc017802502e2003c00c87f709f6000c00b89470862) (ReplayFast.packedGroup 1 0x30002001c00480010006004c6a7845500160012004c013195e1734009845d1a9a361402e8d2b0b1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19932 : (runProg 6 (evenMask 217) (s19932,get4 s19932 0) p19932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h75 h89 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19932 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5191 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R Z7173 u75 75),Z961,Z961⟩,Z2185,Z3382⟩,⟨⟨(R Z296 u69 69),(R (R Z5430 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1169 71),(R Z7456 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2448 u109 109) u127 127),Z3778⟩,⟨⟨Z519,Z5768,Z519,Z519⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z7787 u104 104),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2671,Z4782⟩,⟨⟨(R u71 Z745 71),(R Z6695 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1853 100),(R u57 Z2944 57),Z4934⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5266,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z987 28),(R (R Z7246 u75 75) u116 116),(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2239 u75 75),Z3495⟩,⟨⟨(R u7 Z338 7),Z5488,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1227,(R Z7520 u116 116),Z1227,Z1227⟩,(R Z2502 u104 104),Z3860⟩,⟨⟨Z585,Z5799,Z585,Z585⟩,⟨(R u32 Z1614 32),Z7831,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R u117 Z2767 117) u125 125),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z802,(R Z6791 u116 116),Z802,Z802⟩,Z1931,(R u126 (R u121 Z2997 121) 126),Z5049⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5312 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z7286 u75 75) u104 104),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2271,Z3615⟩,⟨⟨(R u65 Z418 65),(R (R Z5558 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),Z7669,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2581 u54 54),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5841,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z1706,(R Z2848 u53 53),Z4874⟩,⟨⟨Z879,(R (R Z6915 u75 75) u116 116),Z879,Z879⟩,(R u71 Z2016 71),Z3071,Z5086⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5388,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R Z7381 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2310,Z3712⟩,⟨⟨Z480,Z5740,Z480,Z480⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z7725 u104 104) u116 116),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2635,Z4749⟩,⟨⟨(R Z702 u94 94),(R (R Z5872 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1763,(R (R Z2900 u54 54) u64 64),Z4896⟩,⟨⟨Z908,(R (R Z7051 u75 75) u116 116),Z908,Z908⟩,(R u121 Z2117 121),(R u126 Z3207 126),Z5158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5202,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z968,(R Z7193 u75 75),Z968,Z968⟩,Z2189,Z3390⟩,⟨⟨(R u71 Z320 71),Z5464,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z7470,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2452 u127 127),Z3787⟩,⟨⟨Z550,(R (R Z5773 u63 63) u127 127),Z550,Z550⟩,⟨(R u62 Z1520 62),Z7791,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2679,Z4793⟩,⟨⟨Z758,(R Z6726 u104 104),Z758,Z758⟩,(R (R (R u100 Z1867 100) u104 104) u116 116),(R u121 Z2951 121),Z4950⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5275,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,(R Z7261 u75 75),Z999,Z999⟩,Z2243,Z3525⟩,⟨⟨(R u7 Z343 7),Z5494,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1233 u96 96),Z7579,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2507,Z3866⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5809,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1659,Z7837,Z1659,Z1659⟩,(R u126 (R u117 Z2800 117) 126),Z4857⟩,⟨⟨(R Z809 u96 96),Z6835,(R Z809 u96 96),(R Z809 u96 96)⟩,(R Z1972 u104 104),(R u57 Z3021 57),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5371,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R (R Z7290 u75 75) u116 116),Z1076,Z1076⟩,(R u100 Z2276 100),Z3645⟩,⟨⟨Z440,(R (R Z5576 u63 63) u127 127),Z440,Z440⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R Z7683 u116 116),(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,Z2596,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z657,Z5850,Z657,Z657⟩,(R u100 Z1740 100),(R u117 Z2855 117),(R Z4881 u109 109)⟩,⟨⟨Z892,Z7001,Z892,Z892⟩,(R u71 Z2022 71),(R Z3118 u116 116),Z5095⟩⟩,⟨⟨⟨Z247,Z5397,Z247,Z247⟩,⟨Z1129,(R Z7393 u116 116),Z1129,Z1129⟩,(R u126 Z2388 126),Z3719⟩,⟨⟨Z485,Z5745,Z485,Z485⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7729,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2656,Z4758⟩,⟨⟨(R u7 Z707 7),Z6067,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1790 u36 36),(R (R Z2925 u104 104) u116 116),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z912,Z7078,Z912,Z912⟩,(R Z2131 u109 109),(R u126 Z3304 126),(R (R Z5164 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5208,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R (R Z7200 u75 75) u116 116),Z973,Z973⟩,Z2210,Z3428⟩,⟨⟨(R u71 Z329 71),Z5471,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1195,(R Z7482 u104 104),Z1195,Z1195⟩,Z2461,Z3825⟩,⟨⟨(R u28 Z556 28),(R (R Z5782 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1591,Z7795,Z1591,Z1591⟩,(R u117 Z2748 117),Z4802⟩,⟨⟨(R u32 Z777 32),(R Z6755 u75 75),(R u32 Z777 32),(R u32 Z777 32)⟩,Z1871,(R u121 Z2961 121),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5286 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z7267 u75 75) u104 104),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z2249,Z3534⟩,⟨⟨(R u71 Z363 71),Z5500,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1290 28),Z7601,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u121 Z2541 121),Z3875⟩,⟨⟨Z609,(R (R Z5816 u63 63) u127 127),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z7845 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2809 126),Z4862⟩,⟨⟨(R u65 Z840 65),(R Z6858 u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1976 u104 104),(R u57 Z3034 57),(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨Z162,Z5376,Z162,Z162⟩,⟨(R Z1101 u54 54),(R Z7305 u116 116),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u100 Z2282 100),Z3663⟩,⟨⟨Z469,(R (R Z5585 u63 63) u127 127),Z469,Z469⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7703 u116 116),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R Z2610 u116 116),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z679,Z5855,Z679,Z679⟩,(R u100 Z1750 100),(R u117 Z2864 117),Z4886⟩,⟨⟨Z899,(R Z7007 u116 116),Z899,Z899⟩,Z2044,(R u62 (R u57 Z3130 57) 62),(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z5409,Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z7421 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2394 126),Z3739⟩,⟨⟨Z490,Z5754,Z490,Z490⟩,⟨Z1487,Z7773,Z1487,Z1487⟩,(R Z2660 u116 116),Z4766⟩,⟨⟨(R u7 Z716 7),Z6339,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1794 100),(R (R Z2929 u104 104) u116 116),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨Z916,(R Z7123 u104 104),Z916,Z916⟩,(R Z2159 u46 46),Z3335,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5225,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z979 28),(R (R Z7233 u75 75) u104 104),(R u28 Z979 28),(R u28 Z979 28)⟩,Z2223,Z3454⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5479,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1212,(R Z7486 u116 116),Z1212,Z1212⟩,(R (R Z2478 u46 46) u64 64),Z3830⟩,⟨⟨(R u28 Z563 28),(R Z5794 u109 109),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z7825 u104 104) u116 116),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u117 Z2758 117),Z4807⟩,⟨⟨Z791,Z6775,Z791,Z791⟩,(R u117 Z1909 117),(R u62 (R u57 Z2971 57) 62),Z5036⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5301,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z7278 u75 75) u104 104),Z1023,Z1023⟩,Z2258,Z3585⟩,⟨⟨(R Z386 u104 104),(R (R Z5508 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z7641 u116 116),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,(R u121 Z2548 121),Z3879⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1700 65),(R Z7849 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2816 126),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6897,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1987 7),(R u121 Z3058 121),Z5081⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5382 u109 109),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1108,Z7362,Z1108,Z1108⟩,(R u100 Z2286 100),Z3696⟩,⟨⟨Z476,(R Z5730 u109 109),Z476,Z476⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7717,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2619,Z4742⟩,⟨⟨Z689,(R (R Z5862 u63 63) u127 127),Z689,Z689⟩,(R u100 Z1754 100),Z2885,Z4891⟩,⟨⟨Z904,(R Z7032 u116 116),Z904,Z904⟩,(R u57 Z2086 57),(R u126 Z3201 126),Z5150⟩⟩,⟨⟨⟨Z292,(R (R Z5416 u63 63) u127 127),Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z7442 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2408,Z3760⟩,⟨⟨Z514,Z5759,Z514,Z514⟩,⟨(R u62 (R u32 Z1504 32) 62),Z7779,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R Z2664 u116 116),Z4773⟩,⟨⟨(R u7 Z723 7),Z6585,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1805,(R u57 Z2939 57),Z4927⟩,⟨⟨Z945,(R Z7156 u116 116),Z945,Z945⟩,Z2171,Z3357,Z5184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5192 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,(R Z7179 u75 75),Z964,Z964⟩,Z2186,Z3385⟩,⟨⟨(R Z298 u69 69),Z5459,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1171 71),Z7457,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2449 u109 109),Z3780⟩,⟨⟨Z546,Z5769,Z546,Z546⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z7788 u104 104),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2673,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z6703 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1859 100),(R u57 Z2945 57),Z4935⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5268,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z988 28),(R Z7247 u75 75),(R u28 Z988 28),(R u28 Z988 28)⟩,(R Z2240 u75 75),Z3501⟩,⟨⟨(R u7 Z339 7),Z5489,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u96 96),Z7535,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2504 u104 104),Z3861⟩,⟨⟨Z587,Z5800,Z587,Z587⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z7832 u116 116),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R (R u117 Z2769 117) u125 125),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R Z805 u96 96),Z6811,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1937,(R u126 (R u121 Z2998 121) 126),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5325,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1064 117),(R Z7287 u75 75),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2272,Z3620⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1347 28),(R Z7671 u116 116),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2582 u54 54),Z4305⟩,⟨⟨Z652,(R (R Z5842 u63 63) u127 127),Z652,Z652⟩,Z1712,(R (R Z2849 u53 53) u63 63),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨Z882,Z6928,Z882,Z882⟩,(R u71 Z2018 71),(R u28 Z3091 28),(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5389 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R Z7388 u104 104),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2316 u46 46),Z3713⟩,⟨⟨Z481,Z5741,Z481,Z481⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z7726 u104 104),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2651,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R Z703 u94 94),Z6041,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1765,(R (R Z2904 u54 54) u64 64),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z909,Z7064,Z909,Z909⟩,(R u121 Z2119 121),(R u126 (R (R Z3210 u94 94) u125 125) 126),Z5160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5203,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R Z7195 u75 75),Z969,Z969⟩,Z2196,Z3422⟩,⟨⟨(R u71 Z321 71),Z5466,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z7472 u116 116),Z1182,Z1182⟩,(R (R Z2453 u109 109) u127 127),Z3799⟩,⟨⟨(R u28 Z552 28),Z5777,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1553,(R Z7792 u116 116),Z1553,Z1553⟩,Z2681,Z4796⟩,⟨⟨(R u32 Z770 32),Z6727,(R u32 Z770 32),(R u32 Z770 32)⟩,(R (R u100 Z1868 100) u116 116),(R u121 Z2952 121),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5276 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1002,(R Z7262 u75 75),Z1002,Z1002⟩,Z2245,Z3528⟩,⟨⟨(R u7 Z344 7),Z5496,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1234 u96 96),Z7584,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u57 Z2509 57),Z3868⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R Z5810 u63 63) u127 127),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u1 Z1663 1),(R Z7838 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R Z810 u96 96),Z6852,(R Z810 u96 96),(R Z810 u96 96)⟩,(R Z1973 u104 104),(R u57 Z3022 57),Z5057⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5372 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z7292 u75 75) u116 116),Z1077,Z1077⟩,(R u100 Z2277 100),Z3647⟩,⟨⟨Z453,Z5579,Z453,Z453⟩,⟨(R (R Z1389 u89 89) u92 92),Z7684,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2605,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z663,(R (R Z5851 u63 63) u127 127),Z663,Z663⟩,(R u100 Z1741 100),Z2857,(R (R (R Z4882 u63 63) u109 109) u127 127)⟩,⟨⟨Z894,Z7003,Z894,Z894⟩,(R u71 Z2023 71),(R (R Z3119 u92 92) u116 116),Z5096⟩⟩,⟨⟨⟨Z267,Z5401,Z267,Z267⟩,⟨(R u7 Z1132 7),Z7414,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2390 126),Z3733⟩,⟨⟨Z486,(R (R Z5746 u63 63) u127 127),Z486,Z486⟩,⟨(R u28 Z1418 28),(R Z7730 u116 116),(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2657,Z4761⟩,⟨⟨(R u7 Z710 7),(R Z6175 u75 75),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1791,(R Z2926 u116 116),Z4904⟩,⟨⟨Z913,Z7079,Z913,Z913⟩,Z2138,(R (R Z3315 u96 96) u127 127),(R (R (R Z5171 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z975 28),(R Z7223 u75 75),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2212,Z3430⟩,⟨⟨(R u71 Z330 71),(R (R Z5472 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u32 Z1197 32),Z7483,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2463,Z3827⟩,⟨⟨(R u28 Z558 28),Z5786,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7796 u116 116),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u117 Z2749 117),Z4803⟩,⟨⟨Z780,(R Z6760 u75 75),Z780,Z780⟩,(R Z1897 u53 53),(R (R u121 (R Z2964 u89 89) 121) u125 125),Z4976⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z7273 u75 75) u104 104),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2252,Z3566⟩,⟨⟨(R u71 Z365 71),(R (R Z5502 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1291 28),Z7602,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u121 Z2542 121),Z3876⟩,⟨⟨Z628,(R Z5826 u109 109),Z628,Z628⟩,⟨(R u65 Z1694 65),(R (R Z7846 u104 104) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2812 126),Z4863⟩,⟨⟨(R u65 Z843 65),Z6868,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1981 7),(R u121 Z3046 121),Z5073⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5377,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1102 u54 54),(R Z7341 u116 116),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u100 Z2283 100),Z3672⟩,⟨⟨Z470,(R (R Z5586 u63 63) u127 127),Z470,Z470⟩,⟨(R u28 Z1398 28),(R Z7713 u104 104),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2611,Z4733⟩,⟨⟨Z680,(R (R Z5856 u63 63) u127 127),Z680,Z680⟩,(R u100 Z1751 100),(R Z2876 u127 127),Z4887⟩,⟨⟨Z901,(R Z7020 u116 116),Z901,Z901⟩,Z2050,(R u62 (R u57 Z3131 57) 62),(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,Z5410,Z287,Z287⟩,⟨(R u7 Z1143 7),Z7435,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2396 u109 109),Z3756⟩,⟨⟨Z491,Z5755,Z491,Z491⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z7774 u116 116),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R Z2661 u116 116),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z6343 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1796 100),(R (R Z2930 u104 104) u116 116),Z4921⟩,⟨⟨Z938,(R Z7126 u116 116),Z938,Z938⟩,(R Z2161 u46 46),Z3337,Z5180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5229,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z981 28),(R (R Z7236 u75 75) u116 116),(R u28 Z981 28),(R u28 Z981 28)⟩,Z2236,Z3456⟩,⟨⟨Z334,(R (R Z5480 u63 63) u127 127),Z334,Z334⟩,⟨Z1215,Z7487,Z1215,Z1215⟩,(R (R Z2480 u46 46) u64 64),Z3833⟩,⟨⟨(R u28 Z565 28),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1605 u127 127),(R Z7828 u116 116),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u117 Z2761 117),Z4808⟩,⟨⟨Z795,Z6784,Z795,Z795⟩,(R (R Z1919 u69 69) u109 109),(R u62 (R u57 Z2972 57) 62),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5302 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),(R Z7279 u75 75),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2261,Z3589⟩,⟨⟨Z387,Z5540,Z387,Z387⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z7655 u104 104),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,(R u121 (R u117 Z2550 117) 121),Z3881⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5835 u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u65 Z1701 65),(R Z7851 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2818 126),Z4869⟩,⟨⟨(R Z859 u89 89),(R Z6909 u75 75),(R Z859 u89 89),(R Z859 u89 89)⟩,(R u7 Z1990 7),(R u121 Z3059 121),Z5082⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5383,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1109,Z7366,Z1109,Z1109⟩,Z2287,Z3707⟩,⟨⟨Z477,(R (R (R Z5731 u63 63) u109 109) u127 127),Z477,Z477⟩,⟨(R u28 Z1403 28),(R Z7718 u104 104),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2620,Z4745⟩,⟨⟨Z691,Z5866,Z691,Z691⟩,Z1755,Z2888,Z4892⟩,⟨⟨Z905,(R Z7038 u75 75),Z905,Z905⟩,(R u57 Z2089 57),(R u126 Z3202 126),Z5152⟩⟩,⟨⟨⟨Z293,(R (R Z5417 u63 63) u127 127),Z293,Z293⟩,⟨(R u71 Z1163 71),Z7443,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2423,Z3762⟩,⟨⟨Z515,(R (R Z5760 u63 63) u127 127),Z515,Z515⟩,⟨(R u62 Z1509 62),(R Z7780 u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2667,Z4774⟩,⟨⟨(R u71 Z733 71),Z6587,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1817,(R u57 Z2940 57),Z4928⟩,⟨⟨Z948,(R (R Z7165 u104 104) u116 116),Z948,Z948⟩,Z2175,Z3372,Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5197,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z966,(R (R Z7186 u75 75) u116 116),Z966,Z966⟩,Z2187,Z3386⟩,⟨⟨(R u7 Z317 7),Z5462,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z7458,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2450 u109 109) u127 127),Z3782⟩,⟨⟨Z547,Z5771,Z547,Z547⟩,⟨(R u62 Z1518 62),(R (R Z7789 u104 104) u116 116),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2675,Z4789⟩,⟨⟨(R u71 Z751 71),Z6723,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R u100 Z1865 100) u104 104) u116 116),(R u57 Z2946 57),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z990 28),(R Z7258 u75 75),(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2241 u75 75),Z3503⟩,⟨⟨(R u7 Z340 7),Z5491,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1230 u96 96),(R Z7562 u116 116),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2505 u104 104),Z3862⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5801 u63 63) u127 127),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7833 u104 104),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R u117 Z2770 117) u125 125),(R Z4851 u109 109)⟩,⟨⟨(R Z807 u96 96),Z6814,(R Z807 u96 96),(R Z807 u96 96)⟩,(R (R Z1945 u46 46) u54 54),Z3018,Z5054⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5326 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z7288 u75 75) u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u100 Z2273 100),Z3642⟩,⟨⟨(R u65 Z431 65),(R (R Z5571 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1349 28),Z7674,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2585 u54 54),Z4307⟩,⟨⟨Z653,Z5845,Z653,Z653⟩,Z1729,(R u117 Z2852 117),(R Z4876 u109 109)⟩,⟨⟨Z885,Z6942,Z885,Z885⟩,(R u71 Z2019 71),(R Z3092 u64 64),Z5092⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5392 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z7390 u104 104) u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2318 u46 46),Z3716⟩,⟨⟨Z482,(R (R Z5742 u63 63) u127 127),Z482,Z482⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7727,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2652,Z4752⟩,⟨⟨(R Z704 u94 94),Z6043,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1787 u36 36),Z2908,Z4901⟩,⟨⟨Z910,(R Z7066 u116 116),Z910,Z910⟩,(R u121 Z2123 121),(R u126 Z3301 126),Z5162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5206,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z7198 u75 75),Z970,Z970⟩,Z2198,Z3425⟩,⟨⟨(R u71 Z322 71),Z5467,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u32 Z1191 32),Z7475,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2454,Z3823⟩,⟨⟨Z553,(R (R Z5778 u63 63) u127 127),Z553,Z553⟩,⟨(R u32 Z1554 32),Z7793,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2684,Z4797⟩,⟨⟨Z771,Z6744,Z771,Z771⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),(R u121 Z2955 121),Z4952⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5283,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R (R Z7263 u75 75) u116 116),Z1008,Z1008⟩,Z2246,Z3530⟩,⟨⟨(R u71 Z361 71),Z5497,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z7598,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2535 121),Z3873⟩,⟨⟨(R Z598 u92 92),Z5814,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1672 1),Z7839,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u117 Z2806 117) 126),Z4859⟩,⟨⟨(R u1 Z814 1),(R Z6854 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1974 u104 104),(R u57 Z3032 57),Z5058⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z7298,Z1079,Z1079⟩,(R u100 Z2279 100),Z3649⟩,⟨⟨Z459,(R (R Z5580 u63 63) u127 127),Z459,Z459⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R Z7700 u104 104),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,(R Z2607 u116 116),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R Z675 u46 46),(R (R Z5852 u63 63) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,Z1743,Z2858,Z4883⟩,⟨⟨Z895,Z7005,Z895,Z895⟩,(R Z2024 u104 104),(R (R Z3121 u92 92) u116 116),Z5097⟩⟩,⟨⟨⟨Z268,(R (R Z5402 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1135 7),Z7419,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2391 126),Z3735⟩,⟨⟨Z488,Z5750,Z488,Z488⟩,⟨Z1461,Z7731,Z1461,Z1461⟩,Z2658,Z4762⟩,⟨⟨(R u7 Z713 7),Z6313,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1792 100),(R (R Z2927 u104 104) u116 116),Z4906⟩,⟨⟨Z914,(R Z7080 u116 116),Z914,Z914⟩,Z2145,Z3326,Z5176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5221 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,(R Z7224 u75 75),Z977,Z977⟩,Z2217,Z3451⟩,⟨⟨(R u71 Z331 71),Z5476,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u32 Z1200 32),(R Z7484 u116 116),(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2472,Z3828⟩,⟨⟨Z559,(R (R Z5787 u63 63) u127 127),Z559,Z559⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7815 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u117 Z2752 117),Z4804⟩,⟨⟨Z785,(R Z6761 u75 75),Z785,Z785⟩,(R u117 Z1900 117),(R u62 (R u57 Z2966 57) 62),Z4977⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5296,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z7274 u75 75),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2254,Z3570⟩,⟨⟨(R u71 Z366 71),Z5506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1302 28),(R Z7603 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u121 (R u117 Z2544 117) 121),Z3877⟩,⟨⟨Z631,(R (R (R Z5827 u63 63) u109 109) u127 127),Z631,Z631⟩,⟨(R u65 Z1695 65),(R Z7847 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2813 126),Z4865⟩,⟨⟨(R u65 Z847 65),(R Z6869 u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1984 7),(R u121 Z3047 121),Z5078⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5380,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1103,(R Z7348 u104 104),Z1103,Z1103⟩,Z2284,Z3689⟩,⟨⟨Z472,(R (R Z5716 u63 63) u127 127),Z472,Z472⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7714,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2612 u116 116),Z4734⟩,⟨⟨Z683,Z5860,Z683,Z683⟩,(R u100 Z1752 100),Z2878,(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z902,(R (R Z7029 u104 104) u116 116),Z902,Z902⟩,(R Z2053 u36 36),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R (R Z5411 u63 63) u127 127),Z288,Z288⟩,⟨(R u7 Z1145 7),(R Z7439 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2401,Z3757⟩,⟨⟨Z492,Z5756,Z492,Z492⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z7777 u104 104),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R Z2662 u116 116),Z4768⟩,⟨⟨(R u7 Z720 7),Z6519,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1797 100),(R u57 Z2933 57),Z4923⟩,⟨⟨Z940,Z7142,Z940,Z940⟩,(R Z2162 u46 46),Z3351,Z5181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5232,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z984 28),(R Z7239 u75 75),(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2237 u75 75),Z3458⟩,⟨⟨(R u7 Z335 7),(R Z5485 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1221,(R Z7488 u116 116),Z1221,Z1221⟩,Z2493,Z3854⟩,⟨⟨(R u28 Z566 28),Z5796,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7829,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u117 Z2764 117),Z4810⟩,⟨⟨Z797,Z6789,Z797,Z797⟩,Z1925,(R u126 (R u121 Z2992 121) 126),Z5045⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5305,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R (R Z7281 u75 75) u116 116),Z1054,Z1054⟩,Z2269,Z3595⟩,⟨⟨(R u1 Z389 1),(R (R Z5541 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z7656,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u121 (R u117 Z2551 117) 121),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u65 Z1703 65),(R Z7852 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,Z4870⟩,⟨⟨Z864,(R Z6911 u75 75),Z864,Z864⟩,(R u7 Z1995 7),(R u121 Z3060 121),Z5083⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5384,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1114,Z7367,Z1114,Z1114⟩,(R u100 Z2288 100),Z3708⟩,⟨⟨Z478,(R (R Z5737 u63 63) u127 127),Z478,Z478⟩,⟨(R u28 Z1404 28),(R Z7723 u104 104),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2623,Z4746⟩,⟨⟨Z696,(R (R Z5867 u63 63) u127 127),Z696,Z696⟩,Z1756,Z2897,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z906,(R Z7044 u75 75),Z906,Z906⟩,(R u57 Z2095 57),(R u126 Z3204 126),Z5155⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5428,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1165 71),Z7453,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2432,Z3763⟩,⟨⟨Z517,(R Z5766 u109 109),Z517,Z517⟩,⟨(R u62 Z1510 62),Z7783,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2668,Z4775⟩,⟨⟨(R u71 Z739 71),Z6639,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1846 100),(R u57 Z2942 57),Z4931⟩,⟨⟨Z952,(R Z7166 u104 104),Z952,Z952⟩,Z2177,Z3373,(R (R Z5186 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5201,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,(R Z7189 u75 75),Z967,Z967⟩,Z2188,Z3388⟩,⟨⟨(R u71 Z319 71),(R (R Z5463 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z7459 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2451 u109 109) u127 127),Z3783⟩,⟨⟨(R u28 Z549 28),Z5772,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1519 62),(R Z7790 u104 104),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2677,Z4792⟩,⟨⟨(R Z754 u75 75),Z6725,(R Z754 u75 75),(R Z754 u75 75)⟩,(R (R u100 Z1866 100) u104 104),(R u57 Z2948 57),Z4947⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5272,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,(R (R Z7260 u75 75) u104 104),Z997,Z997⟩,Z2242,Z3505⟩,⟨⟨(R u7 Z342 7),(R (R Z5493 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u96 96),Z7569,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2506 u104 104),Z3863⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5806 u63 63) u127 127),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z7835 u104 104) u116 116),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R (R u117 Z2771 117) u125 125),Z4856⟩,⟨⟨(R Z808 u96 96),Z6817,(R Z808 u96 96),(R Z808 u96 96)⟩,(R Z1971 u104 104),(R u57 Z3020 57),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5339 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u69 69),(R Z7289 u75 75),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2275,Z3644⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z5575,(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨Z1385,(R (R Z7680 u104 104) u116 116),Z1385,Z1385⟩,(R Z2586 u54 54),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z654,(R (R Z5846 u63 63) u127 127),Z654,Z654⟩,(R u100 Z1739 100),(R u117 Z2854 117),(R Z4877 u109 109)⟩,⟨⟨Z891,(R Z6944 u116 116),Z891,Z891⟩,(R u71 Z2021 71),Z3103,Z5093⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),Z7392,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u126 Z2386 126),Z3718⟩,⟨⟨Z483,Z5744,Z483,Z483⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z7728 u116 116),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2655,Z4753⟩,⟨⟨Z705,Z6047,Z705,Z705⟩,(R Z1788 u36 36),Z2913,(R (R Z4902 u63 63) u127 127)⟩,⟨⟨Z911,Z7073,Z911,Z911⟩,(R u121 Z2125 121),(R u126 Z3302 126),Z5163⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5207 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z972 28),(R Z7199 u75 75),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2207,Z3427⟩,⟨⟨(R u71 Z327 71),Z5470,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u32 Z1193 32),(R (R Z7481 u104 104) u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2459,Z3824⟩,⟨⟨(R u28 Z554 28),Z5781,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1590,(R Z7794 u116 116),Z1590,Z1590⟩,(R Z2691 u36 36),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u32 Z774 32),(R Z6749 u75 75),(R u32 Z774 32),(R u32 Z774 32)⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),(R u121 Z2956 121),Z4964⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5284 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1017 u92 92),(R Z7266 u75 75),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2248,Z3531⟩,⟨⟨(R u71 Z362 71),(R (R Z5498 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,(R Z7600 u104 104),Z1288,Z1288⟩,(R u121 (R u117 Z2538 117) 121),Z3874⟩,⟨⟨Z599,(R (R Z5815 u63 63) u127 127),Z599,Z599⟩,⟨(R u65 Z1689 65),(R (R Z7844 u104 104) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u117 Z2807 117) 126),Z4861⟩,⟨⟨(R u1 Z823 1),Z6857,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1975,(R u57 Z3033 57),Z5071⟩⟩,⟨⟨⟨Z141,Z5375,Z141,Z141⟩,⟨(R Z1098 u54 54),Z7303,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2281,Z3651⟩,⟨⟨Z467,Z5584,Z467,Z467⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),Z7701,(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,(R Z2608 u116 116),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R Z678 u46 46),Z5854,(R Z678 u46 46),(R Z678 u46 46)⟩,(R u100 Z1749 100),(R u117 Z2863 117),Z4884⟩,⟨⟨Z897,Z7006,Z897,Z897⟩,Z2038,(R (R Z3123 u92 92) u116 116),Z5100⟩⟩,⟨⟨⟨Z269,(R (R Z5407 u63 63) u127 127),Z269,Z269⟩,⟨(R u7 Z1139 7),Z7420,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2393 126),Z3737⟩,⟨⟨Z489,(R (R Z5752 u63 63) u127 127),Z489,Z489⟩,⟨Z1470,(R Z7732 u116 116),Z1470,Z1470⟩,Z2659,Z4765⟩,⟨⟨(R u7 Z714 7),Z6315,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1793 100),(R Z2928 u104 104),Z4919⟩,⟨⟨Z915,(R Z7116 u116 116),Z915,Z915⟩,(R Z2157 u46 46),Z3328,(R (R Z5177 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z978 28),(R (R Z7225 u75 75) u116 116),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2221,Z3452⟩,⟨⟨(R u71 Z332 71),Z5478,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1209,Z7485,Z1209,Z1209⟩,(R (R Z2477 u46 46) u64 64),Z3829⟩,⟨⟨(R u28 Z560 28),(R (R Z5788 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z7821 u116 116),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u117 Z2757 117),Z4806⟩,⟨⟨Z788,(R (R Z6762 u75 75) u116 116),Z788,Z788⟩,(R u117 Z1903 117),(R u62 (R u57 Z2970 57) 62),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5297 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z7276 u75 75) u116 116),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2255,Z3583⟩,⟨⟨(R u71 Z368 71),(R (R Z5507 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1313,(R Z7628 u116 116),Z1313,Z1313⟩,(R u121 Z2547 121),Z3878⟩,⟨⟨Z637,(R Z5830 u109 109),Z637,Z637⟩,⟨(R u65 Z1698 65),(R (R Z7848 u104 104) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2815 126),Z4866⟩,⟨⟨(R u65 Z849 65),(R Z6879 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1986 7),(R u121 Z3048 121),Z5079⟩⟩,⟨⟨⟨Z184,(R (R Z5381 u63 63) u127 127),Z184,Z184⟩,⟨Z1105,(R Z7351 u116 116),Z1105,Z1105⟩,(R u100 Z2285 100),Z3691⟩,⟨⟨Z473,(R (R Z5724 u63 63) u127 127),Z473,Z473⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z7716 u116 116),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2613,Z4736⟩,⟨⟨Z685,(R (R Z5861 u63 63) u127 127),Z685,Z685⟩,(R u100 Z1753 100),Z2884,Z4889⟩,⟨⟨Z903,Z7031,Z903,Z903⟩,(R Z2055 u36 36),(R u126 Z3200 126),Z5148⟩⟩,⟨⟨⟨Z290,Z5415,Z290,Z290⟩,⟨(R u71 Z1158 71),Z7440,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2402,Z3759⟩,⟨⟨Z503,Z5758,Z503,Z503⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7778,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R Z2663 u116 116),Z4770⟩,⟨⟨(R u7 Z722 7),(R Z6527 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1799 100),(R u57 Z2938 57),Z4926⟩,⟨⟨Z942,(R Z7143 u116 116),Z942,Z942⟩,Z2166,Z3355,(R (R Z5182 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5234 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z985 28),(R (R Z7243 u75 75) u104 104),(R u28 Z985 28),(R u28 Z985 28)⟩,(R Z2238 u75 75),Z3471⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,Z7518,Z1224,Z1224⟩,(R Z2501 u104 104),Z3859⟩,⟨⟨Z583,Z5797,Z583,Z583⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z7830 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R u117 Z2766 117) u125 125),Z4811⟩,⟨⟨Z799,Z6790,Z799,Z799⟩,Z1928,(R u126 (R u121 Z2996 121) 126),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5310,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z7285 u75 75) u104 104) u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u100 Z2270 100),Z3613⟩,⟨⟨(R u1 Z398 1),(R (R Z5550 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z7658 u116 116),Z1341,Z1341⟩,Z2560,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R u65 Z1704 65),Z2832,Z4871⟩,⟨⟨Z877,(R (R Z6912 u75 75) u104 104),Z877,Z877⟩,(R u7 Z1996 7),(R Z3069 u127 127),Z5085⟩⟩,⟨⟨⟨Z188,Z5385,Z188,Z188⟩,⟨Z1115,(R Z7368 u116 116),Z1115,Z1115⟩,Z2291,Z3710⟩,⟨⟨Z479,Z5738,Z479,Z479⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z7724 u104 104),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2632,Z4748⟩,⟨⟨(R Z701 u94 94),(R (R Z5868 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1757,(R (R Z2899 u54 54) u64 64),Z4895⟩,⟨⟨Z907,(R Z7050 u75 75),Z907,Z907⟩,(R u121 Z2112 121),(R u126 Z3205 126),(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5429,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1167 71),Z7454,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2434,Z3776⟩,⟨⟨Z518,(R (R (R Z5767 u63 63) u109 109) u127 127),Z518,Z518⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z7785 u116 116),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,Z2670,Z4778⟩,⟨⟨(R u71 Z740 71),Z6659,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1848 100),(R u57 Z2943 57),Z4932⟩,⟨⟨Z958,(R Z7168 u116 116),Z958,Z958⟩,Z2183,Z3380,Z5190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19932 ok19932)
